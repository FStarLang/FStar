# Compiling and linking Cherry link units into an executable (CHERRY=1, see
# the top-level Makefile and doc/ref/cherry.md).
#
# The caller sets:
#   UNIT_DIRS   -- the directories holding each unit's generated C, in link
#                  order; the first holds the entry point (main)
#   LINK_INITS  -- the init functions of the units after the first, which
#                  the generated main calls through cherry_link_units_init
#   OBJDIR      -- where the runtime's objects go; a unit's go beside its C,
#                  so that stage 3 reuses stage 2's
#   UNIT_OBJDIR -- optional: where the units' objects go instead (under
#                  their directories), so that a build for another target
#                  (CHERRY_CC="clang -arch x86_64", say) keeps the native
#                  ones
#   EXE         -- the executable
#
# The link also records what the build knows about itself
# (cherry_build_info_table, cherry.h): F*'s version, as
# stage0/dune/fstar-guts/make_fstar_version.sh computes it for the OCaml
# build, and the C compiler, which a plugin is compiled with.
#
# The executable exports its symbols (-rdynamic), so that a native plugin
# (a Cherry shared object, doc/ref/custard.md section 13.8) can link against
# the compiler's unit when it is loaded.

FSTAR_ROOT ?= .
# The runtime: the tree's, unless the caller sets another.
CHERRY_INC ?= $(abspath $(FSTAR_ROOT)/ulib/c)
CHERRY_CC ?= $(CC)
# Clang reads -flto=auto as full LTO, which code-generates the whole
# compiler in one thread at link time (well over an hour in CI); ThinLTO
# parallelizes it, as GCC's -flto=auto does.
ifeq ($(origin CHERRY_LTO),undefined)
CHERRY_LTO := $(if $(shell $(CHERRY_CC) --version 2>/dev/null | grep -i clang),-flto=thin,-flto=auto)
endif
# The generated code is not warning-clean; the runtime is (tests/custard).
CHERRY_EXE_CFLAGS ?= -O2 $(CHERRY_LTO)
CHERRY_EXE_LDFLAGS ?= -O2 $(CHERRY_LTO)
# Clang's ThinLTO keeps the native code of the modules it has compiled here,
# so that a link repeats only those that a change reaches.  A build links the
# compiler several times: stage 3 is stage 2 with Pulse added.  Empty to turn
# it off.
CHERRY_LTO_CACHE ?= $(abspath $(FSTAR_ROOT))/.lto-cache
ifneq ($(and $(findstring -flto=thin,$(CHERRY_EXE_LDFLAGS)),$(CHERRY_LTO_CACHE)),)
# Each linker spells the option its own way (the LLVM plugin of GNU ld and
# gold, lld, macOS's ld), and rejects the others': use the first that links.
CHERRY_LTO_CACHE_FLAGS := $(shell \
  t=$$(mktemp -d) && echo 'int main(void) { return 0; }' > $$t/t.c && \
  for f in \
    '-Wl,-plugin-opt,cache-dir=$(CHERRY_LTO_CACHE),-plugin-opt,cache-policy=cache_size_bytes=1g' \
    '-Wl,--thinlto-cache-dir=$(CHERRY_LTO_CACHE),--thinlto-cache-policy=cache_size_bytes=1g' \
    '-Wl,-cache_path_lto,$(CHERRY_LTO_CACHE)'; do \
    if $(CHERRY_CC) $(CHERRY_EXE_LDFLAGS) "$$f" $$t/t.c -o $$t/t.exe >/dev/null 2>&1; \
    then printf '%s' "$$f"; break; fi; \
  done; rm -rf "$$t")
endif
CHERRY_EXE_GEN_CFLAGS := -std=c11 $(CHERRY_EXE_CFLAGS) -w -I$(CHERRY_INC)
# On macOS, the runtime must not call, unchecked, an API newer than the macOS
# it is built for (MACOSX_DEPLOYMENT_TARGET, which a binary package sets).
CHERRY_RUNTIME_CFLAGS :=
ifeq ($(shell uname),Darwin)
ifneq ($(findstring clang,$(shell $(CHERRY_CC) --version 2>/dev/null)),)
CHERRY_RUNTIME_CFLAGS += -Werror=unguarded-availability
endif
endif

# On Windows (MinGW-w64, doc/ref/cherry.md, Windows) the runtime uses Win32
# directly, and an executable cannot export its symbols to a DLL, so there
# are no native plugins.  -static leaves only system DLLs to find.
ifeq ($(OS),Windows_NT)
CHERRY_EXE_LIBS :=
CHERRY_EXE_SYSLIBS := -static
else
CHERRY_EXE_LIBS := -rdynamic
CHERRY_EXE_SYSLIBS := -lm -pthread -ldl
endif

.DELETE_ON_ERROR:

OBJS :=
ifeq ($(OS),Windows_NT)
# Keep source names identical in argv, directory listings and Make.
WINDRES ?= $(if $(shell command -v llvm-windres 2>/dev/null),llvm-windres,windres)
$(OBJDIR)/utf8.o: $(FSTAR_ROOT)/src/c/utf8.manifest
	@mkdir -p $(dir $@)
	printf '1 24 "%s"\n' "$(notdir $<)" | $(WINDRES) -i - -J rc -I "$(dir $<)" -O coff -o $@
OBJS += $(OBJDIR)/utf8.o
endif

# A unit's header includes those of the units it links against.
UNIT_INCS := $(patsubst %,-I%,$(UNIT_DIRS))

UNIT_OBJ_PREFIX := $(if $(UNIT_OBJDIR),$(UNIT_OBJDIR)/)

define unit_rules
OBJS += $$(patsubst %.c,$(UNIT_OBJ_PREFIX)%.o,$$(wildcard $(1)/*.c))
$(UNIT_OBJ_PREFIX)$(1)/%.o: $(1)/%.c $$(CHERRY_INC)/cherry.h
	@mkdir -p $$(dir $$@)
	$$(CHERRY_CC) $$(CHERRY_EXE_GEN_CFLAGS) $$(UNIT_INCS) -c $$< -o $$@
endef
$(foreach d,$(UNIT_DIRS),$(eval $(call unit_rules,$(d))))

$(OBJDIR)/cherry.o: $(CHERRY_INC)/cherry.c $(CHERRY_INC)/cherry.h
	@mkdir -p $(dir $@)
	$(CHERRY_CC) -std=c11 $(CHERRY_EXE_CFLAGS) $(CHERRY_RUNTIME_CFLAGS) -I$(CHERRY_INC) -c $< -o $@

$(OBJDIR)/cherry_mimalloc.o: $(CHERRY_INC)/cherry_mimalloc.c
	@mkdir -p $(dir $@)
	$(CHERRY_CC) $(CHERRY_EXE_CFLAGS) $(CHERRY_RUNTIME_CFLAGS) -I$(CHERRY_INC)/mimalloc/include -pthread -c $< -o $@

OBJS += $(OBJDIR)/cherry.o $(OBJDIR)/cherry_mimalloc.o

# FSTAR_MEM_REPORT, as src/ml/FStarC_MemReport.ml for the OCaml build.
$(OBJDIR)/FStarC_MemReport.o: $(FSTAR_ROOT)/src/c/FStarC_MemReport.c
	@mkdir -p $(dir $@)
	$(CHERRY_CC) -std=c11 $(CHERRY_EXE_CFLAGS) $(CHERRY_RUNTIME_CFLAGS) -I$(CHERRY_INC)/mimalloc/include -c $< -o $@
OBJS += $(OBJDIR)/FStarC_MemReport.o

ifneq ($(LINK_INITS),)
$(OBJDIR)/link_units.c: .force
	@mkdir -p $(dir $@)
	{ $(foreach i,$(LINK_INITS),echo 'void $(i)(void);';) \
	  echo 'void cherry_link_units_init(void) {'; \
	  $(foreach i,$(LINK_INITS),echo '  $(i)();';) \
	  echo '}'; } > $@.tmp
	cmp -s $@.tmp $@ || mv $@.tmp $@
	rm -f $@.tmp
$(OBJDIR)/link_units.o: $(OBJDIR)/link_units.c
	$(CHERRY_CC) -std=c11 $(CHERRY_EXE_CFLAGS) -c $< -o $@
OBJS += $(OBJDIR)/link_units.o
endif

FSTAR_VERSION ?= $(shell head -n 1 $(FSTAR_ROOT)/version.txt)~dev
FSTAR_COMMIT ?= $(shell git -C $(FSTAR_ROOT) describe --match="" --always --abbrev=40 --dirty 2>/dev/null || echo unset)
FSTAR_COMMITDATE ?= $(shell git -C $(FSTAR_ROOT) log --pretty=format:%ci -n 1 2>/dev/null || echo unset)
# The target's architecture is the compiler's, which may not be this
# machine's (UNIT_OBJDIR).
CHERRY_TARGET_ARCH := $(firstword $(subst -, ,$(shell $(CHERRY_CC) -dumpmachine 2>/dev/null)))
BUILD_INFO := \
  version "$(FSTAR_VERSION)" \
  platform "$(shell uname)_$(or $(CHERRY_TARGET_ARCH),$(shell uname -m))" \
  compiler "Cherry ($(CHERRY_CC) $(shell $(CHERRY_CC) -dumpversion))" \
  date "$(FSTAR_COMMITDATE)" \
  commit "$(FSTAR_COMMIT)" \
  cc "$(CHERRY_CC)"

$(OBJDIR)/build_info.c: .force
	@mkdir -p $(dir $@)
	printf '%s\n' '#include <stddef.h>' \
	  'static const char *const table[] = {' > $@.tmp
	printf '  "%s", "%s",\n' $(BUILD_INFO) >> $@.tmp
	printf '%s\n' '  NULL };' \
	  'const char *const *cherry_build_info_table = table;' >> $@.tmp
	cmp -s $@.tmp $@ || mv $@.tmp $@
	rm -f $@.tmp
$(OBJDIR)/build_info.o: $(OBJDIR)/build_info.c
	$(CHERRY_CC) -std=c11 $(CHERRY_EXE_CFLAGS) -c $< -o $@
OBJS += $(OBJDIR)/build_info.o

$(EXE): $(OBJS)
	@mkdir -p $(dir $@)
	$(CHERRY_CC) $(CHERRY_EXE_LDFLAGS) $(CHERRY_LTO_CACHE_FLAGS) $(CHERRY_EXE_LIBS) $^ $(CHERRY_EXE_SYSLIBS) -o $@

.PHONY: .force
.force:

.DEFAULT_GOAL := $(EXE)
