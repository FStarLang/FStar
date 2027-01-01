# This generic makefile is used by almost everything in examples/ and tests/.
#
# Most clients only need to set FSTAR_ROOT and include $(FSTAR_ROOT)/mk/test.mk (this makefile).
#
# This will take care of running dependency analysis and checking every file in the current directory.
# If there are .expected files, we will try to produce the relevant file and compare it with the .expected file.
# For instance, defining A.ml.expected in a directory with A.fst will trigger extraction of A
# into $(OUTPUT_DIR)/A.ml and comparison with A.ml.expected.
#
# If your directory has subdirectories, you can define SUBDIRS to list them (a line like 'SUBDIRS += dir'
# for each one is idiomatic). If the subdirectories use custom makefiles without all the rules here,
# you can just add them to SUBDIRS_ALL and SUBDIRS_CLEAN.
#
# The 'all' rule by default just depends on __verify and the recursive 'all' rules. This
# will check all files, check all # expected outputs, and extract/build/run the files defined
# in EXTRACT, BUILD, RUN. You can add more functionality in a given Makefile by adding more
# requirements to the 'all' rule.

ifeq ($(PULSE_ROOT),)
  $(error PULSE_ROOT is not set. Please set it to the root of your F* repository)
endif
include $(PULSE_ROOT)/mk/common.mk
include $(PULSE_ROOT)/mk/fstar-tree.mk
# The tests run against the *installed* stage3 compiler: with STAGE3 set
# (the default), the rules below add no --include for the Pulse library and
# rely on it being in the compiler's default lib path, which only the
# installed stage3 (stage3/out/lib/fstar/pulse) provides. This matches the
# top-level `test-3` target.
FSTAR_EXE ?= $(FSTAR_ROOT)/stage3/out/bin/fstar.exe
FSTAR_EXE := $(abspath $(FSTAR_EXE))
# Some test subdirectories (e.g. test/pool/*) use mk/boot.mk rather than
# this makefile, and so do not derive these variables themselves. Export
# them so the recursive `make -C <subdir>` invocations below inherit the
# same compiler and stage selection.
export FSTAR_EXE
export STAGE3
include $(PULSE_ROOT)/mk/locate.mk
.DEFAULT_GOAL := all


# This warning is really useless.
OTHERFLAGS += --warn_error -321
OTHERFLAGS += --warn_error @247 # couldn't write a checked file? FAIL RIGHT NOW
OTHERFLAGS += --ext optimize_let_vc
OTHERFLAGS += --ext fly_deps
ifdef STAGE3 # If testing F* stage3, don't pass anything.
else
ifdef TESTNOLIB
OTHERFLAGS += --include $(PULSE_ROOT)/lib/common
OTHERFLAGS += --include $(PULSE_ROOT)/build/lib.common.checked
OTHERFLAGS += --include $(PULSE_ROOT)/build/ocaml/installed/lib/pulse
else
OTHERFLAGS += --include $(PULSE_ROOT)/out/lib/pulse
endif
endif

# Set ADMIT=1 to admit queries
ADMIT ?=
MAYBE_ADMIT = $(if $(ADMIT),--admit_smt_queries true)

# Almost everything goes into the OUTPUT_DIR, except for .checked files
# which go in the CACHE_DIR. The .depend goes in the current directory.
# Extracted files, executables, touch files (.diff), outputs (.out), etc,
# all go in the OUTPUT_DIR. This makes cleaning up pretty easy.
OUTPUT_DIR ?= _output
CACHE_DIR ?= _cache

FSTAR = $(RAMON) $(FSTAR_EXE) $(SIL) 				\
	--cache_checked_modules				\
	--odir $(OUTPUT_DIR)				\
	--cache_dir $(CACHE_DIR)			\
	--already_cached Prims,FStar,Pulse.Nolib,Pulse.Lib,Pulse.Class,PulseCore	\
	 $(OTHERFLAGS) $(MAYBE_ADMIT)

# Older .depend files do not list extraction inputs per root.
extraction_inputs = $(if $(filter undefined,$(origin EXTRACT_INPUTS_$(1))),$(ALL_CHECKED_FILES),$(EXTRACT_INPUTS_$(1)))

ifneq ($(MAKECMDGOALS),clean)
ifeq ($(NODEPEND),) # Set NODEPEND=1 to not dependency analysis
FSTAR_FILES ?= $(wildcard *.fst) $(wildcard *.fsti)
FSTAR_FILES := $(strip $(FSTAR_FILES))

ifneq ($(FSTAR_FILES),) # It anyway only runs if fst/fsti files are found in the cwd
.depend: $(FSTAR_FILES)
	$(call msg, "DEPEND", $(CURDIR))
	$(FSTAR) --dep full --ext dep_extract $(FSTAR_FILES) --output_deps_to $@
depend: .depend
include .depend
endif

# The extraction targets of each module M in this directory, named as F*
# names the OCaml module (dots become underscores).  These rules only give
# the prerequisites. Keep M's checked file first for $<. Custard also
# reads the modules that supply initializers.
define extraction_targets
$(OUTPUT_DIR)/$(subst .,_,$(1)).ml $(OUTPUT_DIR)/$(subst .,_,$(1)).fs $(OUTPUT_DIR)/$(subst .,_,$(1)).krml: $(CACHE_DIR)/$(1).fst.checked $$(call extraction_inputs,$(1))
endef
$(foreach f,$(filter %.fst,$(FSTAR_FILES)),$(eval $(call extraction_targets,$(basename $(notdir $(f))))))

endif
endif

# These will be in the cache directory due to the .depend
%.fst.checked:
	$(call msg, "CHECK", $(basename $(notdir $@)))
	$(FSTAR) $<
	touch -c $@

%.fsti.checked:
	$(call msg, "CHECK", $(basename $(notdir $@)))
	$(FSTAR) $<
	touch -c $@

$(OUTPUT_DIR)/%.output: %
	$(call msg, "OUTPUT", $(basename $(notdir $@)))
	$(FSTAR) --silent --message_format human -f --print_expected_failures --ext pulse:admit_diag $< >$@ 2>&1

$(OUTPUT_DIR)/%.json_output: %
	$(call msg, "JSONOUT", $(basename $(notdir $@)))
	$(FSTAR) --silent --message_format json -f --print_expected_failures --ext pulse:admit_diag $< >$@ 2>&1

$(OUTPUT_DIR)/%.ml:
	$(call msg, "EXTRACT", $(basename $(notdir $@)))
	$(FSTAR) $< --codegen OCaml --custard_entry_module $(subst .fst.checked,,$(notdir $<)) -o $@

$(OUTPUT_DIR)/%.fs:
	$(call msg, "EXTRACT FS", $(basename $(notdir $@)))
	$(FSTAR) $< --codegen FSharp --custard_entry_module $(subst .fst.checked,,$(notdir $<)) -o $@

$(OUTPUT_DIR)/%.krml:
	$(call msg, "EXTRACT", $(basename $(notdir $@)))
	$(FSTAR) $< --codegen KrmlC --custard_entry_module $(subst .fst.checked,,$(notdir $<)) -o $@

$(OUTPUT_DIR)/%.c: $(OUTPUT_DIR)/%.krml
	$(call msg, "KRML", $(basename $(notdir $@)))
	if ! which $(KRML_EXE); then echo "krml ($(KRML_EXE)) not found" >&2; false; fi
	$(KRML_EXE) $(KRML_FLAGS) -skip-makefiles -header=$(PULSE_ROOT)/mk/krmlheader -bundle $*=* -skip-linking $+ -tmpdir $(OUTPUT_DIR)

# No FSharp compilation in these makefiles, sorry.
$(OUTPUT_DIR)/%.exe: $(OUTPUT_DIR)/%.ml
	$(call msg, "OCAMLOPT", $(basename $(notdir $<)))
	$(FSTAR_EXE) --ocamlopt $< -o $@

$(OUTPUT_DIR)/%.out: $(OUTPUT_DIR)/%.exe
	$(call msg, "RUN", $(basename $(notdir $<)))
	./$< > $@

### Checking expected output for any kind of file (error output, ml, etc)
$(OUTPUT_DIR)/%.diff: %.expected $(OUTPUT_DIR)/%
	$(call msg, "DIFF", $<)
	diff -u --strip-trailing-cr $^
	touch $@

$(OUTPUT_DIR)/%.accept: $(OUTPUT_DIR)/%
	$(call msg, "ACCEPT", $<)
	cp $< ./$*.expected

# Subrules for descending into subdirectories (coallesce with a define?)

%.__depend: # Make sure to sequeantlize the .depend for each subdir, to avoid duplication and races
	$(MAKE) -C $* depend

%.__all:
	$(MAKE) -C $* all

%.__verify:
	$(MAKE) -C $* verify

%.__clean:
	$(MAKE) -C $* clean

%.__accept:
	$(MAKE) -C $* accept

SUBDIRS_ALL += $(SUBDIRS)
all: $(addsuffix .__all, $(SUBDIRS_ALL))
# __verify: check all files here and in subdirectories (SUBDIRS / SUBDIRS_VERIFY)
# Implied by 'all' for each directory, but we cannot write 'all: verify' or we
# will get duplicate invocations for all/verify on a same subdir, and they overlap.
SUBDIRS_VERIFY += $(SUBDIRS)
__verify: $(ALL_CHECKED_FILES)
verify: $(addsuffix .__verify, $(SUBDIRS_VERIFY))
verify: __verify
ifeq ($(NOVERIFY),)
all: __verify
endif

# clean
SUBDIRS_CLEAN += $(SUBDIRS)
clean: $(addsuffix .__clean, $(SUBDIRS_CLEAN))
__clean:
	rm -rf $(OUTPUT_DIR) $(CACHE_DIR) .depend .depend.inputs
clean: __clean

__extract: $(patsubst %.fst,$(OUTPUT_DIR)/%.ml,$(EXTRACT))
__extract: $(patsubst %.fst,$(OUTPUT_DIR)/%.c,$(EXTRACT_C))
extract: __extract
ifeq ($(NOEXTRACT),)
all: __extract
endif

__build: $(patsubst %.fst,$(OUTPUT_DIR)/%.exe,$(BUILD))
build: __build
ifeq ($(NOBUILD),)
all: __build
endif

__run: $(patsubst %.fst,$(OUTPUT_DIR)/%.out,$(RUN))
run: __run
ifeq ($(NORUN),)
all: __run
endif

__diff: $(patsubst %.expected,$(OUTPUT_DIR)/%.diff,$(wildcard *.expected))
diff: __diff
ifneq ($(ACCEPT),)
all: __accept
else
ifeq ($(NODIFF),)
all: __diff
endif
endif

accept: $(addsuffix .__accept,$(SUBDIRS))
__accept: $(patsubst %.expected,$(OUTPUT_DIR)/%.accept,$(wildcard *.expected))
accept: __accept

# Client makefiles can extend all these rules (all,verify,clean, etc) by adding more
# requisites or attaching a recipe.

# Don't delete intermediates.
.SECONDARY:

# If a rule fails, delete target as it could be corrupted
.DELETE_ON_ERROR:
