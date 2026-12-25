export FSTAR_ROOT=$(CURDIR)
# ^ This variable is only used by internal makefiles.
# Do NOT rely on it in client code. It is not what FSTAR_HOME was.
include mk/common.mk

# All stages share one cache of ThinLTO's results (mk/cherry-exe.mk), stage 0
# too, which is built as a source package with an FSTAR_ROOT of its own.
export CHERRY_LTO_CACHE ?= $(CURDIR)/.lto-cache

# NOTE: If you are changing any of install rules, run a macos build too.
# The behavior of cp, find, etc, can differ in subtle ways from that of GNU tools.

FSTAR_DEFAULT_GOAL ?= build
.DEFAULT_GOAL := $(FSTAR_DEFAULT_GOAL)

all: stage1 stage2 stage3 1.tests 2.tests boot-src-bare
all-packages: package-1 package-2 package-src-1 package-src-2

# By default, F* builds Karamel from the karamel/ submodule and uses the
# resulting krml executable to test Pulse extraction. Set FSTAR_USE_KRML_EXE=1
# to instead use an existing Karamel executable given by the KRML_EXE
# environment variable; in that case the karamel/ submodule is not compiled.
# KRML_EXE is a plain (non-exported) variable: it is passed explicitly to the
# Pulse test sub-makes so that it does not leak into the Karamel build itself.
.PHONY: karamel
ifeq ($(FSTAR_USE_KRML_EXE),1)

ifeq ($(KRML_EXE),)
$(error FSTAR_USE_KRML_EXE is set to 1 but KRML_EXE is not set. Please set KRML_EXE to the full path of your Karamel executable.)
endif

# Nothing to build: use the user-provided Karamel executable.
karamel:
	@true

else

# Use the krml executable built from the karamel/ submodule.
KRML_EXE := $(abspath karamel)/out/bin/krml

karamel/Makefile:
	$(error Error: $@ not found. Run `git submodule init && git submodule update` if you haven't)

# This file is touched whenever any file in karamel/ changes, to trigger a
# rebuild only then.
.krml.src.touch: .force karamel/Makefile
	[ -f $@ ] || touch $@
	find karamel -type f -newer $@ -exec touch $@ \; -quit

.krml.touch: .krml.src.touch
	$(call bold_msg, "BUILD", "KARAMEL")
	+$(MAKE) -C karamel LOWSTAR=false
	@# Building will change files in karamel/, bump timestamp
	@touch .krml.src.touch
	@touch .krml.touch

karamel: .krml.touch

endif

### STAGES

# For developers: you can set this variable externally, pointing
# to a local build of stage0, to avoid recompiling it every time.
ifneq ($(FSTAR_EXTERNAL_STAGE0),)
FSTAR0_EXE := $(abspath $(FSTAR_EXTERNAL_STAGE0))
_ != mkdir -p stage0/out/bin
_ != ln -Tsf $(FSTAR0_EXE) stage0/out/bin/fstar.exe
# ^ Setting this link allows VS code to work seamlessly.
endif

FSTAR0_EXE ?= stage0/out/bin/fstar.exe

# This is hardcoding some dune paths, with internal (non-public) names.
#
# When we want to extract src/ for stage 2, we must call FSTAR1_FULL_EXE,
# but it's in a bad location (without a library next to it). So, we must
# pass FSTAR_LIB explicitly. The alternative is to install it, and use
# $(INSTALLED_FSTAR1_FULL_EXE), but that introduces a spurious dependency to the
# stage 1 libraries for the stage 2, which does not need them at all (currently?).
#
# I'd love a better alternative.
FSTAR1_FULL_EXE           := stage1/dune/_build/default/fstarc-full/fstarc1_full.exe
INSTALLED_FSTAR1_FULL_EXE := stage1/out/bin/fstar.exe
FSTAR2_FULL_EXE           := stage2/dune/_build/default/fstarc-full/fstarc2_full.exe
INSTALLED_FSTAR2_FULL_EXE := stage2/out/bin/fstar.exe
# Stage3 = Stage2 + Pulse
FSTAR3_FULL_EXE           := stage3/dune/_build/default/fstarc-full/fstarc3_full.exe
INSTALLED_FSTAR3_FULL_EXE := stage3/out/bin/fstar.exe
TESTS1_EXE                := stage1/dune/_build/default/tests/fstarc1_tests.exe

ifeq ($(OS),Windows_NT)
ifeq ($(MAKELEVEL),0)
# Some checked-in symlinks point to directories the build creates
# (.scripts/windows-dir-symlinks.sh).
$(shell .scripts/windows-dir-symlinks.sh)
endif
endif

# CHERRY=1 (the default): the fstar.exe of stages 2 and 3 is the compiler
# built with the Cherry backend (doc/ref/cherry.md, "The compiler") rather
# than OCaml.  F* installs the OCaml library for extracted programs
# (fstar.lib), but stages 2 and 3 are extracted to C only: the compiler,
# Pulse, and the compiler's unit tests.  Stage 2 checks ulib, and stage 3 the
# Pulse library, with the Cherry executable.  CHERRY=0 builds the OCaml
# compiler only.  mk/cherry-cc.mk picks the C compiler.
#
# Stage 0 is the Cherry compiler's C when it has fstarc.c/ (a bump with
# CHERRY=1, see bump-stage0 below), and the OCaml compiler's otherwise.  A
# Cherry stage 0 is built with a C compiler, so it needs one (CHERRY=1 by
# default), and with CHERRY=1 it extracts stage 1 to C too (CHERRY1): no
# OCaml compiler is built at all.  Otherwise, stage 1 is OCaml.
STAGE0_CHERRY := $(if $(wildcard stage0/fstarc.c),1,0)
ifeq ($(STAGE0_CHERRY),1)
CHERRY ?= 1
endif
include mk/cherry-cc.mk
CHERRY1 := $(if $(filter 1,$(CHERRY)),$(STAGE0_CHERRY),0)
#
# The flags every Cherry extraction of the compiler (and of Pulse, which is
# linked into it) uses.
CHERRY_CUSTARD_CODEGEN := --codegen Cherry --custard_monomorphize_types true
# Those of the compiler's own (stages 1 and 2), whose stack is as deep as
# OCaml 5 lets the OCaml compiler recurse, 1 GiB (doc/ref/cherry.md, "The
# stack").
CHERRY2_CUSTARD_CODEGEN := $(CHERRY_CUSTARD_CODEGEN) --custard_cherry_stack_mb 8192
FSTAR2_CHERRY_EXE         := stage2/cherry/bin/fstar.exe
FSTAR3_CHERRY_EXE         := stage3/cherry/bin/fstar.exe
TESTS2_OCAML_EXE          := stage2/dune/_build/default/tests/fstarc2_tests.exe
TESTS2_CHERRY_EXE         := stage2/cherry/bin/fstarc2_tests.exe
ifeq ($(CHERRY),1)
FSTAR2_BUILD_EXE          := $(FSTAR2_CHERRY_EXE)
FSTAR3_BUILD_EXE          := $(FSTAR3_CHERRY_EXE)
# What Pulse's makefiles (pulse/mk/fstar-tree.mk) check and test with.
export FSTAR3_EXE         := $(abspath $(FSTAR3_CHERRY_EXE))
CHERRY_INSTALL_2          := CHERRY_EXE=$(abspath $(FSTAR2_CHERRY_EXE)) CHERRY_CUI=$(abspath stage2/fstarc.c/fstarc.cui)
CHERRY_INSTALL_3          := CHERRY_EXE=$(abspath $(FSTAR3_CHERRY_EXE)) CHERRY_CUI=$(abspath stage2/fstarc.c/fstarc.cui)
TESTS2_EXE                := $(TESTS2_CHERRY_EXE)
else
FSTAR2_BUILD_EXE          := $(FSTAR2_FULL_EXE)
FSTAR3_BUILD_EXE          := $(FSTAR3_FULL_EXE)
TESTS2_EXE                := $(TESTS2_OCAML_EXE)
endif

# A Cherry stage 1 (CHERRY1): the compiler that stage 0 extracts to C, built
# against the Cherry runtime in CHERRY1_INC, the tree's.  As for the OCaml
# stage 1, built against the tree's ulib/ml/app: a change to the runtime
# that the C of the stage 0 compiler does not build against may point it
# elsewhere (say a copy of stage0/ulib/c, the runtime stage 0 was built
# with) until the next bump.
CHERRY1_INC ?= $(abspath ulib/c)
ifeq ($(CHERRY1),1)
FSTAR1_FULL_EXE           := stage1/cherry/bin/fstar.exe
TESTS1_EXE                := stage1/cherry/bin/fstarc1_tests.exe
FSTAR1_SRC_DIR            := fstarc.c
CHERRY_INSTALL_1          := CHERRY_EXE=$(abspath $(FSTAR1_FULL_EXE)) CHERRY_CUI=$(abspath stage1/fstarc.c/fstarc.cui)
else
FSTAR1_SRC_DIR            := fstarc.ml
CHERRY_INSTALL_1          :=
endif

.PHONY: .force
.force:

# Pass FORCE=1 to make this makefile less smart, and trigger more
# rebuilds. Useful if you suspect the logic is wrong.
ifdef FORCE
MAYBEFORCE=.force
else
MAYBEFORCE=
endif

build: 3

0: $(FSTAR0_EXE)
1.tests: $(TESTS1_EXE)
1.full:  $(FSTAR1_FULL_EXE)
2.tests: $(TESTS2_EXE)
2.full:  $(FSTAR2_FULL_EXE)
# No tests for stage3
3.full:  $(FSTAR3_FULL_EXE)


# This file's timestamp is updated whenever anything in stage0/
# (excluding some build directories)
# changes, forcing rebuilds downstream. Note that deleting a file
# will bump the directories timestamp, we also catch that.
# This is copied from generic.mk.
.stage0.touch: .force
	mkdir -p $(dir $@)
	[ -e $@ ] || touch $@
	# I would like to *not* have -type f below, but dune
	# will create and delete lock files, which bumps
	# the timestamp of directories, and we would keep triggering
	# rebuilds.
	find stage0/ \
	  \( -path stage0/dune/_build -prune -exec false \; \) -o \
	  \( -path stage0/out -prune -exec false \; \) -o \
	  \( -path stage0/cherry -prune -exec false \; \) -o \
	  \( -name '*.o' -exec false \; \) -o \
	  -type f -newer $@ -exec touch $@ \; -quit

stage0/out/bin/fstar.exe: .stage0.touch
	$(call bold_msg, "STAGE 0")
	$(MAKE) -C stage0 install_bin # build: only fstar.exe
	$(MAKE) -C stage0 trim # We don't need OCaml build files.

# Whole-program extraction with Custard (doc/ref/custard.md, section 12.10):
# the compiler (FStarC*) AND the in-tree ulib plugins AND the plugin-base
# modules out-of-tree plugins need, from one entry point, into
# stage1/fstarc.ml/.  Plugin registrations are emitted for the [@@plugin]
# annotations; the entry points decide what is emitted.
.bare1.src.touch: $(FSTAR0_EXE) .force
	$(call bold_msg, "EXTRACT", "STAGE 1 FSTARC")
	env \
	  SRC=src/ \
	  FSTAR_EXE=$(FSTAR0_EXE) \
	  FSTAR_LIB=$(abspath ulib) \
	  CACHE_DIR=stage1/fstarc.checked/ \
	  OUTPUT_DIR=stage1/$(FSTAR1_SRC_DIR)/ \
	  TAG=fstarc \
	  TOUCH=$@ \
	  $(if $(filter 1,$(CHERRY1)),CUSTARD_CODEGEN="$(CHERRY2_CUSTARD_CODEGEN) --custard_main FStarC.Main.main") \
	  $(MAKE) -f mk/fstar-01.mk custard

.tests1.src.touch: .bare1.src.touch $(FSTAR0_EXE) .force
	$(call bold_msg, "EXTRACT", "STAGE 1 TESTS")
	env \
	  SRC=src/ \
	  FSTAR_EXE=$(FSTAR0_EXE) \
	  FSTAR_LIB=$(abspath ulib) \
	  CACHE_DIR=stage1/tests.checked/ \
	  OUTPUT_DIR=stage1/$(if $(filter 1,$(CHERRY1)),tests.c,tests.ml)/ \
	  TAG=fstarc \
	  TOUCH=$@ \
	  $(if $(filter 1,$(CHERRY1)),TESTS_CHERRY=1 CUSTARD_CODEGEN="$(CHERRY2_CUSTARD_CODEGEN)") \
	  $(MAKE) -f mk/tests-1.mk custard

# These files are regenerated as soon as *any* ml file reachable from
# stage*/dune changes. This makes sure we trigger dune rebuilds when we
# modify base ML files. However this will not catch deletion of a file.
.src.ml.touch: .force
	[ -e $@ ] || touch $@
	find -L src/ml -newer $@ -exec touch $@ \; -quit

ifeq ($(CHERRY1),1)
$(TESTS1_EXE): .tests1.src.touch .force
	$(call bold_msg, "BUILD", "STAGE 1 TESTS (CHERRY)")
	+$(MAKE) -f mk/cherry-exe.mk UNIT_DIRS=stage1/tests.c OBJDIR=stage1/cherry/tests-obj \
	  CHERRY_INC=$(CHERRY1_INC) EXE=$@
else
$(TESTS1_EXE): .tests1.src.touch .src.ml.touch $(MAYBEFORCE)
	$(call bold_msg, "BUILD", "STAGE 1 TESTS")
	$(MAKE) -C stage1 tests BUILD_FSTAR_OCAML_TESTS=true
	touch -c $@
endif

stage1-unit-tests: $(TESTS1_EXE)
	FSTAR_LIB=$(CURDIR)/ulib $(TESTS1_EXE)

ifeq ($(CHERRY1),1)
$(FSTAR1_FULL_EXE): .bare1.src.touch .force
	$(call bold_msg, "BUILD", "STAGE 1 FSTARC (CHERRY)")
	+$(MAKE) -f mk/cherry-exe.mk UNIT_DIRS=stage1/fstarc.c OBJDIR=stage1/cherry/obj \
	  CHERRY_INC=$(CHERRY1_INC) EXE=$@
else
$(FSTAR1_FULL_EXE): .bare1.src.touch .src.ml.touch $(MAYBEFORCE)
	$(call bold_msg, "BUILD", "STAGE 1 FSTARC")
	$(MAKE) -C stage1 fstarc-full
	touch -c $@
endif

.alib1.src.touch: $(FSTAR1_FULL_EXE) .force
	$(call bold_msg, "CHECK", "STAGE 1 LIB")
	+env \
	  SRC=ulib/ \
	  FSTAR_EXE=$(FSTAR1_FULL_EXE) \
	  CACHE_DIR=stage1/ulib.checked/ \
	  OUTPUT_DIR=stage1/ulib.ml/ \
	  TAG=lib \
	  TOUCH=$@ \
	  $(MAKE) -f mk/lib.mk verify

.alib1.touch: .alib1.src.touch .src.ml.touch $(MAYBEFORCE)
	$(call bold_msg, "BUILD", "STAGE 1 LIB")
	$(MAKE) -C stage1/ libapp
	touch $@

.bare2.src.touch: $(FSTAR1_FULL_EXE) .force
	$(call bold_msg, "EXTRACT", "STAGE 2 FSTARC")
	# NOTE: see the explanation for FSTAR_LIB near top of file.
	# Whole-program Custard pass: compiler + in-tree plugins into
	# stage2/fstarc.ml/.
	env \
	  SRC=src/ \
	  FSTAR_LIB=$(abspath ulib) \
	  FSTAR_EXE=$(FSTAR1_FULL_EXE) \
	  CACHE_DIR=stage2/fstarc.checked/ \
	  OUTPUT_DIR=stage2/fstarc.ml/ \
	  TAG=fstarc \
	  TOUCH=$@ \
	  $(MAKE) -f mk/fstar-12.mk custard

.tests2.src.touch: .bare2.src.touch $(FSTAR1_FULL_EXE) .force
	$(call bold_msg, "EXTRACT", "STAGE 2 TESTS")
	env \
	  SRC=src/ \
	  FSTAR_EXE=$(FSTAR1_FULL_EXE) \
	  FSTAR_LIB=$(abspath ulib) \
	  CACHE_DIR=stage2/tests.checked/ \
	  OUTPUT_DIR=stage2/tests.ml/ \
	  TAG=fstarc \
	  TOUCH=$@ \
	  $(MAKE) -f mk/tests-2.mk custard

$(TESTS2_OCAML_EXE): .tests2.src.touch .src.ml.touch $(MAYBEFORCE)
	$(call bold_msg, "BUILD", "STAGE 2 TESTS")
	$(MAKE) -C stage2 tests BUILD_FSTAR_OCAML_TESTS=true
	touch -c $@

stage2-unit-tests: $(TESTS2_EXE)
	FSTAR_LIB=$(CURDIR)/ulib $(TESTS2_EXE)

$(FSTAR2_FULL_EXE): .bare2.src.touch .src.ml.touch $(MAYBEFORCE)
	$(call bold_msg, "BUILD", "STAGE 2 FSTARC")
	$(MAKE) -C stage2 fstarc-full
	touch -c $@

# The Cherry compiler: the same checked files and entry points as the OCaml
# one, extracted by the stage 1 compiler to C.
.cherry2.src.touch: $(FSTAR1_FULL_EXE) .force
	$(call bold_msg, "EXTRACT", "STAGE 2 FSTARC (CHERRY)")
	env \
	  SRC=src/ \
	  FSTAR_LIB=$(abspath ulib) \
	  FSTAR_EXE=$(FSTAR1_FULL_EXE) \
	  CACHE_DIR=stage2/fstarc.checked/ \
	  OUTPUT_DIR=stage2/fstarc.c/ \
	  TAG=fstarc \
	  TOUCH=$@ \
	  CUSTARD_CODEGEN="$(CHERRY2_CUSTARD_CODEGEN) --custard_main FStarC.Main.main" \
	  $(MAKE) -f mk/fstar-12.mk custard

# The two extractions check into the same stage2/fstarc.checked/, so they
# must not run at once.
ifeq ($(CHERRY),1)
.bare2.src.touch: .cherry2.src.touch
else
.cherry2.src.touch: .bare2.src.touch
endif

$(FSTAR2_CHERRY_EXE): .cherry2.src.touch .force
	$(call bold_msg, "BUILD", "STAGE 2 FSTARC (CHERRY)")
	+$(MAKE) -f mk/cherry-exe.mk UNIT_DIRS=stage2/fstarc.c OBJDIR=stage2/cherry/obj EXE=$@

# The Cherry unit tests.  A Cherry unit that another is linked into has the
# program's main, so the tests are not a second unit, as for OCaml, but one
# whole program with the compiler, whose main is the tests' (mk/tests-2.mk).
.cherrytests2.src.touch: .cherry2.src.touch $(FSTAR1_FULL_EXE) .force
	$(call bold_msg, "EXTRACT", "STAGE 2 TESTS (CHERRY)")
	env \
	  SRC=src/ \
	  FSTAR_EXE=$(FSTAR1_FULL_EXE) \
	  FSTAR_LIB=$(abspath ulib) \
	  CACHE_DIR=stage2/tests.checked/ \
	  OUTPUT_DIR=stage2/tests.c/ \
	  TAG=fstarc \
	  TOUCH=$@ \
	  TESTS_CHERRY=1 \
	  CUSTARD_CODEGEN="$(CHERRY2_CUSTARD_CODEGEN)" \
	  $(MAKE) -f mk/tests-2.mk custard

$(TESTS2_CHERRY_EXE): .cherrytests2.src.touch .force
	$(call bold_msg, "BUILD", "STAGE 2 TESTS (CHERRY)")
	+$(MAKE) -f mk/cherry-exe.mk UNIT_DIRS=stage2/tests.c OBJDIR=stage2/cherry/tests-obj EXE=$@

.alib2.src.touch: $(FSTAR2_BUILD_EXE) .force
	$(call bold_msg, "CHECK", "STAGE 2 LIB")
	env \
	  SRC=ulib/ \
	  FSTAR_EXE=$(FSTAR2_BUILD_EXE) \
	  CACHE_DIR=stage2/ulib.checked/ \
	  OUTPUT_DIR=stage2/ulib.ml/ \
	  TAG=lib \
	  TOUCH=$@ \
	  $(MAKE) -f mk/lib.mk verify

.alib2.touch: .alib2.src.touch .src.ml.touch $(MAYBEFORCE)
	$(call bold_msg, "BUILD", "STAGE 2 LIB")
	$(MAKE) -C stage2/ libapp FSTAR_DUNE_RELEASE=1
	touch $@

# F# tests (Custard's F# backend needs no separate library)
.PHONY: fsharp-test
fsharp-test: override FSTAR_EXE := $(abspath stage3/out/bin/fstar.exe)
fsharp-test: stage3 .force
	+$(MAKE) -C fsharp test FSTAR_EXE=$(FSTAR_EXE)

# Stage 2+1 is different, we don't build it, we just check that the
# extracted files coincide exactly with stage2's: the C with CHERRY=1, the
# OCaml otherwise. We also do not extract the plugins, as if stage2/fstarc
# and boot-diff/fstarc coincide, then they are exactly the same compiler
# and will extract the plugins in the same way.
ifeq ($(CHERRY),1)
BOOT_DIFF_DIR := fstarc.c
BOOT_DIFF_CODEGEN := CUSTARD_CODEGEN="$(CHERRY2_CUSTARD_CODEGEN) --custard_main FStarC.Main.main"
else
BOOT_DIFF_DIR := fstarc.ml
BOOT_DIFF_CODEGEN :=
endif

boot-src-bare: $(FSTAR2_BUILD_EXE) .force
	$(call bold_msg, "EXTRACT", "STAGE 2+1 FSTARC")
	# NOTE: see the explanation for FSTAR_LIB near top of file.
	# Uses the same whole-program pass as .bare2/.cherry2 so the diff matches.
	env \
	  SRC=src/ \
	  FSTAR_EXE=$(FSTAR2_BUILD_EXE) \
	  FSTAR_LIB=$(abspath ulib) \
	  CACHE_DIR=boot-diff/fstarc.checked/ \
	  OUTPUT_DIR=boot-diff/$(BOOT_DIFF_DIR)/ \
	  TAG=fstarc \
	  $(BOOT_DIFF_CODEGEN) \
	  $(MAKE) -f mk/fstar-12.mk custard

boot-diff: boot-src-bare .force
	$(call bold_msg, "DIFF", "STAGE 2 vs STAGE 2+1")
	@# Ignore ramon files, if any, the extraction's own stamp file, and
	@# the objects the Cherry build puts beside the C.
	diff -r -x '*.ramon' -x '.custard.touch' -x '*.o' stage2/$(BOOT_DIFF_DIR) boot-diff/$(BOOT_DIFF_DIR)

ifeq ($(shell uname),Linux)
LINK_OK=1
else
LINK_OK=0
endif

.stage1.src.touch: .bare1.src.touch .alib1.src.touch .src.ml.touch
	touch $@

.stage2.src.touch: $(if $(filter 1,$(CHERRY)),.cherry2.src.touch,.bare2.src.touch) .alib2.src.touch .src.ml.touch
	touch $@

.stage1-for-bump.src.touch: .bare1.src.touch .src.ml.touch
	touch $@

.stage2-for-bump.src.touch: $(if $(filter 1,$(CHERRY)),.cherry2.src.touch,.bare2.src.touch) .src.ml.touch
	touch $@

# Pulse is extracted against the compiler's link unit: to C
# (pulse/build/plugin.c) for the Cherry stage 3 (and the source package),
# and, with CHERRY=0, to OCaml for the OCaml one.  (Neither touches its
# stamp: pulse/Makefile knows what is up to date.  With CHERRY=0, the C one
# runs after the OCaml one, so the two never share pulse/ at once.)
.pulse-plugin.src.touch: stage2
	$(MAKE) -C pulse plugin.src FSTAR_EXE=$(abspath $(INSTALLED_FSTAR2_FULL_EXE)) \
	  FSTARC_CUI=$(abspath stage2/fstarc.ml/fstarc.cui)

.pulse-plugin-c.src.touch: stage2 .cherry2.src.touch $(if $(filter 1,$(CHERRY)),,.pulse-plugin.src.touch)
	$(MAKE) -C pulse plugin.src FSTAR_EXE=$(abspath $(INSTALLED_FSTAR2_FULL_EXE)) \
	  FSTARC_CUI=$(abspath stage2/fstarc.c/fstarc.cui) \
	  PULSE_PLUGIN_CODEGEN="$(CHERRY_CUSTARD_CODEGEN)" PULSE_PLUGIN_DIR=build/plugin.c

# F* executable with baked-in Pulse.
.stage3.exe.touch: $(FSTAR3_BUILD_EXE)
$(FSTAR3_FULL_EXE): .pulse-plugin.src.touch
	$(call bold_msg, "BUILD", "STAGE 3 (PULSE)")
	$(MAKE) -C stage3 fstarc-full FSTAR_DUNE_RELEASE=1
	touch $@

# The Cherry one: the compiler's unit with Pulse's linked in, whose globals
# the compiler's main sets up through cherry_link_units_init (cherry.h).
$(FSTAR3_CHERRY_EXE): .pulse-plugin-c.src.touch $(FSTAR2_CHERRY_EXE) .force
	$(call bold_msg, "BUILD", "STAGE 3 (PULSE, CHERRY)")
	+$(MAKE) -f mk/cherry-exe.mk UNIT_DIRS="stage2/fstarc.c pulse/build/plugin.c" \
	  LINK_INITS=Pulse_init_globals OBJDIR=stage3/cherry/obj EXE=$@

# The same, compiled for another target by CHERRY_CROSS_CC (e.g. "clang
# -arch x86_64" on an arm64 Mac).  The checked files do not depend on the
# target, so a package for it needs only this compiler and the OCaml parts
# (krml, fstar.lib) built there; see .github/workflows/build-macos.yml.
FSTAR3_CHERRY_CROSS_EXE := stage3/cherry/cross/bin/fstar.exe
$(FSTAR3_CHERRY_CROSS_EXE): $(FSTAR3_CHERRY_EXE) .force
	$(if $(CHERRY_CROSS_CC),,$(error Set CHERRY_CROSS_CC to the C compiler for the target))
	$(call bold_msg, "BUILD", "STAGE 3 (PULSE, CHERRY, $(CHERRY_CROSS_CC))")
	+$(MAKE) -f mk/cherry-exe.mk UNIT_DIRS="stage2/fstarc.c pulse/build/plugin.c" \
	  LINK_INITS=Pulse_init_globals CHERRY_CC="$(CHERRY_CROSS_CC)" \
	  OBJDIR=stage3/cherry/cross/obj UNIT_OBJDIR=stage3/cherry/cross/obj EXE=$@
.PHONY: cherry-cross-3
cherry-cross-3: $(FSTAR3_CHERRY_CROSS_EXE)

# NB: We pass FSTAR_EXE explicitly since we must use the freshly-built,
# but not-yet-installed, stage3 compiler. The other variables
# (FSTAR_LIB, INCLUDE_PATHS, STAGE3) are set by the pulse makefiles
# themselves, deriving them from the exported FSTAR_ROOT.
.pulse-common.touch: $(FSTAR3_BUILD_EXE)
	$(call bold_msg, "CHECK", "PULSE CORE")
	$(MAKE) -C pulse/ -f mk/lib-common.mk FSTAR_EXE=$(abspath $(FSTAR3_BUILD_EXE))

.pulse-core.touch: $(FSTAR3_BUILD_EXE) .pulse-common.touch
	$(call bold_msg, "CHECK", "PULSE CORE IMPL")
	$(MAKE) -C pulse/ -f mk/lib-core.mk FSTAR_EXE=$(abspath $(FSTAR3_BUILD_EXE))

.pulse-lib.touch: $(FSTAR3_BUILD_EXE) .pulse-common.touch
	$(call bold_msg, "CHECK", "PULSE LIB")
	$(MAKE) -C pulse/ -f mk/lib-pulse.mk FSTAR_EXE=$(abspath $(FSTAR3_BUILD_EXE))

.stage3.src.touch: .stage2.src.touch $(if $(filter 1,$(CHERRY)),.pulse-plugin-c.src.touch,.pulse-plugin.src.touch) .pulse-core.touch .pulse-lib.touch
	touch $@

define install-stage
	$(call bold_msg, "INSTALL", "STAGE $(1)")
	$(MAKE) -C stage$(1) install PREFIX=$(CURDIR)/stage$(1)/out $(2)
	@# ^ pass PREFIX to make sure we don't get it from env
	@# Karamel install (skipped when using an external Karamel executable)
	$(if $(filter 1,$(FSTAR_USE_KRML_EXE)),,$(MAKE) -C karamel install PREFIX=$(CURDIR)/stage$(1)/out LOWSTAR=false)
	touch $@
endef

.install-stage1.touch: export FSTAR_LINK_LIBDIRS=$(LINK_OK)
.install-stage1.touch: .stage1.src.touch karamel $(if $(filter 1,$(CHERRY1)),$(FSTAR1_FULL_EXE)) $(MAYBEFORCE)
	$(call install-stage,1,$(CHERRY_INSTALL_1))

.install-stage2.touch: export FSTAR_LINK_LIBDIRS=$(LINK_OK)
.install-stage2.touch: .stage2.src.touch karamel $(FSTAR2_BUILD_EXE) $(MAYBEFORCE)
	$(call install-stage,2,$(CHERRY_INSTALL_2))

.install-stage3.touch: export FSTAR_LINK_LIBDIRS=$(LINK_OK)
.install-stage3.touch: .stage3.src.touch karamel $(FSTAR3_BUILD_EXE) $(MAYBEFORCE)
	$(call install-stage,3,FSTAR_DUNE_RELEASE=1 $(CHERRY_INSTALL_3))

setlink-%:
	if [ -e out ] && ! [ -h out ]; then echo "ERROR: out/ exists and is not a symbolic link, please remove it"; false; fi
	rm -f out && ln -sf $(CURDIR)/stage$*/out out
	# For compatibility with the previous layout
	mkdir -p bin
	ln -sf $(CURDIR)/out/bin/fstar.exe bin/fstar.exe
	ln -sf $(CURDIR)/.scripts/get_fstar_z3.sh bin/get_fstar_z3.sh

stage1: .install-stage1.touch
.PHONY: 1
1: stage1
	$(MAKE) setlink-1

stage2: .install-stage2.touch
.PHONY: 2
2: stage2
	$(MAKE) setlink-2

stage3: .install-stage3.touch
3: stage3
	$(MAKE) setlink-3

install: export PREFIX?=/usr/local
install: export FSTAR_LINK_LIBDIRS=0 # default is false, but set anyway
install:
	$(call bold_msg, "INSTALL", "STAGE 3")
	$(MAKE) -C stage3 install FSTAR_DUNE_RELEASE=1 $(CHERRY_INSTALL_3)
	$(MAKE) -C karamel install LOWSTAR=false

__do-install-stage1:
	$(call bold_msg, "INSTALL", "STAGE 1")
	$(MAKE) -C stage1 install $(CHERRY_INSTALL_1)
__do-install-stage2:
	$(call bold_msg, "INSTALL", "STAGE 2")
	$(MAKE) -C stage2 install FSTAR_DUNE_RELEASE=1 $(CHERRY_INSTALL_2)
__do-install-stage3:
	$(call bold_msg, "INSTALL", "STAGE 3")
	$(MAKE) -C stage3 install FSTAR_DUNE_RELEASE=1 $(CHERRY_INSTALL_3)

__do-archive: .force
	rm -rf $(PKGTMP)
	# add an 'fstar' top-level directory to the archive
	$(MAKE) $(INSTALL_RULE) PREFIX="$(abspath $(PKGTMP)/fstar)"
	$(MAKE) -C karamel install PREFIX="$(abspath $(PKGTMP)/fstar)" LOWSTAR=false
	$(call bold_msg, "PACKAGE", $(ARCHIVE))
	.scripts/bin-install.sh "$(PKGTMP)/fstar"
	.scripts/mk-package.sh "$(PKGTMP)" "$(ARCHIVE)"
	rm -rf $(PKGTMP)

__do-src-archive: .force
	rm -rf $(PKGTMP) # change the name, this is safe (its overriden) but scary
	$(call bold_msg, "SRC PACKAGE", $(ARCHIVE))
	SRC_INSTALL_CHERRY=$(if $(CHERRY_SRC),1) .scripts/src-install.sh "$(BROOT)" "$(PKGTMP)/fstar"
ifeq ($(PULSE_EXTRA),1)
	# Copy pulse library sources into the source package
	mkdir -p $(PKGTMP)/fstar/pulse
	cp -H -p -r pulse/lib/common               $(PKGTMP)/fstar/pulse/common
	cp -H -p -r pulse/lib/pulse                $(PKGTMP)/fstar/pulse/pulse
endif
ifneq ($(CHERRY_SRC),)
	@# The package builds the Cherry compiler: of the OCaml side, it has
	@# only the library for programs extracted to OCaml (fstar.lib), in
	@# the stage's dune-lib/ project.
	rsync -r --copy-links --filter="- _build" $(BROOT)/dune-lib/ $(PKGTMP)/fstar/dune-lib/
endif
	@# The C of the Cherry compiler's units (SRC=DEST pairs): sources,
	@# headers and unit interfaces, but not the objects built beside them.
	for u in $(CHERRY_SRC); do \
	  dst="$(PKGTMP)/fstar/$${u#*=}" && mkdir -p "$$dst" && \
	  cp -p "$${u%%=*}"/*.c "$${u%%=*}"/*.h "$${u%%=*}"/*.cui "$$dst"/ || exit 1; \
	done
	.scripts/mk-package.sh "$(PKGTMP)" "$(ARCHIVE)"
	rm -rf $(PKGTMP)

# We append the version to the package names, unless
# FSTAR_TAG is set (possibly empty)
FSTAR_TAG ?= -v$(shell cat version.txt)

package-1: .stage1.src.touch $(if $(filter 1,$(CHERRY1)),$(FSTAR1_FULL_EXE)) .force
	env \
	  PKGTMP=_pak1 \
	  BROOT=stage1/ \
	  ARCHIVE=fstar$(FSTAR_TAG)-stage1 \
	  INSTALL_RULE=__do-install-stage1 \
	  $(MAKE) __do-archive

package-2: .stage2.src.touch $(if $(filter 1,$(CHERRY)),$(FSTAR2_CHERRY_EXE)) .force
	env \
	  PKGTMP=_pak2 \
	  BROOT=stage2/ \
	  ARCHIVE=fstar$(FSTAR_TAG) \
	  INSTALL_RULE=__do-install-stage2 \
	  $(MAKE) __do-archive

package-3: .stage3.src.touch $(if $(filter 1,$(CHERRY)),$(FSTAR3_CHERRY_EXE)) .force
	$(MAKE) __package-3

# Packages what stage 3 built, building only the OCaml parts (krml,
# fstar.lib): also for a compiler and checked files built elsewhere
# ($(FSTAR3_CHERRY_CROSS_EXE)).
__package-3: .force
	env \
	  PKGTMP=_pak3 \
	  BROOT=stage3/ \
	  ARCHIVE=fstar$(FSTAR_TAG) \
	  INSTALL_RULE=__do-install-stage3 \
	  $(MAKE) __do-archive

# That of stage 1 carries its compiler's OCaml, or its C with CHERRY1.
package-src-1: .stage1.src.touch $(if $(filter 1,$(CHERRY1)),,.tests1.src.touch) .force
	env \
	  PKGTMP=_srcpak1 \
	  BROOT=stage1/ \
	  ARCHIVE=fstar$(FSTAR_TAG)-stage1-src \
	  $(if $(filter 1,$(CHERRY1)),CHERRY_SRC="stage1/fstarc.c=fstarc.c") \
	  $(MAKE) __do-src-archive

# The source packages of stages 2 and 3 carry the compiler's C, not its
# OCaml, and build the Cherry compiler from it (mk/src_package_mk.mk).
package-src-2: .stage2.src.touch .cherry2.src.touch .force
	env \
	  PKGTMP=_srcpak2 \
	  BROOT=stage2/ \
	  ARCHIVE=fstar$(FSTAR_TAG)-src \
	  CHERRY_SRC="stage2/fstarc.c=fstarc.c" \
	  $(MAKE) __do-src-archive

package-src-3: .stage3.src.touch .cherry2.src.touch .pulse-plugin-c.src.touch .force
	env \
	  PKGTMP=_srcpak3 \
	  BROOT=stage3/ \
	  ARCHIVE=fstar$(FSTAR_TAG)-src \
	  PULSE_EXTRA=1 \
	  CHERRY_SRC="stage2/fstarc.c=fstarc.c pulse/build/plugin.c=pulse-plugin.c" \
	  $(MAKE) __do-src-archive

package: package-3
package-src: package-src-3

test-1-bare: override FSTAR_EXE := $(abspath $(INSTALLED_FSTAR1_FULL_EXE))
test-1-bare: override FSTAR_LIB := $(abspath ulib)
test-1-bare: stage1
	$(MAKE) -C bare-tests FSTAR_EXE=$(FSTAR_EXE) FSTAR_LIB=$(FSTAR_LIB)

test-2-bare: override FSTAR_EXE := $(abspath $(INSTALLED_FSTAR2_FULL_EXE))
test-2-bare: override FSTAR_LIB := $(abspath ulib)
test-2-bare: stage2
	$(MAKE) -C bare-tests FSTAR_EXE=$(FSTAR_EXE) FSTAR_LIB=$(FSTAR_LIB)

test: test-3

test-1: override FSTAR_EXE := $(abspath stage1/out/bin/fstar.exe)
test-1: stage1
	$(MAKE) _test FSTAR_EXE=$(FSTAR_EXE)

_unit-tests-1: override FSTAR_EXE := $(abspath stage1/out/bin/fstar.exe)
_unit-tests-1: stage1
	$(MAKE) _unit-tests FSTAR_EXE=$(FSTAR_EXE)

test-2: override FSTAR_EXE := $(abspath stage2/out/bin/fstar.exe)
test-2: stage2
	$(MAKE) _test FSTAR_EXE=$(FSTAR_EXE)

test-3: override FSTAR_EXE := $(abspath stage3/out/bin/fstar.exe)
test-3: stage3
	# Only test-3 calls test_pulse. The other compilers do not
	# support Pulse.
	$(MAKE) _test _test_pulse FSTAR_EXE=$(FSTAR_EXE) KRML_EXE=$(KRML_EXE)

unit-tests: override FSTAR_EXE := $(abspath stage2/out/bin/fstar.exe)
unit-tests: _unit-tests

# Use directly only at your own risk.
# NB: FSTAR_EXE, KRML_EXE and STAGE3 are set by the pulse test
# makefiles themselves (via the exported FSTAR_ROOT), so we don't pass
# them here.
_test_pulse: _test_pulse_test _test_pulse_examples _test_pulse_custard

_test_pulse_test: karamel
	$(MAKE) -C pulse/test/

_test_pulse_examples: karamel
	$(MAKE) -C pulse/share/pulse/examples/

# The Custard tests that need Pulse. They live under tests/custard rather
# than under pulse/, but they can only be parsed by a compiler with the
# Pulse syntax extension linked in, so they are reached from here (test-3)
# and not from _test, which test-1 and test-2 also run. Their own Makefile
# gates the krml and rustc columns on those tools being present.
_test_pulse_custard: karamel
	$(MAKE) -C tests/custard/pulse/

accept_pulse_test:
	$(MAKE) -C pulse/test/ accept

accept_pulse_examples:
	$(MAKE) -C pulse/share/pulse/examples/ accept

accept_pulse: accept_pulse_test accept_pulse_examples

.PHONY: _test_pulse_test _test_pulse_examples _test_pulse_custard accept_pulse_test accept_pulse_examples accept_pulse

# Use directly only at your own risk.
_test: FSTAR_EXE ?= $(abspath out/bin/fstar.exe)
_test: _unit-tests _examples _doc

need_fstar_exe:
	if [ -z "$(FSTAR_EXE)" ]; then \
		echo "This rule needs FSTAR_EXE defined."; \
		false; \
	fi

_doc: _doc_book_code

# FSTAR_EXE is not passed here: tests/examples/doc self-configure via
# mk/test.mk (FSTAR_EXE ?= $(FSTAR_ROOT)/out/bin/fstar.exe). A stage
# override (e.g. test-1) still reaches these subdirs, since it is passed
# as a command-line variable and thus propagated automatically.
_doc_book_code: need_fstar_exe .force
	+$(MAKE) -C doc/book/code

# The tests and examples extract to C with krml, so make sure Karamel is
# built (and not being rebuilt concurrently) before running them.
_unit-tests: need_fstar_exe karamel .force
	+$(MAKE) -C tests all

_examples: need_fstar_exe karamel .force
	+$(MAKE) -C examples all

# Every interface in ulib and pulse/lib must have an implementation (an .fst,
# or a -model.fst), see .scripts/check_fsti_impls.py.
check-fsti-impls: .force
	$(call bold_msg, "CHECK", "INTERFACES HAVE IMPLEMENTATIONS")
	.scripts/check_fsti_impls.py

ci: .force
	+$(MAKE) check-fsti-impls
	+$(MAKE) 2
	+$(MAKE) test fsharp-test boot-diff test-2-bare stage2-unit-tests

save: stage0_new

# Shared logic for creating a stage0 snapshot from a given stage: with
# CHERRY=1, of its Cherry compiler's C (do-stage0-snapshot-cherry), and of
# its OCaml otherwise.
ifeq ($(CHERRY),1)
do-stage0-snapshot = $(call do-stage0-snapshot-cherry,$(1))
else
do-stage0-snapshot = $(call do-stage0-snapshot-ocaml,$(1))
endif

# A Cherry stage 0 is the compiler's C (without its 12MB unit interface,
# which only plugins need, and it loads none), and the Cherry runtime it is
# built with, which ulib/c may later move away from; the stage 0 Makefile
# (mk/src_package_mk.mk) builds it with cherry-exe.mk.  Stage 1 is Cherry
# only once stage 0 is, so the first such bump is of stage 2 (bump-stage0).
define do-stage0-snapshot-cherry
	$(call bold_msg, "SNAPSHOT", "$(TO) (CHERRY)")
	@if ! [ -d "$(1)/fstarc.c" ]; then \
	  echo "$(1) is not a Cherry compiler; with an OCaml stage 0, a Cherry one is a bump of stage 2 (make bump-stage0)" >&2; \
	  false; fi
	rm -rf "$(TO)"
	SRC_INSTALL_CHERRY=1 .scripts/src-install.sh "$(1)" "$(TO)"
	mkdir "$(TO)/fstarc.c"
	cp -p "$(1)"/fstarc.c/*.c "$(1)"/fstarc.c/*.h "$(TO)/fstarc.c/"
	# Of the compiler's sources, only its hand-written C.
	mv "$(TO)/src/c" "$(TO)/.keep" && rm -rf "$(TO)/src" && mkdir "$(TO)/src" && mv "$(TO)/.keep" "$(TO)/src/c"
	# Of ulib, only the runtime.
	mv "$(TO)/ulib/c" "$(TO)/.keep" && rm -rf "$(TO)/ulib"* && mkdir "$(TO)/ulib" && mv "$(TO)/.keep" "$(TO)/ulib/c"
	rm -rf "$(TO)/karamel"        # only needed in source packages
	rm -f "$(TO)"/fstarc.c/.custard.touch
endef

define do-stage0-snapshot-ocaml
	$(call bold_msg, "SNAPSHOT", "$(TO)")
	rm -rf "$(TO)"
	.scripts/src-install.sh "$(1)" "$(TO)"
	# Trim it a bit...
	rm -rf "$(TO)/src"            # no need for compiler F* sources
	rm -rf "$(TO)/ulib"*          # stage0 does not need its own ulib copy
	rm -rf "$(TO)/dune/libapp"    # we won't even build apps
	rm -rf "$(TO)/dune/tests"     # we won't build tests
	rm -rf "$(TO)/karamel"        # only needed in source packages
	# Custard's own build products: the stamp its single rule touches, and
	# the unit interface, which is 3MB and describes a unit nothing links
	# against -- stage0 is compiled straight from the .ml by dune.
	rm -f "$(TO)"/dune/fstar-guts/*/.custard.touch
	rm -f "$(TO)"/dune/fstar-guts/*/*.cui
endef

# Phony: the directory is no evidence that a snapshot finished.
.PHONY: stage0_new stage0_new_from_stage1
stage0_new: TO=stage0_new
stage0_new: .stage2-for-bump.src.touch
	$(call do-stage0-snapshot,stage2)

# Faster alternative: snapshot from stage1 (only requires building stage1).
stage0_new_from_stage1: TO=stage0_new
stage0_new_from_stage1: .stage1-for-bump.src.touch
	$(call do-stage0-snapshot,stage1)

# Shared logic for finalizing a stage0 bump.
define do-bump-stage0
	$(call bold_msg, "BUMP!")
	# Replace stage0
	rm -rf stage0
	mv stage0_new stage0
	echo 'out' >> stage0/.gitignore
	echo 'cherry' >> stage0/.gitignore
	echo '*.o' >> stage0/.gitignore
	echo '** -diff -merge linguist-generated=true' >> stage0/.gitattributes
	# Now that stage0 supports all features, we can return to a clean state
	# where the 01 makefile is equal to the 12 makefile.
	cp mk/generic-1.mk mk/generic-0.mk
	cp mk/fstar-12.mk mk/fstar-01.mk
	sed -i 's,include mk/generic-1.mk,include mk/generic-0.mk,' mk/fstar-01.mk
	rm -f stage1/dune/fstar-guts/app
	ln -Trsf ulib/ml/app stage1/dune/fstar-guts/app
endef

bump-stage0: stage0_new
	$(do-bump-stage0)

bump-stage0-from-stage1: stage0_new_from_stage1
	$(do-bump-stage0)

# This rule brings a stage0 from an OLD fstar repo. Only useful for migrating.
bring-stage0: .force
	if [ -z "$(FROM)" ]; then echo "FROM not set" >&2; false; fi
	rm -rf stage0
	mkdir stage0
	cp -r $(FROM)/ocaml -T stage0
	ln -Tsrf mk/stage0.mk stage0/Makefile
	echo '/lib' >> stage0/.gitignore
	echo '** -diff -merge' >> stage0/.gitattributes
	echo '** linguist-generated=true' >> stage0/.gitattributes

watch:
	while true; do \
	  $(MAKE) ;\
	  inotifywait -qre close_write,moved_to .; \
	done


### CLEAN

clean-depend: .force
	rm -f stage1/fstarc.checked/.*depend*
	rm -f stage1/ulib.checked/.*depend*
	rm -f stage2/fstarc.checked/.*depend*
	rm -f stage2/ulib.checked/.*depend*
	rm -f stage3/fstarc.checked/.*depend*
	rm -f stage3/ulib.checked/.*depend*

clean-0: .force
	$(call bold_msg, "CLEAN", "STAGE 0")
	$(MAKE) -C stage0 clean

define clean-stage
	$(call bold_msg, "CLEAN", "STAGE $(1)")
	$(MAKE) -C stage$(1) clean
	rm -f stage$(1)/.fstarlock
	rm -rf stage$(1)/fstarc.checked
	rm -rf stage$(1)/fstarc.ml
	rm -rf stage$(1)/fstarc.c stage$(1)/tests.c stage$(1)/cherry
	rm -rf stage$(1)/ulib.checked
	rm -rf stage$(1)/ulib.ml
	rm -rf stage$(1)/ulib.pluginml
endef

clean-1: .force
	$(call clean-stage,1)

clean-2: .force
	$(call clean-stage,2)

clean-3: .force
	$(call bold_msg, "CLEAN", "STAGE 3")
	$(MAKE) -C stage3 clean
	rm -f stage3/.fstarlock
	@# Not stage3/fstarc.ml: unlike stage1's and stage2's, it is a checked-in
	@# symlink to stage2/fstarc.ml, which clean-2 empties.  Removing it makes
	@# the next `make' fail in `install' with no fstarc.cui to copy.
	rm -rf stage3/ulib.ml
	rm -rf stage3/ulib.pluginml
	rm -rf stage3/cherry
	rm -rf pulse/build/checker.checked pulse/build/checker.ml
	rm -rf pulse/build/plugin.checked pulse/build/plugin.ml pulse/build/plugin.c
	rm -rf pulse/build/lib.pulse.checked pulse/build/lib.pulse.ml
	rm -rf pulse/build/lib.core.checked pulse/build/lib.core.ml
	rm -rf pulse/build/lib.common.checked pulse/build/lib.common.ml

clean-boot-diff: .force
	$(call bold_msg, "CLEAN", "STAGE 2+1")
	rm -rf boot-diff/

trim: clean-0 clean-1 clean-2 clean-3 clean-boot-diff

clean: trim
	$(call bold_msg, "CLEAN", "out/")
	# ah.. this is just a symlink, recursive calls above should just trim
	rm -rf out
	rm -rf bin
	rm -rf .lto-cache
	rm -f .*.touch

distclean: clean
	$(call bold_msg, "DISTCLEAN")
	rm -rf _new
	rm -rf _build
	rm -f fstar.tar.gz
	rm -f fstar-*.tar.gz

help:
	echo "Main rules:"
	echo "  build              build the compiler and libraries, and install it in out/"
	echo "  test               run internal tests and examples (implies build)"
	echo "  package            build a binary package"
	echo "  package-src        build a source package (the compiler as C)"
	echo "  clean              clean everything except built packages"
	echo "  install            install F* into your system (by default to /usr/local, set PREFIX to change this)"
	echo
	echo "Optional arguments:"
	echo "  V=1                enable verbose build"
	echo "  ADMIT=1            skip verification (pass '--admit_smt_queries true')"
	echo
	echo "Rules for F* hackers:"
	echo "  all                build all stages, run tests and extract boot-diff sources"
	echo "  0                  build the stage0 compiler (in stage0/)"
	echo "  stage1             build a full stage 1 compiler and libraries"
	echo "  1                  stage1 + set the out/ symlink"
	echo "  stage2             build a full stage 2 compiler and libraries"
	echo "  2                  stage2 + set the out/ symlink"
	echo "  stage3             build stage 2 + Pulse (baked-in plugin and library)"
	echo "  3 (= build)        stage3 + set the out/ symlink"
	echo "  boot-diff          extract src/ with stage2 into boot-diff/ and diff against stage2"
	echo "  package-1          create a binary tar.gz for the stage 1 build"
	echo "  package-2          create a binary tar.gz for the stage 2 build"
	echo "  package-3          create a binary tar.gz for the stage 3 build (= package)"
	echo "  package-src-1      create an OCaml source distribution for the stage 1 build"
	echo "  package-src-2      create a source distribution (C) for the stage 2 build"
	echo "  package-src-3      create a source distribution (C) for the stage 3 build (= package-src)"
	echo "  all-packages       build the four previous rules"
	echo "  clean-depend       remove all .depend files, useful when files change name"
	echo "  trim               clean some buildfiles, but retain any installed F* in out"
	echo "  distclean          remove every generated file"
	echo "  unit-tests         run the smaller unit test suite (implied by test)"
	echo "  check-fsti-impls   check that every .fsti in ulib and pulse/lib has an .fst or -model.fst (implied by ci)"
	echo "  save               copy a trimmed stage2 into stage0_new (essentially snapshotting a package-src-2)"
	echo "  bump-stage0        like save, but replace existing stage0 and reset to a default state"
	echo
	echo "You can set a different default goal by defining FSTAR_DEFAULT_GOAL in your environment."
