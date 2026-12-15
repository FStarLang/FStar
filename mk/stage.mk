FSTAR_ROOT ?= ..
include $(FSTAR_ROOT)/mk/common.mk

ifeq ($(V),)
FSTAR_DUNE_OPTIONS += --no-print-directory
FSTAR_DUNE_OPTIONS += --display=quiet
endif

FSTAR_DUNE_BUILD_OPTIONS := $(FSTAR_DUNE_OPTIONS)
ifeq ($(FSTAR_DUNE_RELEASE),1)
FSTAR_DUNE_BUILD_OPTIONS += --release
endif

.PHONY: _force
_force:

# There can only be one dune instance running in a given project, but we
# could be asked to build several targets at once. So, wrap dune calls
# with flock, if we have it.
ifneq ($(shell which flock),)
LOCKFILE=$(CURDIR)/.fstarlock
DUNE=flock $(LOCKFILE) dune
else
# If flock is not around, at the very least disable parallelism within
# this Makefile, but external calls from the top-level Makefile could
# still pose a problem.
.NOTPARALLEL:
DUNE=dune
endif

tests: _force
	cd dune && $(DUNE) build $(FSTAR_DUNE_BUILD_OPTIONS) tests

fstarc-full: _force
	cd dune && $(DUNE) build $(FSTAR_DUNE_BUILD_OPTIONS) fstarc-full

libapp: _force
	cd dune && $(DUNE) build $(FSTAR_DUNE_BUILD_OPTIONS) libapp

clean: _force
	dune clean $(FSTAR_DUNE_OPTIONS) --root=dune
	if [ -d dune-lib ]; then dune clean $(FSTAR_DUNE_OPTIONS) --root=dune-lib; fi
	rm -rf out

# In a local build, we prefer to symlink the library and checked file
# directories to get better IDE integration, but of course we cannot do
# that on actual install, and must copy all files. Note: this flag is
# also only set by the parent Makefile on Linux, since Mac's ln does not
# support the same options.
ifeq ($(FSTAR_LINK_LIBDIRS),1)
INSTALL_DIR := ln -Tsrf
TRIM_MIMALLOC := true
else
INSTALL_DIR := cp -H -p -r
# Of the mimalloc submodule, a Cherry program needs only the sources it
# compiles (ulib/c/cherry_mimalloc.c) and the license.
TRIM_MIMALLOC = find $(PREFIX)/lib/fstar/ulib/c/mimalloc -mindepth 1 -maxdepth 1 \
  ! -name include ! -name src ! -name LICENSE -exec rm -rf {} +
endif

# NOTE: We install ulib/ and src/ as symlinks, which is useful for
# local installs so VS Code can properly jump between these files,
# and we also avoid unnecessary copies. When building packages, we use
# tar's -h to follow and eliminate all these links.
# With CHERRY_EXE set (CHERRY=1 in the top-level Makefile), the installed
# compiler is the Cherry one, which loads no OCaml plugins, so of the OCaml
# side only the library for programs extracted to OCaml (fstar.lib) is
# installed: dune-lib/ is a project with just that library, and dune does
# not build the OCaml compiler.
ifneq ($(CHERRY_EXE),)
DUNE_INSTALL_ROOT := dune-lib
else
DUNE_INSTALL_ROOT := dune
endif

install: PREFIX ?= $(CURDIR)/out
install: # NOTE: no deps, dune figures it out and rebuilds if needed
	@# We check for absolute so there's no confusion between the makefiles
	@# that call each other. Do NOT just use $(abspath ..) here. Also not use
	@# bashisms or 'expr' (does not work in macos)
	if ! echo '$(PREFIX)' | grep -q '^/' ; then echo "PREFIX (= $(PREFIX)) must be absolute">&2; false; fi
	@# Seems to need one final build?
	cd $(DUNE_INSTALL_ROOT) && $(DUNE) build $(FSTAR_DUNE_BUILD_OPTIONS)
	cd $(DUNE_INSTALL_ROOT) && $(DUNE) install $(FSTAR_DUNE_OPTIONS) --prefix=$(PREFIX)
	@# Install library and its checked files
	rm -rf $(PREFIX)/lib/fstar/ulib
	$(INSTALL_DIR) ulib $(PREFIX)/lib/fstar/ulib
	$(TRIM_MIMALLOC)
	rm -rf $(PREFIX)/lib/fstar/ulib.checked
	$(INSTALL_DIR) ulib.checked $(PREFIX)/lib/fstar/ulib.checked
	echo 'ulib'          > $(PREFIX)/lib/fstar/fstar.include
	echo 'ulib.checked' >> $(PREFIX)/lib/fstar/fstar.include
	@# Install checked files for FStarC
	rm -rf $(PREFIX)/lib/fstar/fstarc
	mkdir -p $(PREFIX)/lib/fstar/fstarc/
	$(INSTALL_DIR) $(FSTAR_ROOT)/src $(PREFIX)/lib/fstar/fstarc/src
	$(INSTALL_DIR) fstarc.checked    $(PREFIX)/lib/fstar/fstarc/src.checked
	echo 'src'          > $(PREFIX)/lib/fstar/fstarc/fstar.include
	echo 'src.checked' >> $(PREFIX)/lib/fstar/fstarc/fstar.include
	@# The compiler's link unit: a plugin is extracted against it
	@# (--custard_link, doc/ref/custard.md section 13), so it is part of
	@# what the compiler installs, exactly as the checked files are.
ifeq ($(CHERRY_EXE),)
	cp -f fstarc.ml/fstarc.cui $(PREFIX)/lib/fstar/fstarc/fstarc.cui
else
	@# CHERRY=1 (top-level Makefile): the compiler is the Cherry one, and so
	@# is the link unit that plugins are extracted against, and whose
	@# header they are compiled against (fstar.exe --cc_plugin).
	mkdir -p $(PREFIX)/bin
	rm -f $(PREFIX)/bin/fstar.exe
	cp $(CHERRY_EXE) $(PREFIX)/bin/fstar.exe
	cp -f $(CHERRY_CUI) $(PREFIX)/lib/fstar/fstarc/fstarc.cui
	cp -f $(dir $(CHERRY_CUI))fstarc.h $(PREFIX)/lib/fstar/fstarc/fstarc.h
endif
	@# If we're not linking, remove the VS code configs, they have paths
	@# into the repo.
ifneq ($(FSTAR_LINK_LIBDIRS),1)
	rm -f $(PREFIX)/lib/fstar/ulib/*.fst.config.json
	rm -f $(PREFIX)/lib/fstar/fstarc/src/*.fst.config.json
endif
