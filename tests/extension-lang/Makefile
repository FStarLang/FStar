# This is a very simple Makefile to test the language extensions.
# We define a `tiny` language extension and use it with the file extension `.tiny`.
# I avoid using the mk/test.mk here because it doesn't support other file extensions.

FSTAR_OPT = --load TinyPlugin --lang_extensions tiny --already_cached FStar,Prims --cache_checked_modules --cache_dir .cache
FSTAR_ROOT ?= ../..
FSTAR_EXE ?= $(FSTAR_ROOT)/out/bin/fstar.exe
FSTAR_EXE := $(abspath $(FSTAR_EXE))
include $(FSTAR_ROOT)/mk/plugin.mk

SRCS = Test0DotFst.fst Test1DotTiny.tiny Test2DotTiny.tiny
CHECKED = $(patsubst %,%.done,$(SRCS))

all: $(CHECKED)
.PHONY: all

clean:
	rm -rf .cache
	rm -f $(PLUGIN_OBJS) TinyPlugin.$(PLUGIN_SRC) TinyPlugin.fst.checked
	rm -f TinyPlugin.stamp
	rm -f .depend
.PHONY: clean

# The objects F* dynlinks for TinyPlugin: OCaml ones, or a shared object for
# a Cherry compiler (mk/plugin.mk).
PLUGIN_OBJS = $(if $(FSTAR_IS_CHERRY),TinyPlugin.so,TinyPlugin.cmxs TinyPlugin.cmi TinyPlugin.cmx TinyPlugin.o)

# TinyPlugin is written against the compiler's own modules, so it is checked
# with them in scope; ulib's checked files come last and win, and the
# compiler's are taken as they are (as in tests/custard/plugin).
FSTAR_LIBDIR = $(abspath $(dir $(FSTAR_EXE))../lib/fstar)
TinyPlugin.fst.checked: TinyPlugin.fst $(FSTAR_EXE)
	$(FSTAR_EXE) --with_fstarc --include $(FSTAR_LIBDIR)/ulib.checked \
	  --already_cached Prims,FStar,FStarC --cache_checked_modules TinyPlugin.fst

# The plugin, extracted for the compiler at hand.  272: a plugin exists for
# its top-level registration, the effect this warns about.
# On the compiler too: it leaves a .checked file that is still valid alone, but
# may name what the plugin refers to differently.
TinyPlugin.$(PLUGIN_SRC): TinyPlugin.fst.checked $(FSTAR_EXE)
	$(FSTAR_EXE) --codegen Plugin --odir . --warn_error -272 TinyPlugin.fst

# F* compiles TinyPlugin.ml into TinyPlugin.cmxs only when the .cmxs does not
# exist (FStarC.Main.load_native_tactics); it never notices that an existing one
# is stale, and dynlinking a .cmxs built by an older binary fails with Error 353,
# either as an "interface mismatch" or as an undefined symbol.  This stamp is
# remade precisely when the plugin source or the compiler moved, so drop the
# objects there and let the next --load rebuild them.  Every rule below that runs
# F* (they all pass --load) depends on it.
TinyPlugin.stamp: TinyPlugin.$(PLUGIN_SRC) $(FSTAR_EXE)
	rm -f $(PLUGIN_OBJS)
	touch $@

%.done: % TinyPlugin.stamp
	$(FSTAR_EXE) $(FSTAR_OPT) $<
	touch $@

.depend: TinyPlugin.stamp
	$(FSTAR_EXE) $(FSTAR_OPT) --dep full $(SRCS) -o .depend

include .depend
