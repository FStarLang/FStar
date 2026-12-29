FSTAR_ROOT ?= ../..
include $(FSTAR_ROOT)/mk/test.mk
include $(FSTAR_ROOT)/mk/plugin.mk

# This tests that the semiring tactic can be made into a plugin.
# We should make it so in the library and just remove this, along
# with its hacks.

all: $(OUTPUT_DIR)/CanonCommSemiring.interpreted $(OUTPUT_DIR)/CanonCommSemiring.native

# NOTE: This is overriding the default rule in test.mk.
# If you add explicit dependencies here, it will fall back to the default rule.
$(OUTPUT_DIR)/%.ml:
	$(call msg, "EXTRACT", $<)
	$(FSTAR) --codegen Plugin $<
	cat $*.ml.fixup >> $@

$(OUTPUT_DIR)/%.cmxs: $(OUTPUT_DIR)/%.ml
	$(call msg, "OCAMLOPT", $<)
	$(FSTAR_EXE) --ocamlopt_plugin -o $@ $<

# A Cherry compiler's plugin is C, which the OCaml fixup cannot be appended
# to: canon_semiring_aux, whose arguments are tactics, has no native
# registration there, and runs interpreted.
$(OUTPUT_DIR)/%.so: $(CACHE_DIR)/%.fst.checked
	$(call msg, "EXTRACT", $<)
	$(FSTAR) --codegen Plugin $<
	$(call msg, "CC", $*.c)
	$(FSTAR_EXE) --cc_plugin -o $@ $(OUTPUT_DIR)/$*.c

# --cc_plugin must not need the C compiler that fstar.exe was built with, which
# a binary package's user may not have (issue #5051): with only a (fake) clang
# in the PATH, it runs that one.  A compiler that cannot be run is an error
# that mentions FSTAR_CC, and one set there is not replaced by another.
ifeq ($(FSTAR_IS_CHERRY),1)
all: $(OUTPUT_DIR)/cc_plugin_fallback.test
endif

$(OUTPUT_DIR)/cc_plugin_fallback.test: $(FSTAR_EXE)
	$(call msg, "CHECK CC_PLUGIN")
	rm -rf $@.bin && mkdir -p $@.bin
	printf '#!/bin/sh\nexit 0\n' > $@.bin/clang && chmod +x $@.bin/clang
	env FSTAR_CC= PATH="$(abspath $@.bin)" $(abspath $(FSTAR_EXE)) --cc_plugin
	! env FSTAR_CC=no-such-cc PATH="$(abspath $@.bin)" $(abspath $(FSTAR_EXE)) --cc_plugin >$@.out 2>&1
	grep -q ' no-such-cc: ' $@.out
	grep -q 'environment variable FSTAR_CC' $@.out
	! grep -q 'Unexpected error' $@.out
	touch $@

# REMARK: --load will compile $*.ml if $*.cmxs does not exist, but we
# compile it before and use --load_cmxs
$(OUTPUT_DIR)/%.native: $(OUTPUT_DIR)/%.$(PLUGIN_LIB) %.fst %.Test.fst
	$(call msg, "CHECK NATIVE", $<)
	$(FSTAR) --load_cmxs $* $*.Test.fst
	@touch $@

$(OUTPUT_DIR)/%.interpreted: $(CACHE_DIR)/%.fst.checked %.Test.fst
	$(call msg, "CHECK INTERP", $<)
	$(FSTAR) $*.Test.fst
	@touch $@
