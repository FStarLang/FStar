# A plugin whose implementation is target-specific: Tac.fsti is common,
# Tac-ocaml.fst implements it.  --codegen Plugin must name the extracted unit
# and entry module Tac, not Tac-ocaml, and the plugin must then serve the
# common file UseTac.fst.

FSTAR_ROOT ?= ../../..
FSTAR_EXE ?= $(FSTAR_ROOT)/out/bin/fstar.exe
FSTAR_EXE := $(abspath $(FSTAR_EXE))
include $(FSTAR_ROOT)/mk/plugin.mk

CACHE_DIR := _cache
OUTPUT_DIR := _output

FSTAR = $(FSTAR_EXE) --cache_dir $(CACHE_DIR) --odir $(OUTPUT_DIR) \
	--already_cached Prims,FStar $(OTHERFLAGS)

all: verify

verify:
	mkdir -p $(CACHE_DIR) $(OUTPUT_DIR)
	$(FSTAR) --cache_checked_modules Tac.fsti
	$(FSTAR) --cache_checked_modules Tac-ocaml.fst
	$(FSTAR) --codegen Plugin Tac-ocaml.fst
	$(FSTAR_EXE) $(PLUGIN_COMPILE) -o $(OUTPUT_DIR)/Tac.$(PLUGIN_LIB) $(OUTPUT_DIR)/Tac.$(PLUGIN_SRC)
	$(FSTAR) --load_cmxs Tac UseTac.fst
	$(FSTAR) --codegen Plugin $(CACHE_DIR)/Tac-ocaml.fst.checked
	$(FSTAR_EXE) $(PLUGIN_COMPILE) -o $(OUTPUT_DIR)/Tac.$(PLUGIN_LIB) $(OUTPUT_DIR)/Tac.$(PLUGIN_SRC)
	$(FSTAR) --load_cmxs Tac UseTac.fst
	$(FSTAR) --include . --cache_checked_modules Hier/NestedTac.fsti
	$(FSTAR) --include . --cache_checked_modules Hier/NestedTac-ocaml.fst
	$(FSTAR) --include . --codegen Plugin Hier/NestedTac-ocaml.fst
	$(FSTAR_EXE) $(PLUGIN_COMPILE) -o $(OUTPUT_DIR)/Hier_NestedTac.$(PLUGIN_LIB) $(OUTPUT_DIR)/Hier_NestedTac.$(PLUGIN_SRC)
	$(FSTAR) --include . --load_cmxs Hier_NestedTac UseHierTac.fst

accept depend:

clean:
	rm -rf $(CACHE_DIR) $(OUTPUT_DIR)

.PHONY: all verify accept depend clean
