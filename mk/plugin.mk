# What a native plugin for $(FSTAR_EXE) is made of, for the makefiles that
# build one.  --codegen Plugin extracts the compiler's own kind of code:
# OCaml, compiled into a .cmxs, or, for a compiler built with Cherry, C,
# compiled into a shared object (doc/ref/custard.md, section 13.8).
#
#   PLUGIN_SRC      -- the extension of what --codegen Plugin writes
#   PLUGIN_LIB      -- the extension of the plugin --load and --load_cmxs read
#   PLUGIN_COMPILE  -- the fstar.exe helper that compiles the one into the
#                      other: $(FSTAR_EXE) $(PLUGIN_COMPILE) -o X.$(PLUGIN_LIB) X.$(PLUGIN_SRC)
#
# The includer sets FSTAR_EXE first.

ifeq ($(shell $(FSTAR_EXE) --version 2>/dev/null | grep -c '^compiler=Cherry'),1)
FSTAR_IS_CHERRY := 1
PLUGIN_SRC      := c
PLUGIN_LIB      := so
PLUGIN_COMPILE  := --cc_plugin
else
FSTAR_IS_CHERRY :=
PLUGIN_SRC      := ml
PLUGIN_LIB      := cmxs
PLUGIN_COMPILE  := --ocamlopt_plugin
endif
