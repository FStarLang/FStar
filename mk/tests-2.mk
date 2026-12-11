FSTAR_OPTIONS += --lax

DEPFLAGS += --already_cached '+FStarC.*,-FStarC.Tests.*'

# hack, reuse checked files from guts
OTHERFLAGS += --include $(CACHE_DIR)/../fstarc.checked
DEPFLAGS += --include $(CACHE_DIR)/../fstarc.checked

ROOTS :=
ROOTS += $(SRC)/tests/FStarC.Tests.Test.fst

CUSTARD_UNIT    := fstarctests
CUSTARD_ROOT    := $(SRC)/tests/FStarC.Tests.Test.fst
ifeq ($(TESTS_CHERRY),1)
# Cherry (the top-level Makefile): one whole program, the compiler with the
# tests, whose main is the tests'.  The compiler's entrypoints file names
# what its hand-written C reaches by name, as in mk/fstar-12.mk.
CUSTARD_ENTRIES := --custard_main FStarC.Tests.Test.main
CUSTARD_ENTRIES += --custard_entrypoints src/custard/entrypoints.txt
CUSTARD_DEPS    := src/custard/entrypoints.txt
else
# OCaml: the tests are a second link unit, compiled against the compiler's
# .cui (doc/ref/custard.md, section 13) rather than into it, exactly as an
# out-of-tree plugin is.  The entry point is the one the executable's own
# main file calls.
CUSTARD_ENTRIES := --custard_entry FStarC.Tests.Test.main
CUSTARD_LINK    := $(OUTPUT_DIR)/../fstarc.ml/fstarc.cui
endif

include mk/generic-1.mk
