FSTAR_ROOT ?= ../..
SUBDIRS += emacs
include $(FSTAR_ROOT)/mk/test.mk

all: test_target_lookup
.PHONY: test_target_lookup
test_target_lookup:
	python3 test-target-lookup.py "$(FSTAR_EXE)"

INCR_TEST_FILES := $(wildcard $(FSTAR_ROOT)/ulib/*.fst  $(FSTAR_ROOT)/ulib/*.fsti)

.PHONY: test_incremental test_ide_without_file test_module_completion
test_incremental: $(patsubst $(FSTAR_ROOT)/ulib/%, %.test-incr, $(INCR_TEST_FILES))

test_ide_without_file:
	$(FSTAR_EXE) --ide TestNoFile.fst < idewithoutfile.in

test_module_completion:
	python3 test-module-completion.py "$(FSTAR_EXE)"

%.test-incr: $(FSTAR_ROOT)/ulib/%
	$(call msg, "IDE_INCR", $<)
	python3 test-incremental.py $(FSTAR_EXE) $< $(if $(V),,>/dev/null)
	@touch $@

all: test_incremental test_ide_without_file test_module_completion
