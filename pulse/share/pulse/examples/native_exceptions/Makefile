# Clients of the checker's native exception support (raises/raise/try/catch).
# These depend only on Pulse.Lib.Outcome, not on the verified effect libraries
# in pulse/lib/pulse/lib/effects. Besides verifying every module, the default
# target checks that extraction of native exception code is refused, while
# ordinary outcome data in the same module still extracts. See README.md.

PULSE_ROOT ?= ../../../..
OTHERFLAGS += --z3rlimit 10
include $(PULSE_ROOT)/mk/test.mk

# Extraction of native exceptions is not yet supported. Both source and cached
# extraction must refuse, on every backend, rather than fall back to the opaque
# verification body. pulse.noextract does not bypass the refusal. Callers of a
# raising function are refused too, even when the checker has discharged the
# exceptional branch and the caller has no exception node of its own.
REFUSED := Basic.early_return Basic.catch_then_continue Basic.deferred_free Basic.countdown NoExtract.blocked \
  Callers.calls_ext Callers.ignores_ext Callers.takes_raiser Callers.raiser_as_data
.PHONY: check-extraction-refused
check-extraction-refused: $(CACHE_DIR)/Example.NativeExceptions.Basic.fst.checked $(CACHE_DIR)/Example.NativeExceptions.NoExtract.fst.checked \
  $(CACHE_DIR)/Example.NativeExceptions.Callers.fst.checked
	set -eu; \
	for input in source checked; do \
	  for codegen in OCaml C; do \
	    for entry in $(REFUSED); do \
	      module=$${entry%.*}; \
	      file=Example.NativeExceptions.$$module.fst; force=--force; \
	      if [ "$$input" = checked ]; then file=$(CACHE_DIR)/$$file.checked; force=; fi; \
	      output=$(OUTPUT_DIR)/native-refused-$$codegen-$$input-$$entry.out; \
	      rm -f "$$output"; \
	      if $(filter-out --cache_checked_modules,$(FSTAR)) $$force --codegen $$codegen \
	        --custard_entry Example.NativeExceptions.$$entry $$file -o "$$output" \
	        > "$$output.log" 2>&1; then \
	        echo "Unexpected extraction success: $$codegen $$input $$entry"; exit 1; \
	      fi; \
	      grep -F "Extraction of Pulse native exceptions is not yet supported" "$$output.log"; \
	      test ! -e "$$output"; \
	    done; \
	  done; \
	done
	$(FSTAR) --codegen OCaml --custard_entry Example.NativeExceptions.Basic.raw_raise \
	  $(CACHE_DIR)/Example.NativeExceptions.Basic.fst.checked -o $(OUTPUT_DIR)/Native_raw.ml
	for codegen in OCaml C; do \
	  $(FSTAR) --codegen $$codegen --custard_entry Example.NativeExceptions.Callers.plain \
	    $(CACHE_DIR)/Example.NativeExceptions.Callers.fst.checked -o $(OUTPUT_DIR)/Native_callers_plain.$$codegen || exit 1; \
	done

all: check-extraction-refused
