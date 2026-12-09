# Clients of the checker's native exception support (raises/raise/try/catch).
# These depend only on the checker ABI in Pulse.Lib.Outcome, not on the
# verified effect libraries in pulse/lib/pulse/lib/effects. Besides verifying
# every module, the default target checks extraction goldens, refuses
# standalone C, and runs the native runtime on OCaml, F# (if dotnet is
# installed) and Cherry, both whole-program and separately compiled.
# See README.md.

PULSE_ROOT ?= ../../../..
OTHERFLAGS += --z3rlimit 10
include $(PULSE_ROOT)/mk/test.mk

# Standalone C has no native exception runtime. Source and cached extraction
# must refuse rather than fall back to the old outcome/goto implementation.
.PHONY: check-native-extraction
check-native-extraction: $(CACHE_DIR)/Example.NativeExceptions.Basic.fst.checked $(CACHE_DIR)/Example.NativeExceptions.Extraction.fst.checked $(CACHE_DIR)/Example.NativeExceptions.NoExtract.fst.checked
	set -eu; \
	for input in source checked; do \
	  for entry in Basic.early_return Basic.deferred_free Basic.catch_then_continue Basic.locally_defined Basic.countdown Extraction.handled_bool; do \
	    if [ "$$input" = source ] && [ "$$entry" != Basic.early_return ] && [ "$$entry" != Extraction.handled_bool ]; then continue; fi; \
	    module=$${entry%.*}; \
	    file=Example.NativeExceptions.$$module.fst; \
	    force=--force; \
	    if [ "$$input" = checked ]; then file=$(CACHE_DIR)/$$file.checked; force=; fi; \
	    output=$(OUTPUT_DIR)/native-reject-C-$$input-$$entry.c; \
	    rm -f "$$output"; \
	    if $(filter-out --cache_checked_modules,$(FSTAR)) $$force --codegen C --custard_monomorphize_types true \
	      --custard_entry Example.NativeExceptions.$$entry $$file -o "$$output" > "$$output.log" 2>&1; then \
	      echo "Unexpected C extraction success: $$input $$entry"; exit 1; \
	    fi; \
	    grep -E "Error (322|368)" "$$output.log"; \
	    grep -E "Native Pulse exceptions require|C has no exceptions" "$$output.log"; \
	    test ! -e "$$output"; \
	  done; \
	done
	$(FSTAR) --codegen C --custard_monomorphize_types true \
	  --custard_entry Example.NativeExceptions.Extraction.raw_outcome \
	  --custard_entry Example.NativeExceptions.Extraction.implicit_call \
	  --custard_entry Example.NativeExceptions.Extraction.normal_scope \
	  $(CACHE_DIR)/Example.NativeExceptions.Extraction.fst.checked \
	  -o $(OUTPUT_DIR)/Native_raw.c
	$(CC) -std=c11 -Wall -Wextra -Werror -I$(OUTPUT_DIR) \
	  -I$(shell $(FSTAR_EXE) --locate_lib)/ulib/c \
	  -c $(OUTPUT_DIR)/Native_raw.c -o $(OUTPUT_DIR)/Native_raw.o
	set -eu; \
	for input in source checked; do \
	  file=Example.NativeExceptions.NoExtract.fst; flags=--force; \
	  if [ "$$input" = checked ]; then \
	    file=$(CACHE_DIR)/$$file.checked; flags=; \
	  fi; \
	  output=$(OUTPUT_DIR)/native-noextract-$$input.ml; \
	  rm -f "$$output"; \
	  if $(filter-out --cache_checked_modules,$(FSTAR)) $$flags --codegen OCaml \
	    --custard_entry Example.NativeExceptions.NoExtract.blocked $$file -o "$$output" \
	    > "$$output.log" 2>&1; then \
	    echo "Unexpected extraction success with pulse.noextract: $$input"; exit 1; \
	  fi; \
	  grep -F "Native Pulse exceptions cannot" "$$output.log"; \
	  test ! -e "$$output"; \
	done

all: check-native-extraction

# Callers of raising functions extract as ordinary code, also to standalone C.
# Custard must see a call to a raising function as impure: one whose outcome
# is unused must not be dropped.
# raiser_as_data reaches a native raiser, so it is OCaml only.
C_CALLERS := calls_ext ignores_ext takes_raiser
CALLERS := $(C_CALLERS) raiser_as_data
.PHONY: check-callers-extraction
check-callers-extraction: $(CACHE_DIR)/Example.NativeExceptions.Callers.fst.checked
	$(FSTAR) --codegen OCaml $(foreach e,$(CALLERS),--custard_entry Example.NativeExceptions.Callers.$(e)) \
	  $< -o $(OUTPUT_DIR)/Native_callers.ml
	$(FSTAR) --codegen C --custard_monomorphize_types true \
	  $(foreach e,$(C_CALLERS),--custard_entry Example.NativeExceptions.Callers.$(e)) \
	  $< -o $(OUTPUT_DIR)/Native_callers.c
	$(CC) -std=c11 -Wall -Wextra -Werror -I$(OUTPUT_DIR) \
	  -I$(shell $(FSTAR_EXE) --locate_lib)/ulib/c \
	  -c $(OUTPUT_DIR)/Native_callers.c -o $(OUTPUT_DIR)/Native_callers.o
	set -eu; for f in Native_callers.ml Native_callers.c; do \
	  sed -n '/ignores_ext/,$$p' $(OUTPUT_DIR)/$$f | grep -q 'ext_raiser'; \
	done
all: check-callers-extraction

NATIVE_CHECKED := $(CACHE_DIR)/Example.NativeExceptions.Runtime.fst.checked
NATIVE_BOUNDARY := $(CACHE_DIR)/Example.NativeExceptions.Boundary.fst.checked
NATIVE_ENTRIES := --custard_entry Example.NativeExceptions.Runtime.test --custard_entry Example.NativeExceptions.Runtime.stress

# Client checking sees only Boundary's interface. Extraction also depends
# on its hidden implementation, even when the interface has not changed.
$(OUTPUT_DIR)/Native_runtime.ml: $(NATIVE_CHECKED) $(NATIVE_BOUNDARY) $(FSTAR_EXE) Makefile
	$(FSTAR) --codegen OCaml $(NATIVE_ENTRIES) $< -o $@

$(OUTPUT_DIR)/native.exe: $(OUTPUT_DIR)/Native_runtime.ml native_driver.ml
	cp native_driver.ml $(OUTPUT_DIR)/
	cd $(OUTPUT_DIR) && $(FSTAR_EXE) --ocamlopt Native_runtime.ml native_driver.ml -o native.exe

$(OUTPUT_DIR)/Native_runtime.fs: $(NATIVE_CHECKED) $(NATIVE_BOUNDARY) $(FSTAR_EXE) Makefile
	$(FSTAR) --codegen FSharp $(NATIVE_ENTRIES) $< -o $@

# Cherry writes the implementation and header together. Regenerate both if
# either disappears; concurrent snapshot checks must not invoke it twice.
$(OUTPUT_DIR)/Native_runtime.c $(OUTPUT_DIR)/Native_runtime.h &: $(NATIVE_CHECKED) $(NATIVE_BOUNDARY) $(FSTAR_EXE) Makefile
	$(FSTAR) --codegen Cherry --custard_monomorphize_types true \
	  $(NATIVE_ENTRIES) $< -o $(OUTPUT_DIR)/Native_runtime.c

# Compare the complete emitted files, including the Cherry ABI and ownership
# helpers. Use test.mk's .diff/.accept rules; normal tests never bless drift.
NATIVE_GOLDENS := Native_runtime.ml Native_runtime.c Native_runtime.h
.PHONY: check-native-goldens accept-native-goldens
check-native-goldens: $(addprefix $(OUTPUT_DIR)/,$(addsuffix .diff,$(NATIVE_GOLDENS)))
accept-native-goldens: $(addprefix $(OUTPUT_DIR)/,$(addsuffix .accept,$(NATIVE_GOLDENS)))
all: check-native-goldens

CHERRY_INC := $(shell $(FSTAR_EXE) --locate_lib)/ulib/c
CHERRY_CC ?= $(CC)
CHERRY_CFLAGS ?= -std=c11 -g -DCHERRY_DEBUG -fsanitize=address,undefined -fno-sanitize-recover=undefined
$(OUTPUT_DIR)/native-cherry-O%.exe: $(OUTPUT_DIR)/Native_runtime.c $(OUTPUT_DIR)/Native_runtime.h native_driver.c $(CHERRY_INC)/cherry.c $(CHERRY_INC)/cherry.h Makefile
	$(CHERRY_CC) $(CHERRY_CFLAGS) -O$* -Wall -Wextra -Werror \
	  -I$(OUTPUT_DIR) -I$(CHERRY_INC) $< native_driver.c $(CHERRY_INC)/cherry.c -o $@

.PHONY: native-ocaml native-fsharp native-cherry native-separate native-separate-ocaml native-separate-cherry
native-ocaml: $(OUTPUT_DIR)/native.exe $(OUTPUT_DIR)/Native_runtime.ml.diff
	$<
native-fsharp: $(OUTPUT_DIR)/Native_runtime.fs native_driver.fsx
	cp native_driver.fsx $(OUTPUT_DIR)/
	cd $(OUTPUT_DIR) && DOTNET_CLI_TELEMETRY_OPTOUT=1 dotnet fsi --exec native_driver.fsx
native-cherry: $(OUTPUT_DIR)/native-cherry-O0.exe $(OUTPUT_DIR)/native-cherry-O2.exe $(OUTPUT_DIR)/Native_runtime.c.diff $(OUTPUT_DIR)/Native_runtime.h.diff
	ASAN_OPTIONS=detect_leaks=1 $(OUTPUT_DIR)/native-cherry-O0.exe
	ASAN_OPTIONS=detect_leaks=1 $(OUTPUT_DIR)/native-cherry-O2.exe

# These are independent compiler invocations, not a split of one whole-program
# extraction. The client must import the library's native ABI through its .cui.
NATIVE_EXPORTS := $(foreach e,choose deliver invoke,--custard_entry Example.NativeExceptions.Boundary.$(e))
# Native functions return Pulse.Lib.Outcome data, so a polymorphic native export is
# subject to Cherry's usual restriction on polymorphic datatypes instantiated at
# a type variable. Export only the concrete instances; clients specialize choose.
NATIVE_C_EXPORTS := $(foreach e,deliver invoke,--custard_entry Example.NativeExceptions.Boundary.$(e))
NATIVE_ML_SPLIT := $(OUTPUT_DIR)/native-ocaml-split
NATIVE_C_SPLIT := $(OUTPUT_DIR)/native-cherry-split

$(NATIVE_ML_SPLIT)/Native_boundary.cui $(NATIVE_ML_SPLIT)/Native_boundary.ml &: $(NATIVE_BOUNDARY) $(FSTAR_EXE) Makefile
	mkdir -p $(NATIVE_ML_SPLIT)
	$(FSTAR) --codegen OCaml --custard_unit Native_boundary $(NATIVE_EXPORTS) \
	  --odir $(NATIVE_ML_SPLIT) $<

$(NATIVE_ML_SPLIT)/Native_runtime.ml: $(NATIVE_CHECKED) $(NATIVE_ML_SPLIT)/Native_boundary.cui $(FSTAR_EXE) Makefile
	$(FSTAR) --codegen OCaml --custard_link $(NATIVE_ML_SPLIT)/Native_boundary.cui \
	  $(NATIVE_ENTRIES) $< -o $@
	grep -q 'Native_boundary.example_NativeExceptions_Boundary_choose' $@
	! grep -q '^let .*example_NativeExceptions_Boundary_choose' $@

$(NATIVE_ML_SPLIT)/native.exe: $(NATIVE_ML_SPLIT)/Native_boundary.ml $(NATIVE_ML_SPLIT)/Native_runtime.ml native_driver.ml Makefile
	cp native_driver.ml $(NATIVE_ML_SPLIT)/
	cd $(NATIVE_ML_SPLIT) && $(FSTAR_EXE) --ocamlopt -I . Native_boundary.ml Native_runtime.ml native_driver.ml -o native.exe

$(NATIVE_C_SPLIT)/Native_boundary.cui $(NATIVE_C_SPLIT)/Native_boundary.c $(NATIVE_C_SPLIT)/Native_boundary.h &: $(NATIVE_BOUNDARY) $(FSTAR_EXE) Makefile
	mkdir -p $(NATIVE_C_SPLIT)
	$(FSTAR) --codegen Cherry --custard_monomorphize_types true \
	  --custard_unit Native_boundary $(NATIVE_C_EXPORTS) --odir $(NATIVE_C_SPLIT) $<

$(NATIVE_C_SPLIT)/Native_runtime.c $(NATIVE_C_SPLIT)/Native_runtime.h &: $(NATIVE_CHECKED) $(NATIVE_C_SPLIT)/Native_boundary.cui $(FSTAR_EXE) Makefile
	$(FSTAR) --codegen Cherry --custard_monomorphize_types true \
	  --custard_link $(NATIVE_C_SPLIT)/Native_boundary.cui \
	  $(NATIVE_ENTRIES) $< -o $(NATIVE_C_SPLIT)/Native_runtime.c

$(NATIVE_C_SPLIT)/client-O%.o: $(NATIVE_C_SPLIT)/Native_runtime.c $(NATIVE_C_SPLIT)/Native_runtime.h $(NATIVE_C_SPLIT)/Native_boundary.h $(CHERRY_INC)/cherry.h Makefile
	$(CHERRY_CC) $(CHERRY_CFLAGS) -O$* -Wall -Wextra -Werror \
	  -I$(NATIVE_C_SPLIT) -I$(CHERRY_INC) -c $< -o $@
	nm -u $@ | grep -qw Example_NativeExceptions_Boundary_deliver
	nm -u $@ | grep -qw Example_NativeExceptions_Boundary_invoke

$(NATIVE_C_SPLIT)/native-O%.exe: $(NATIVE_C_SPLIT)/client-O%.o $(NATIVE_C_SPLIT)/Native_boundary.c $(NATIVE_C_SPLIT)/Native_boundary.h native_driver.c $(CHERRY_INC)/cherry.c $(CHERRY_INC)/cherry.h Makefile
	$(CHERRY_CC) $(CHERRY_CFLAGS) -O$* -Wall -Wextra -Werror \
	  -I$(NATIVE_C_SPLIT) -I$(CHERRY_INC) $< \
	  $(NATIVE_C_SPLIT)/Native_boundary.c native_driver.c $(CHERRY_INC)/cherry.c -o $@

native-separate: native-separate-ocaml
native-separate-ocaml: $(NATIVE_ML_SPLIT)/native.exe
	$(NATIVE_ML_SPLIT)/native.exe
ifneq ($(NOCHERRY),1)
native-separate: native-separate-cherry
endif
native-separate-cherry: $(NATIVE_C_SPLIT)/native-O0.exe $(NATIVE_C_SPLIT)/native-O2.exe
	ASAN_OPTIONS=detect_leaks=1 $(NATIVE_C_SPLIT)/native-O0.exe
	ASAN_OPTIONS=detect_leaks=1 $(NATIVE_C_SPLIT)/native-O2.exe

all: native-ocaml native-separate
ifneq ($(NOCHERRY),1)
all: native-cherry
endif
ifneq ($(shell command -v dotnet 2>/dev/null),)
all: native-fsharp
endif
