# Benchmarks comparing the Cherry backend (cherry.md) with the OCaml and F#
# backends on the same F* programs.  Not part of `make test`: run
#
#   make            build every benchmark with every backend
#   make bench      build, then time them (RUNS=5 runs each; median time
#                   and peak RSS), printing a markdown table; Cherry links
#                   mimalloc, and also runs with the system malloc, and with
#                   the mimalloc and jemalloc shared libraries where installed
#
# BACKENDS selects a subset (cherry ocaml ocaml-hand fsharp lean koka); F# is
# left out when no .NET 10 SDK is installed, and Lean and Koka when their
# compilers (LEAN and LEANC, KOKA) are not found.  lean/ and koka/ hold
# hand-written ports of the F* programs, for comparison with the reference
# counting of Lean 4 ("Counting Immutable Beans") and Koka ("Perceus"), and
# ocaml/ hand-written OCaml ones (ocaml-hand), which separate the cost of
# F*'s OCaml extraction from that of OCaml itself.  Each program
# checks its own result and exits non-zero on a wrong one, which the runner
# reports.
FSTAR_ROOT ?= ../../..

BENCHES ?= BenchRBMap BenchBinaryTrees BenchCFold BenchNQueens BenchStrings BenchClosures \
  BenchPoints BenchQSort BenchParse

# Benchmarks a backend does not run: OCaml and F# realize
# FStar.ImmutableArray.upd by copying the whole array, which makes QSort
# quadratic in each array's size there.
SKIP_ocaml ?= BenchQSort
SKIP_fsharp ?= BenchQSort

DOTNET ?= dotnet
DOTNET10 := $(shell $(DOTNET) --list-sdks 2>/dev/null | grep -c "^1[0-9]\.")
LEAN ?= lean
LEANC ?= leanc
KOKA ?= koka
HAVE_LEAN := $(shell command -v $(LEAN) >/dev/null 2>&1 && command -v $(LEANC) >/dev/null 2>&1 && echo lean)
HAVE_KOKA := $(shell command -v $(KOKA) >/dev/null 2>&1 && echo koka)
BACKENDS ?= cherry ocaml ocaml-hand $(if $(filter-out 0,$(DOTNET10)),fsharp) $(HAVE_LEAN) $(HAVE_KOKA)

# Cherry links mimalloc statically (cherry.md, Allocation).  It is also built
# with the system malloc (cherry+system), which is also run with these mallocs,
# when they are installed, through LD_PRELOAD: the runtime allocates every
# cell with malloc, so the allocator is a large part of its time.
LIBDIRS = /usr/lib/x86_64-linux-gnu /usr/lib64 /usr/lib /usr/local/lib
MIMALLOC ?= $(firstword $(wildcard $(addsuffix /libmimalloc.so*,$(LIBDIRS))))
JEMALLOC ?= $(firstword $(wildcard $(addsuffix /libjemalloc.so*,$(LIBDIRS))))
PRELOADS = $(if $(MIMALLOC),mimalloc=$(MIMALLOC)) $(if $(JEMALLOC),jemalloc=$(JEMALLOC))
RUN_BACKENDS ?= $(filter cherry,$(BACKENDS)) \
  $(if $(filter cherry,$(BACKENDS)),cherry+system $(foreach p,$(PRELOADS),cherry+$(firstword $(subst =, ,$(p))))) \
  $(filter-out cherry,$(BACKENDS))

RUNS ?= 5
comma := ,
space := $(subst ,, )
# As the compiler's own Cherry build: clang where there is one, with ThinLTO
# over the program, the runtime and mimalloc (GCC: -flto=auto).
CHERRY_CC ?= $(firstword $(foreach c,clang clang-22 clang-21 clang-20 clang-19 clang-18,\
  $(if $(shell command -v $(c) 2>/dev/null),$(c))) gcc)
CHERRY_LTO ?= $(if $(shell $(CHERRY_CC) --version 2>/dev/null | grep -i clang),-flto=thin,-flto=auto)
CHERRY_CFLAGS ?= -O2 -DNDEBUG $(CHERRY_LTO)
OCAMLOPT_FLAGS ?= -O3
OCAMLOPT ?= ocamlfind ocamlopt
LEANC_FLAGS ?= -O3 -DNDEBUG
KOKA_FLAGS ?= -O2

include $(FSTAR_ROOT)/mk/test.mk

CHERRY_INC = $(shell $(FSTAR_EXE) --locate_lib)/ulib/c

$(OUTPUT_DIR)/cherry/%.c: $(CACHE_DIR)/%.fst.checked $(FSTAR_EXE)
	$(call msg, "CHERRY", $*)
	@mkdir -p $(dir $@)
	$(FSTAR) --codegen Cherry \
	  --custard_main $*.main $*.fst -o $@

$(OUTPUT_DIR)/cherry/mimalloc.o:
	$(call msg, "CC", mimalloc)
	@mkdir -p $(dir $@)
	$(Q)$(CHERRY_CC) -std=c11 $(CHERRY_CFLAGS) -I$(CHERRY_INC)/mimalloc/include \
	  -c $(CHERRY_INC)/cherry_mimalloc.c -o $@

$(OUTPUT_DIR)/cherry/%.exe: $(OUTPUT_DIR)/cherry/%.c $(OUTPUT_DIR)/cherry/mimalloc.o
	$(call msg, "CC", $*)
	$(Q)$(CHERRY_CC) -std=c11 $(CHERRY_CFLAGS) -I$(CHERRY_INC) $< $(CHERRY_INC)/cherry.c \
	  $(OUTPUT_DIR)/cherry/mimalloc.o -pthread -o $@

$(OUTPUT_DIR)/cherry/%.system.exe: $(OUTPUT_DIR)/cherry/%.c
	$(call msg, "CC", $*.system)
	$(Q)$(CHERRY_CC) -std=c11 $(CHERRY_CFLAGS) -I$(CHERRY_INC) $< $(CHERRY_INC)/cherry.c -o $@

$(OUTPUT_DIR)/ocaml/%.ml: $(CACHE_DIR)/%.fst.checked $(FSTAR_EXE)
	$(call msg, "CUSTARD", $*)
	@mkdir -p $(dir $@)
	$(FSTAR) --codegen OCaml --custard_main $*.main $*.fst -o $@

$(OUTPUT_DIR)/ocaml/%.exe: $(OUTPUT_DIR)/ocaml/%.ml
	$(call msg, "OCAMLOPT", $*)
	$(Q)$(FSTAR_EXE) --ocamlopt $(OCAMLOPT_FLAGS) $< -o $@ 2>&1 | grep -v "options -O3 .* ignored" || true
	$(Q)test -x $@

# Compiled in the output directory, where ocamlopt leaves its object files.
$(OUTPUT_DIR)/ocaml-hand/%.exe: ocaml/%.ml
	$(call msg, "OCAMLOPT", $*.hand)
	@mkdir -p $(dir $@)
	$(Q)cp $< $(OUTPUT_DIR)/ocaml-hand/$*.ml
	$(Q)$(OCAMLOPT) $(OCAMLOPT_FLAGS) $(OUTPUT_DIR)/ocaml-hand/$*.ml -o $@ 2>&1 \
	  | grep -v "options -O3 .* ignored" || true
	$(Q)test -x $@

$(OUTPUT_DIR)/fs/%.built: $(CACHE_DIR)/%.fst.checked $(FSTAR_EXE)
	$(call msg, "CUSTARD-FS", $*)
	@mkdir -p $(OUTPUT_DIR)/fs/$*
	$(FSTAR) --codegen FSharp \
	  --custard_main $*.main $*.fst -o $(OUTPUT_DIR)/fs/$*/$*.fs
	$(call msg, "DOTNET", $*)
	$(Q)cd $(OUTPUT_DIR)/fs/$* && DOTNET_CLI_TELEMETRY_OPTOUT=1 DOTNET_NOLOGO=1 \
	  $(DOTNET) build -c Release -v quiet --nologo > build.log 2>&1 \
	  || { cat build.log; false; }
	$(Q)touch $@

$(OUTPUT_DIR)/lean/%.c: lean/%.lean
	$(call msg, "LEAN", $*)
	@mkdir -p $(dir $@)
	$(Q)$(LEAN) -c $@ $<

$(OUTPUT_DIR)/lean/%.exe: $(OUTPUT_DIR)/lean/%.c
	$(call msg, "LEANC", $*)
	$(Q)$(LEANC) $(LEANC_FLAGS) $< -o $@

# Koka module names are lower case, so koka/benchrbmap.kk is BenchRBMap.
lc = $(shell echo $(1) | tr A-Z a-z)
.SECONDEXPANSION:
$(OUTPUT_DIR)/koka/%.exe: koka/$$(call lc,$$*).kk
	$(call msg, "KOKA", $*)
	@mkdir -p $(OUTPUT_DIR)/koka/$*
	$(Q)$(KOKA) $(KOKA_FLAGS) --builddir=$(OUTPUT_DIR)/koka/$* -o $@ $< \
	  > $(OUTPUT_DIR)/koka/$*/build.log 2>&1 \
	  || { cat $(OUTPUT_DIR)/koka/$*/build.log; false; }

exe_cherry = $(OUTPUT_DIR)/cherry/$(1).exe $(OUTPUT_DIR)/cherry/$(1).system.exe
exe_ocaml  = $(OUTPUT_DIR)/ocaml/$(1).exe
exe_ocaml-hand = $(OUTPUT_DIR)/ocaml-hand/$(1).exe
exe_fsharp = $(OUTPUT_DIR)/fs/$(1).built
exe_lean   = $(OUTPUT_DIR)/lean/$(1).exe
exe_koka   = $(OUTPUT_DIR)/koka/$(1).exe

EXES = $(foreach b,$(BACKENDS),$(foreach m,$(filter-out $(SKIP_$(b)),$(BENCHES)),$(call exe_$(b),$(m))))

.PHONY: build bench
build: $(EXES)
all: build

bench: build
	$(Q)python3 bench.py --runs $(RUNS) --outdir $(OUTPUT_DIR) \
	  --backends $(subst $(space),$(comma),$(strip $(RUN_BACKENDS))) \
	  $(foreach p,$(PRELOADS),--preload $(p)) \
	  $(foreach b,$(BACKENDS),$(foreach m,$(SKIP_$(b)),--skip $(b):$(m))) $(BENCHES)

clean:
	rm -rf $(OUTPUT_DIR) $(CACHE_DIR) .depend

.SECONDARY:
