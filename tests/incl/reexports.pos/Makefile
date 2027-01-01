include ../Makefile.sub

# Checking Test must succeed without checked files for Library.Api and Extra.
COLD_FSTAR = $(FSTAR) --cache_dir $(OUTPUT_DIR)/cold --already_cached Prims,FStar,Library.Api,Extra

check-pos: check-deps check-scope check-incremental check-search check-shared
check-deps: $(wildcard *.fst *.fsti)
	mkdir -p $(OUTPUT_DIR)/cold $(CACHE_DIR)
	$(FSTAR) --dep full Test.fst Shadow.fst -o $(OUTPUT_DIR)/deps.mk
	sed -e ':a' -e '/\\$$/N; s/\\\n//; ta' $(OUTPUT_DIR)/deps.mk > $(OUTPUT_DIR)/rules
	grep -q 'Test\.fst\.checked:.*FStar\.List\.Tot\.Base\.fst\.checked' $(OUTPUT_DIR)/rules
	grep -q 'Test\.fst\.checked:.*Provider\.fst\.checked' $(OUTPUT_DIR)/rules
	grep -q 'Test\.fst\.checked:.*Other\.Api\.fst\.checked' $(OUTPUT_DIR)/rules
	grep -Eq 'Test\.fst\.checked:.*Library\.Api\.fst([[:space:]]|$$)' $(OUTPUT_DIR)/rules
	grep -Eq 'Test\.fst\.checked:.*Extra\.fsti([[:space:]]|$$)' $(OUTPUT_DIR)/rules
	grep -Eq 'Test\.fst\.checked:.*FStar\.List\.Tot\.Properties\.fsti([[:space:]]|$$)' $(OUTPUT_DIR)/rules
	! grep -Eq 'Test\.fst\.checked:.*(Library\.Api|Extra|FStar\.List(\.Tot(\.Properties)?)?)\.fsti?\.checked' $(OUTPUT_DIR)/rules
	grep -q 'Shadow\.fst\.checked:.*Library\.Api\.fst\.checked' $(OUTPUT_DIR)/rules
	$(COLD_FSTAR) --ext fly_deps=false Test.fst
	$(COLD_FSTAR) --ext fly_deps=true Test.fst
	$(FSTAR) --ext fly_deps=false Through.fst
	$(FSTAR) --ext fly_deps=false Client.fst
	$(FSTAR) --ext fly_deps=false --cache_checked_modules Provider.fst Extra.fsti Library.Api.fst
	$(FSTAR) --already_cached Prims,FStar,Provider,Extra,Library.Api --ext fly_deps=false Shadow.fst
	$(FSTAR) --already_cached Prims,FStar,Provider,Extra,Library.Api --ext fly_deps=true Shadow.fst
	$(FSTAR) Client.fst

SCOPE_DIR := $(OUTPUT_DIR)/scope

check-scope:
	mkdir -p $(SCOPE_DIR)
	cd $(SCOPE_DIR) && \
	  printf '%s\n' 'module Lib' 'let n = 0' > Lib.fst && \
	  printf '%s\n' 'module LIB.Api' 'let n = 1' > LIB.Api.fst && \
	  printf '%s\n' 'module Api' 'let n = false' > Api.fst && \
	  printf '%s\n' 'module FStar' 'let n = 2' > FStar.fst && \
	  printf '%s\n' 'module Probe' 'open LIB' 'let n : int = Api.n' 'let len = List.length' > Probe.fst
	cd $(SCOPE_DIR) && $(FSTAR_EXE) --warn_error -274-321 --dep full Probe.fst -o deps.mk
	grep -q 'LIB\.Api\.fst\.checked' $(SCOPE_DIR)/deps.mk
	grep -q 'FStar\.List\.Tot\.Base\.fst\.checked' $(SCOPE_DIR)/deps.mk
	cd $(SCOPE_DIR) && $(FSTAR_EXE) --already_cached Prims,FStar --warn_error -274-321 --ext fly_deps=false Probe.fst
	cd $(SCOPE_DIR) && $(FSTAR_EXE) --already_cached Prims,FStar --warn_error -274-321 --ext fly_deps=true Probe.fst

check-incremental:
	mkdir -p $(OUTPUT_DIR)/watch/cache
	cp Library.Api.fst Provider.fst Extra.fst Extra.fsti $(OUTPUT_DIR)/watch
	printf '%s\n' 'module Probe' 'let n = Library.Api.n' > $(OUTPUT_DIR)/watch/Probe.fst
	$(MAKE) -C $(OUTPUT_DIR)/watch -f "$(CURDIR)/incremental.mk"
	grep -q 'Provider.fst.checked' $(OUTPUT_DIR)/watch/cache/Probe.fst.checked
	cd $(OUTPUT_DIR)/watch && touch -t 200001010000 *.fst *.fsti deps.mk* && \
	  touch -t 200001010001 deps.mk && touch -t 200001010002 cache/*.checked
	mv $(OUTPUT_DIR)/watch/Extra.fsti $(OUTPUT_DIR)/watch/Extra.fsti.saved
	$(MAKE) -C $(OUTPUT_DIR)/watch -f "$(CURDIR)/incremental.mk"
	grep -q 'Extra.fst.checked' $(OUTPUT_DIR)/watch/cache/Probe.fst.checked
	mv $(OUTPUT_DIR)/watch/Extra.fsti.saved $(OUTPUT_DIR)/watch/Extra.fsti
	$(MAKE) -C $(OUTPUT_DIR)/watch -f "$(CURDIR)/incremental.mk"
	grep -q 'Provider.fst.checked' $(OUTPUT_DIR)/watch/cache/Probe.fst.checked

SEARCH_DIR := $(OUTPUT_DIR)/search
CHECK_SEARCH = $(MAKE) -C $(SEARCH_DIR) -f "$(CURDIR)/incremental.mk" "SEARCH=lib[1]"

check-search:
	mkdir -p $(SEARCH_DIR)/cache '$(SEARCH_DIR)/lib[1]/old lib' '$(SEARCH_DIR)/lib[1]/new'
	cd $(SEARCH_DIR) && printf '%s\n' 'module Probe' 'open N' 'let a = Api.n' 'let b = Other.n' 'let c = Sub.A.n' > Probe.fst
	cd '$(SEARCH_DIR)/lib[1]' && \
	  printf '%s\n' 'module N.Other' 'let n = 0' > N.Other.fst && \
	  printf '%s\n' 'module Sub.A' 'let n = 1' > Sub.A.fst && \
	  printf '%s\n' 'module Api' 'include Provider' > 'old lib/Api.fst' && \
	  printf '%s\n' 'module Api' 'include Replacement' > new/Api.fst && \
	  printf '%s\n' 'module Provider' 'let n = 2' > Provider.fst && \
	  printf '%s\n' 'module Replacement' 'let n = 3' > Replacement.fst && \
	  printf '%s\r\n' '# installed library' '# $$ |' > 'old lib/fstar.include' && \
	  printf '%s\n' 'old lib' > fstar.include
	+$(CHECK_SEARCH)
	grep -q 'Provider.fst.checked' $(SEARCH_DIR)/cache/Probe.fst.checked
	cd '$(SEARCH_DIR)/lib[1]' && printf '%s\n' 'old lib' > fstar.include && \
	  printf '%s\r\n' '# installed library' '# $$ |' > 'old lib/fstar.include'
	+$(CHECK_SEARCH) NO_REBUILD=1
	cd '$(SEARCH_DIR)/lib[1]' && printf '%s\n' new > fstar.include && \
	  touch -t 200001010000 fstar.include
	+$(CHECK_SEARCH)
	grep -q 'Replacement.fst.checked' $(SEARCH_DIR)/cache/Probe.fst.checked
	cd '$(SEARCH_DIR)/lib[1]/new' && mkdir -p N/Sub && \
	  printf '%s\n' 'module N.Sub.A' 'let n = 4' > N/Sub/A.fst && \
	  printf '%s\n' 'module Api' 'val n : int' > api.fsti && \
	  touch -t 200001010000 N/Sub/A.fst api.fsti
	+$(CHECK_SEARCH)
	grep -q 'N.Sub.A.fst.checked' $(SEARCH_DIR)/cache/Probe.fst.checked
	grep -q 'api.fsti.checked' $(SEARCH_DIR)/cache/Probe.fst.checked
	cd '$(SEARCH_DIR)/lib[1]/new' && mv api.fsti api.saved && mv N/Sub/A.fst A.saved

SHARED_DIR := $(OUTPUT_DIR)/shared
CHECK_SHARED = $(MAKE) -C $(SHARED_DIR) -f "$(CURDIR)/incremental.mk" SEARCH=lib 'DEPS=build\ dir/deps.mk'

check-shared:
	mkdir -p $(SHARED_DIR)/cache $(SHARED_DIR)/lib '$(SHARED_DIR)/build dir'
	cd $(SHARED_DIR) && \
	  printf '%s\n' untouched > build && \
	  printf '%s\n' 'module Probe' 'let n = Api.n' > Probe.fst && \
	  printf '%s\n' 'module Api' 'include Provider' > lib/Api.fst && \
	  printf '%s\n' 'module Provider' 'let n = 1' > lib/Provider.fst && \
	  printf '%s\n' installed > lib/Provider.fst.checked && \
	  printf '%s\n' stale > cache/Probe.fst.checked && \
	  touch -t 200001010000 Probe.fst lib/*.fst && \
	  touch -t 200001010001 lib/Provider.fst.checked && \
	  touch -t 200001010002 cache/Probe.fst.checked && \
	  printf '%s\n' '# installed' > lib/fstar.include && \
	  touch -t 200001010003 lib/fstar.include
	+$(CHECK_SHARED)
	grep -qx installed $(SHARED_DIR)/lib/Provider.fst.checked
	grep -q 'Provider.fst.checked' $(SHARED_DIR)/cache/Probe.fst.checked
	+$(CHECK_SHARED) NO_REBUILD=1
	cd $(SHARED_DIR) && printf '%s\n' '# changed' > lib/fstar.include && \
	  touch -t 200001010000 lib/fstar.include && \
	  printf '%s\n' stale > cache/Probe.fst.checked
	+$(CHECK_SHARED)
	grep -qx untouched $(SHARED_DIR)/build
	test -f '$(SHARED_DIR)/build dir/deps.mk.inputs'
	grep -qx installed $(SHARED_DIR)/lib/Provider.fst.checked
	grep -q 'Provider.fst.checked' $(SHARED_DIR)/cache/Probe.fst.checked
	cd $(SHARED_DIR) && touch -t 200001010000 lib/fstar.include && \
	  printf '%s\n' stale > cache/Probe.fst.checked && \
	  touch -t 200001010002 cache/Probe.fst.checked && \
	  touch -t 200001010003 'build dir/deps.mk.inputs'
	+$(CHECK_SHARED)
	grep -qx installed $(SHARED_DIR)/lib/Provider.fst.checked
	grep -q 'Provider.fst.checked' $(SHARED_DIR)/cache/Probe.fst.checked

.PHONY: check-deps check-scope check-incremental check-search check-shared
