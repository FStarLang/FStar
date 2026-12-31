include ../Makefile.sub

# Checking Test must succeed without checked files for Library.Api and Extra.
COLD_FSTAR = $(FSTAR) --cache_dir $(OUTPUT_DIR)/cold --already_cached Prims,FStar,Library.Api,Extra

check-pos: check-deps check-incremental check-search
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
	$(FSTAR) --dep dune Test.fst -o $(OUTPUT_DIR)/deps.dune
	grep -q '(deps Test.fst .*Library\.Api\.fst .*Provider\.fst .*Provider\.fst\.checked' $(OUTPUT_DIR)/deps.dune
	! grep -q '(deps Test.fst .*Library\.Api\.fst\.checked' $(OUTPUT_DIR)/deps.dune
	! grep -q '(action .*deps\.dune' $(OUTPUT_DIR)/deps.dune
	$(COLD_FSTAR) --ext fly_deps=false Test.fst
	$(COLD_FSTAR) --ext fly_deps=true Test.fst
	$(FSTAR) --ext fly_deps=false Through.fst
	$(FSTAR) --ext fly_deps=false Client.fst
	$(FSTAR) --ext fly_deps=false --cache_checked_modules Provider.fst Extra.fsti Library.Api.fst
	$(FSTAR) --already_cached Prims,FStar,Provider,Extra,Library.Api --ext fly_deps=false Shadow.fst
	$(FSTAR) --already_cached Prims,FStar,Provider,Extra,Library.Api --ext fly_deps=true Shadow.fst
	$(FSTAR) Client.fst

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
	mkdir -p $(SEARCH_DIR)/cache '$(SEARCH_DIR)/lib[1]/old' '$(SEARCH_DIR)/lib[1]/new'
	cd $(SEARCH_DIR) && printf '%s\n' 'module Probe' 'open N' 'let a = Api.n' 'let b = Other.n' 'let c = Sub.A.n' > Probe.fst
	cd '$(SEARCH_DIR)/lib[1]' && \
	  printf '%s\n' 'module N.Other' 'let n = 0' > N.Other.fst && \
	  printf '%s\n' 'module Sub.A' 'let n = 1' > Sub.A.fst && \
	  printf '%s\n' 'module Api' 'include Provider' > old/Api.fst && \
	  printf '%s\n' 'module Api' 'include Replacement' > new/Api.fst && \
	  printf '%s\n' 'module Provider' 'let n = 2' > Provider.fst && \
	  printf '%s\n' 'module Replacement' 'let n = 3' > Replacement.fst && \
	  printf '%s\n' old > fstar.include
	+$(CHECK_SEARCH)
	grep -q 'Provider.fst.checked' $(SEARCH_DIR)/cache/Probe.fst.checked
	printf '%s\n' new > '$(SEARCH_DIR)/lib[1]/fstar.include'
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

.PHONY: check-deps check-incremental check-search
