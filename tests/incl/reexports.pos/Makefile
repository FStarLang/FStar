include ../Makefile.sub

# Checking Test must succeed without checked files for Library.Api and Extra.
COLD_FSTAR = $(FSTAR) --cache_dir $(OUTPUT_DIR)/cold --already_cached Prims,FStar,Library.Api,Extra

check-pos: check-deps check-scope check-incremental check-search check-shared
check-deps: $(wildcard *.fst *.fsti)
	mkdir -p $(OUTPUT_DIR)/cold $(CACHE_DIR)
	$(FSTAR) --dep full --ext dep_extract Test.fst Shadow.fst Client.fst -o $(OUTPUT_DIR)/deps.mk
	sed -e ':a' -e '/\\$$/N; s/\\\n//; ta' $(OUTPUT_DIR)/deps.mk > $(OUTPUT_DIR)/rules
	grep -q 'Test\.fst\.checked:.*FStar\.List\.Tot\.Base\.fst\.checked' $(OUTPUT_DIR)/rules
	grep -q 'Test\.fst\.checked:.*Provider\.fst\.checked' $(OUTPUT_DIR)/rules
	grep -q 'Test\.fst\.checked:.*Other\.Api\.fst\.checked' $(OUTPUT_DIR)/rules
	grep -Eq 'Test\.fst\.checked:.*Library\.Api\.fst([[:space:]]|$$)' $(OUTPUT_DIR)/rules
	grep -Eq 'Test\.fst\.checked:.*Extra\.fsti([[:space:]]|$$)' $(OUTPUT_DIR)/rules
	grep -Eq 'Test\.fst\.checked:.*FStar\.List\.Tot\.Properties\.fsti([[:space:]]|$$)' $(OUTPUT_DIR)/rules
	! grep -Eq 'Test\.fst\.checked:.*(Library\.Api|Extra|FStar\.List(\.Tot(\.Properties)?)?)\.fsti?\.checked' $(OUTPUT_DIR)/rules
	grep -q 'Shadow\.fst\.checked:.*Library\.Api\.fst\.checked' $(OUTPUT_DIR)/rules
	grep -q '^EXTRACT_INPUTS_Test=.*Library\.Api\.fst\.checked' $(OUTPUT_DIR)/rules
	! grep -Eq '^EXTRACT_INPUTS_Test=.*(Shadow|Client)\.fst\.checked' $(OUTPUT_DIR)/rules
	set -e; for fly in false true; do $(COLD_FSTAR) --ext fly_deps=$$fly Test.fst; done
	$(FSTAR) --ext fly_deps=false Through.fst
	$(FSTAR) --ext fly_deps=false Client.fst
	$(FSTAR) --ext fly_deps=false --cache_checked_modules Provider.fst Extra.fsti Library.Api.fst Other.Api.fst
	set -e; for fly in false true; do \
	  $(FSTAR) --already_cached Prims,FStar,Provider,Extra,Library.Api --ext fly_deps=$$fly Shadow.fst; \
	done
	$(FSTAR) Client.fst
	$(FSTAR) --cache_checked_modules --ext fly_deps=false Test.fst
	$(FSTAR) --already_cached Prims,FStar,Test --ext fly_deps=false Client.fst Through.fst

SCOPE_DIR := $(OUTPUT_DIR)/scope
SCOPE_FSTAR = $(FSTAR_EXE) --warn_error -274-321

check-scope:
	mkdir -p $(SCOPE_DIR)
	cd $(SCOPE_DIR) && \
	  printf '%s\n' 'module Lib' 'let n = 0' > Lib.fst && \
	  printf '%s\n' 'module LIB.Api' 'let n = 1' > LIB.Api.fst && \
	  printf '%s\n' 'module Api' 'let n = false' 'let m = false' > Api.fst && \
	  printf '%s\n' 'module FStar' 'let n = 2' > FStar.fst && \
	  printf '%s\n' 'module Probe' 'open LIB' 'let n : int = Api.n' 'let len = List.length' > Probe.fst
	cd $(SCOPE_DIR) && $(SCOPE_FSTAR) --dep full Probe.fst -o deps.mk
	grep -q 'LIB\.Api\.fst\.checked' $(SCOPE_DIR)/deps.mk
	grep -q 'FStar\.List\.Tot\.Base\.fst\.checked' $(SCOPE_DIR)/deps.mk
	cd $(SCOPE_DIR) && \
	  printf '%s\n' 'module Zoo.Api' 'let n = 1' 'let self : int = Api.n' 'type t = int' > zoo.api.fst && \
	  printf '%s\n' 'module Mixed' 'let x : int = let open Zoo in Api.n' \
	    'let y = Zoo.Api.n' 'let z = let open Zoo.Api in n' > Mixed.fst && \
	  printf '%s\n' 'module Other' 'type t = | T' > Other.fst && \
	  printf '%s\n' 'module Foo' 'type t = | T' > Foo.fst && \
	  printf '%s\n' 'module Provider' 'type t = int' 'let n = 1' > Provider.fst && \
	  printf '%s\n' 'module N.Api' 'include Provider' 'let m = 2' > N.Api.fst && \
	  printf '%s\n' 'module Broken.Api' 'let m = true' > Broken.Api.fst && \
	  printf '%s\n' 'module Restricted' 'open Other' 'module Api = Foo' 'open N' \
	    'let x = Api.n' 'open Api {t}' 'let y : Foo.t = T' 'let z = N.Api.m' > Restricted.fst && \
	  printf '%s\n' 'module Rollback' 'open Api' 'open N' \
	    '[@@expect_failure]' 'open Broken {missing}' 'let y : int = Api.m' > Rollback.fst && \
	  printf '%s\n' 'module Alias' '[@@expect_failure]' 'module N = FOO' \
	    'let x : int = let open N in Api.n' > Alias.fst && \
	  printf '%s\n' 'module Wrapper' 'let n = false' 'let m = false' 'include Provider {n as m}' > Wrapper.fst && \
	  printf '%s\n' 'module Bridge' 'let m = false' 'include Wrapper' > Bridge.fst && \
	  printf '%s\n' 'module Renamed' 'let x : int = Wrapper.m' 'let y : int = Bridge.m' 'let z : bool = Wrapper.n' > Renamed.fst && \
	  printf '%s\n' 'module Upper.Api' 'let n = false' > Upper.Api-s2.fst && \
	  printf '%s\n' 'module Tagged' 'module Api = Provider' 'open Upper' 'let x : int = Api.(n)' > Tagged-s2.qemu.fst
	cd $(SCOPE_DIR) && \
	  printf '%s\n' 'module Extra' 'include Provider {n}' 'type box_ty' 'val x : int' > Extra.fsti && \
	  printf '%s\n' 'module Extra' 'type box_ty = { hidden : int }' 'let x = 1' 'type t = bool' 'let n = true' > Extra.fst && \
	  printf '%s\n' 'module UsesFriend' 'val x : int' > UsesFriend.fsti && \
	  printf '%s\n' 'module UsesFriend' 'friend Extra' 'include Extra {n as flag}' \
	    'let b : Via.t = true' 'let a : bool = Extra.n' 'let x = 1' > UsesFriend.fst && \
	  printf '%s\n' 'module Relay' 'val flag : bool' > Relay.fsti && \
	  printf '%s\n' 'module Relay' 'friend UsesFriend' 'let flag : bool = UsesFriend.flag' > Relay.fst && \
	  printf '%s\n' 'module Via' 'include Provider' 'include Extra' 'type own = int' > Via.fst && \
	  printf '%s\n' 'module Separate' 'module Short = Via' 'type through = Via.t' \
	    'let x : through = 1' 'let y : Via.own = 1' 'let z : Short.t = 1' \
	    'open Via {t}' 'let w : t = 1' 'module Alias = Extra' 'let a : int = Alias.n' \
	    'open Extra {n}' 'let b : int = n' '[@@expect_failure [346]]' \
	    'let read z = let open Alias in let open z <: box_ty in hidden' > Separate.fst && \
	  $(SCOPE_FSTAR) --already_cached Prims,FStar --ext fly_deps=false UsesFriend.fst Separate.fst
	set -e; cd $(SCOPE_DIR); for src in Probe Mixed Relay Restricted Rollback Alias Renamed Tagged-s2.qemu; do \
	  for fly in false true; do \
	    $(SCOPE_FSTAR) --already_cached Prims,FStar --ext fly_deps=$$fly $$src.fst; \
	  done; \
	done
	cd $(SCOPE_DIR) && \
	  printf '%s\n' 'module Ordered' 'val x : Zoo.Api.t' > Ordered.fsti && \
	  printf '%s\n' 'module Ordered' 'open Zoo' 'let x = 1' > Ordered.fst && \
	  $(SCOPE_FSTAR) --dep full Ordered.fsti Ordered.fst -o a.mk && \
	  $(SCOPE_FSTAR) --dep full Ordered.fst Ordered.fsti -o b.mk && \
	  sed -n '/^Ordered\.fst\.checked:/,/^$$/p' a.mk > a.rule && \
	  sed -n '/^Ordered\.fst\.checked:/,/^$$/p' b.mk > b.rule && \
	  test -s a.rule && test "$$(cat a.rule)" = "$$(cat b.rule)"

INCREMENTAL = $(MAKE) -f "$(CURDIR)/incremental.mk"
WATCH = $(INCREMENTAL) -C $(OUTPUT_DIR)/watch 'ROOTS=Probe.fst Stable.fst'

check-incremental:
	mkdir -p $(OUTPUT_DIR)/watch/cache
	cp Library.Api.fst Provider.fst Extra.fst Extra.fsti $(OUTPUT_DIR)/watch
	printf '%s\n' 'module Probe' 'let n = Library.Api.n' > $(OUTPUT_DIR)/watch/Probe.fst
	printf '%s\n' 'module Stable' 'let n = 1' > $(OUTPUT_DIR)/watch/Stable.fst
	+$(WATCH) EXPECT=cache/Provider.fst
	printf '%s\n' untouched > $(OUTPUT_DIR)/watch/cache/Stable.fst.checked
	cd $(OUTPUT_DIR)/watch && touch -t 200001010000 *.fst *.fsti deps.mk* && \
	  touch -t 200001010001 deps.mk && touch -t 200001010002 cache/*.checked
	mv $(OUTPUT_DIR)/watch/Extra.fsti $(OUTPUT_DIR)/watch/Extra.fsti.saved
	+$(WATCH) EXPECT=cache/Extra.fst
	mv $(OUTPUT_DIR)/watch/Extra.fsti.saved $(OUTPUT_DIR)/watch/Extra.fsti
	+$(WATCH) EXPECT=cache/Provider.fst
	grep -qx untouched $(OUTPUT_DIR)/watch/cache/Stable.fst.checked
	+$(WATCH) EXPECT=cache/Provider.fst NO_REBUILD=1

SEARCH_DIR := $(OUTPUT_DIR)/search
CHECK_SEARCH = $(INCREMENTAL) -C $(SEARCH_DIR) "SEARCH=lib[1]%" "DEPS=out[1]/deps.mk" \
  EXPECT='cache/Xé.fst cache/N.Other.fst cache/$(1) cache/$(2).fst'

check-search:
	mkdir -p $(SEARCH_DIR)/cache '$(SEARCH_DIR)/out[1]' '$(SEARCH_DIR)/lib[1]%/old lib' \
	  '$(SEARCH_DIR)/lib[1]%/new/old N' '$(SEARCH_DIR)/lib[1]%/new/old,prev'
	cd '$(SEARCH_DIR)/lib[1]%/new' && rm -f api.fsti N/Sub/A.fst
	cd $(SEARCH_DIR) && printf '%s\n' 'module Probe' 'open N' 'let a = Api.n' 'let b = Other.n' 'let c = Sub.A.n' 'let d = Xé.n' > Probe.fst
	cd '$(SEARCH_DIR)/lib[1]%' && \
	  printf '%s\n' 'module N.Other' 'let n = 0' > N.Other.fst && \
	  printf '%s\n' 'module Sub.A' 'let n = 1' > Sub.A.fst && \
	  printf '%s\n' 'module Api' 'include Provider' > 'old lib/Api.fst' && \
	  printf '%s\n' 'module Api' 'include Replacement' > new/Api.fst && \
	  printf '%s\n' 'module Xé' 'let n = 1' > Xé.fst && \
	  printf '%s\n' 'module Provider' 'let n = 2' > Provider.fst && \
	  printf '%s\n' 'module Replacement' 'let n = 3' > Replacement.fst && \
	  printf '%s\r\n%s\r' '# installed library' '# $$ |' > 'old lib/fstar.include' && \
	  printf '%s\n' 'old lib' > fstar.include
	+$(call CHECK_SEARCH,Provider.fst,Sub.A)
	cd '$(SEARCH_DIR)/lib[1]%' && printf '%s\n' 'old lib' > fstar.include && \
	  printf '%s\r\n%s\r' '# installed library' '# $$ |' > 'old lib/fstar.include'
	+$(call CHECK_SEARCH,Provider.fst,Sub.A) NO_REBUILD=1
	cd '$(SEARCH_DIR)/lib[1]%' && printf '%s\n' new > fstar.include && \
	  touch -t 200001010000 fstar.include
	+$(call CHECK_SEARCH,Replacement.fst,Sub.A)
	cd '$(SEARCH_DIR)/lib[1]%/new' && mkdir -p N/Sub && \
	  printf '%s\n' 'module N.Sub.A' 'let n = 4' > N/Sub/A.fst && \
	  touch -t 200001010000 N/Sub/A.fst
	+$(call CHECK_SEARCH,Replacement.fst,N.Sub.A)
	+$(call CHECK_SEARCH,Replacement.fst,N.Sub.A) NO_REBUILD=1
	cd '$(SEARCH_DIR)/lib[1]%/new' && printf '%s\n' 'module Api' 'val n : int' > api.fsti && \
	  touch -t 200001010000 api.fsti
	+$(call CHECK_SEARCH,api.fsti,N.Sub.A)

SHARED_DIR := $(OUTPUT_DIR)/shared
CHECK_SHARED = $(INCREMENTAL) -C $(SHARED_DIR) SEARCH=lib 'DEPS=build\ dir/deps.mk' \
  EXPECT='cache/Shared.fst cache/Shadowed.fst lib/Provider.fst' \
  INSTALLED='Provider.fst Shared.fst Shadowed.fst'

check-shared:
	mkdir -p $(SHARED_DIR)/cache $(SHARED_DIR)/lib '$(SHARED_DIR)/build dir' $(SHARED_DIR)/dir
	cd $(SHARED_DIR) && \
	  printf '%s\n' untouched > build && \
	  printf '%s\n' untouched > dir/deps.mk && \
	  printf '%s\n' untouched > dir/deps.mk.inputs && \
	  rm -f cache/Shadowed.fst.checked && \
	  printf '%s\n' 'module Probe' 'let n = Api.n' 'let x = Shared.x' 'let y = Shadowed.n' > Probe.fst && \
	  printf '%s\n' 'module Shadowed' 'let n = 1' > lib/Shadowed.fst && \
	  printf '%s\n' 'module Shadowed' 'let n = 2' > Shadowed.fst && \
	  printf '%s\n' installed > lib/Shadowed.fst.checked && \
	  printf '%s\n' 'module Api' 'include Provider' > lib/Api.fst && \
	  printf '%s\n' 'module Provider' 'let n = 1' > lib/Provider.fst && \
	  printf '%s\n' 'module Shared' 'let x = Local.x' > lib/Shared.fst && \
	  printf '%s\n' 'module Local' 'let x = 2' > Local.fst && \
	  printf '%s\n' installed > lib/Shared.fst.checked && \
	  printf '%s\n' installed > lib/Provider.fst.checked && \
	  printf '%s\n' stale > cache/Probe.fst.checked && \
	  touch -t 200001010000 *.fst lib/*.fst && \
	  touch -t 200001010001 lib/*.checked && \
	  touch -t 200001010002 cache/Probe.fst.checked && \
	  printf '%s\n' '# installed' > lib/fstar.include && \
	  touch -t 200001010003 lib/fstar.include
	+$(CHECK_SHARED)
	grep -Fxq 'cache/Local.fst.checked' $(SHARED_DIR)/cache/Shared.fst.checked
	+$(CHECK_SHARED) NO_REBUILD=1
	cd $(SHARED_DIR) && printf '%s\n' stale > cache/Probe.fst.checked && \
	  touch -t 200001010002 'build dir'/deps.mk* && touch -t 200001010003 cache/*.checked && \
	  printf '%s\n' 'module Shadowed' 'let n = 4' > Shadowed.fst
	+$(CHECK_SHARED)
	+$(CHECK_SHARED) NO_REBUILD=1
	cd $(SHARED_DIR) && printf '%s\n' '# changed' > lib/fstar.include && \
	  touch -t 200001010000 lib/fstar.include && \
	  printf '%s\n' stale > cache/Probe.fst.checked
	+$(CHECK_SHARED)
	grep -qx untouched $(SHARED_DIR)/build
	grep -qx untouched $(SHARED_DIR)/dir/deps.mk.inputs
	test -s '$(SHARED_DIR)/build dir/deps.mk.inputs'
	cd $(SHARED_DIR) && touch -t 200001010000 lib/fstar.include && \
	  printf '%s\n' stale > cache/Probe.fst.checked && \
	  touch -t 200001010002 cache/Probe.fst.checked && \
	  touch -t 200001010003 'build dir/deps.mk.inputs'
	+$(CHECK_SHARED)
	cd $(SHARED_DIR) && \
	  printf '%s\n' 'include dir/copy.mk' 'check: $$(ALL_CHECKED_FILES)' '%.checked: ; @touch "$$@"' > build && \
	  $(FSTAR_EXE) --no_prelude --dep full --cache_dir cache Local.fst > dir/copy.mk && \
	  cp dir/copy.mk 'build dir/copy.mk' && \
	  printf '%s\n' untouched > 'build dir/copy.mk.inputs' && \
	  : > dir/copy.mk.inputs
	+$(MAKE) -C $(SHARED_DIR) -f build check
	grep -qx untouched '$(SHARED_DIR)/build dir/copy.mk.inputs'
	test ! -s $(SHARED_DIR)/dir/copy.mk.inputs
	test -s $(SHARED_DIR)/cache/Local.fst.checked.inputs

.PHONY: check-deps check-scope check-incremental check-search check-shared
