.DEFAULT_GOAL := verify

deps.mk: Probe.fst
	$(FSTAR_EXE) --no_prelude $(if $(SEARCH),--include "$(SEARCH)" --warn_error -274) --dep full --cache_dir cache Probe.fst -o $@
include deps.mk

verify: $(ALL_CHECKED_FILES)

# Record the prerequisites that Make actually used for the last build.
%.checked:
	@printf '%s\n' $(filter %.checked,$^) > $@

.PHONY: verify
