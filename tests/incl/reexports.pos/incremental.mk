.DEFAULT_GOAL := verify
DEPS ?= deps.mk

$(DEPS): Probe.fst
	$(if $(NO_REBUILD),$(error Unexpected regeneration of $@))
	$(FSTAR_EXE) --no_prelude $(if $(SEARCH),--include "$(SEARCH)" --warn_error -274) --dep full --cache_dir cache Probe.fst -o "$@"
include $(DEPS)

verify: $(ALL_CHECKED_FILES)

# Record the prerequisites that Make actually used for the last build.
%.checked:
	$(if $(NO_REBUILD),$(error Unexpected rebuild of $@))
	@printf '%s\n' $(filter %.checked,$^) > $@

.PHONY: verify
