.DEFAULT_GOAL := verify
DEPS ?= deps.mk
ROOTS ?= Probe.fst

ifneq (,$(filter-out 1 2,$(MAKE_RESTARTS)))
$(error Dependency generation did not converge)
endif

$(DEPS): $(ROOTS)
	$(if $(NO_REBUILD),$(error Unexpected regeneration of $@))
	$(FSTAR_EXE) --no_prelude $(if $(SEARCH),--include "$(SEARCH)" --warn_error -274) --dep full --cache_dir cache $(ROOTS) -o "$@.tmp"
	mv "$@.tmp" "$@"
include $(DEPS)

verify: $(ALL_CHECKED_FILES)

# Record the prerequisites that Make actually used for the last build.
%.checked:
	$(if $(NO_REBUILD),$(error Unexpected rebuild of $@))
	@printf '%s\n' $(filter %.checked,$^) > $@

.PHONY: verify
