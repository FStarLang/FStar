FSTAR_ROOT ?= ../../..
NODEPEND := 1
include $(FSTAR_ROOT)/mk/test.mk

.PHONY: check-neg
check-neg:
	@mkdir -p $(OUTPUT_DIR) $(CACHE_DIR)
	@set -e; for fly in false true; do \
	  log=$(OUTPUT_DIR)/error-$$fly.log; \
	  if $(FSTAR) --warn_error -241 --ext fly_deps=$$fly Test.fst > "$$log" 2>&1; then \
	    echo "Expected include Name to fail in Mid.fst"; exit 1; \
	  fi; \
	  grep -Eq 'Error 128 at (.*[/\\])?Mid\.fst\(' "$$log" && \
	    grep -Fq 'include: Module Name cannot be found' "$$log" || { cat "$$log"; exit 1; }; \
	done
