/* The Cherry build's counterpart of src/ml/FStarC_MemReport.ml, linked into
   fstar.exe by mk/cherry-exe.mk: if FSTAR_MEM_REPORT is set, write the peak
   heap size (in bytes) to the given file path at exit.  For the OCaml build
   that is the peak size of the OCaml heap; here it is the peak memory
   mimalloc had committed, which likewise excludes the executable, the stack
   and Z3 subprocesses.  .scripts/ramon-report.py reads it. */
#include <stdio.h>
#include <stdlib.h>
#ifdef _WIN32
/* No mimalloc on Windows (ulib/c/cherry_mimalloc.c): report the peak private
   commit, which also counts the committed part of the stack. */
#define PSAPI_VERSION 2
#include <windows.h>
#include <psapi.h>
#else
#include <mimalloc.h>
#endif

static const char *fstar_mem_report_fn;

static void fstar_mem_report(void) {
#ifdef _WIN32
  PROCESS_MEMORY_COUNTERS pmc;
  if (!GetProcessMemoryInfo(GetCurrentProcess(), &pmc, sizeof pmc)) return;
  size_t peak_commit = pmc.PeakPagefileUsage;
#else
  size_t elapsed, user, sys, rss, peak_rss, commit, peak_commit, faults;
  mi_process_info(&elapsed, &user, &sys, &rss, &peak_rss, &commit,
                  &peak_commit, &faults);
#endif
  FILE *f = fopen(fstar_mem_report_fn, "w");
  if (f == NULL) return;
  fprintf(f, "fstar.mempeak %zu\n", peak_commit);
  fclose(f);
}

__attribute__((constructor)) static void fstar_mem_report_setup(void) {
  fstar_mem_report_fn = getenv("FSTAR_MEM_REPORT");
  if (fstar_mem_report_fn != NULL) atexit(fstar_mem_report);
}
