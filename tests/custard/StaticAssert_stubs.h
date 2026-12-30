/* Section 140: the C build's values that StaticAssert.fst's lemmas are
   about.  Each is a macro, so each is a constant expression, and each can
   be overridden from the command line -- which is how the failing build
   (StaticAssert.cfail in the Makefile) gets a value that falsifies one. */
#ifndef STATICASSERT_STUBS_H
#define STATICASSERT_STUBS_H
#include <stdint.h>
#include <stdbool.h>
#ifndef SA_SEG_BYTES
#define SA_SEG_BYTES ((uint64_t)16384)
#endif
#ifndef SA_HEADER_WORDS
#define SA_HEADER_WORDS ((uint32_t)6)
#endif
#ifndef SA_HAS_THREADS
#define SA_HAS_THREADS true
#endif
#endif
