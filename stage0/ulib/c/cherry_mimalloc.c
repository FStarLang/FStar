/* mimalloc, linked statically: compiling this file into a Cherry program
   replaces malloc, free and realloc everywhere in the process (the runtime,
   the generated code and libc alike) with mimalloc's (cherry.md, Allocation).
   It needs -I$(CHERRY_INC)/mimalloc/include; leaving it out of the link keeps
   the system allocator.

   mimalloc is release-built, whether or not NDEBUG is set, unless the build
   defines MI_DEBUG.  Under AddressSanitizer, which brings its own allocator,
   this file is empty.  So it is on Windows: the C runtime is a DLL there,
   whose own allocations (strdup, stdio's buffers, ...) a statically
   overridden free would get, so the system allocator stays. */

#if defined(__has_feature)
#if __has_feature(address_sanitizer)
#define CHERRY_MIMALLOC_OFF
#endif
#endif
#if defined(__SANITIZE_ADDRESS__) || defined(_WIN32)
#define CHERRY_MIMALLOC_OFF
#endif

#ifndef CHERRY_MIMALLOC_OFF
#if !defined(MI_DEBUG) && !defined(MI_BUILD_RELEASE)
#define MI_BUILD_RELEASE
#endif
#ifndef MI_MALLOC_OVERRIDE
#define MI_MALLOC_OVERRIDE 1
#endif
/* On macOS, defining malloc and free here replaces them only in this
   executable: libSystem keeps allocating from its own zone, and a pointer it
   returns (realpath's, say) would reach mimalloc's free.  Making mimalloc the
   default malloc zone, as mimalloc's own macOS build does, sends libSystem's
   allocations to mimalloc too. */
#if defined(__APPLE__) && !defined(MI_OSX_ZONE)
#define MI_OSX_ZONE 1
#endif
#include "mimalloc/src/static.c"
#else
typedef int cherry_mimalloc_unused; /* ISO C forbids an empty unit */
#endif
