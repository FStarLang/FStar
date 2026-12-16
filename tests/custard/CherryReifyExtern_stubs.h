#ifndef __CHERRYREIFYEXTERN_STUBS_H
#define __CHERRYREIFYEXTERN_STUBS_H
#include "cherry.h"
static inline uint32_t ext_tick(uint32_t n, cherry_ref s) {
  (void)s;
  return n + 1;
}
#endif
