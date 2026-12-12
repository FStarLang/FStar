/* Section 139.  The initializer exists and links even though it has
   nothing to do. */
#include "InitGlobalsAlways.h"

int main(void) {
  InitGlobalsAlways_init_globals();
  return InitGlobalsAlways_add(1) == 8 ? 0 : 1;
}
