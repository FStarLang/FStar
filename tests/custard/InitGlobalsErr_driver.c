/* Section 139.  What embedding a Custard unit looks like: call the unit's
   initializer before using it.  Twice, since it is guarded. */
#include "InitGlobalsErr.h"

int main(void) {
  InitGlobalsErr_init_globals();
  InitGlobalsErr_init_globals();
  return InitGlobalsErr_get(1) == 45 ? 0 : 1;
}
