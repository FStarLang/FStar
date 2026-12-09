/* The target side of CBoolType.fst: the spellings that
   --custard_c_bool_type, --custard_c_true and --custard_c_false name, as
   <windows.h> defines them, and nothing from <stdbool.h>. */

#ifndef __CBOOLTYPE_STUBS_H
#define __CBOOLTYPE_STUBS_H

#include <stdint.h>

typedef uint8_t BOOLEAN;
#define TRUE 1
#define FALSE 0

static inline BOOLEAN cbool_is_even(uint32_t x) { return (x % 2U) == 0U; }

/* From here on, any use of the standard spellings is an error. */
#pragma GCC poison bool true false

#endif
