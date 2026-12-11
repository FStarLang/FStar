# Whether to build the Cherry compiler (CHERRY), and with which C compiler
# (CHERRY_CC, CHERRY_CXX).  Included by the top-level Makefile and by the
# source package's (mk/src_package_mk.mk); run from the directory with ulib/.
#
# Cherry needs GCC 15 or later, or clang (cherry.h checks).  Clang (with
# ThinLTO, mk/cherry-exe.mk) gives the fastest compiler, so unless CHERRY_CC
# is set, the first that compiles cherry.h of $(CC) if it is set, clang,
# clang-22 down to clang-18, gcc-16, gcc-15 and cc is used.  Without one, the
# default is CHERRY=0.  On Windows, Cherry needs MinGW-w64 and clang
# (doc/ref/cherry.md, Windows).
ifneq ($(CHERRY),0)
ifeq ($(CHERRY_CC),)
CHERRY_CC := $(shell for c in $(if $(filter-out default,$(origin CC)),$(CC)) \
  clang clang-22 clang-21 clang-20 clang-19 clang-18 gcc-16 gcc-15 $(CC); do \
  $$c -std=c11 -fsyntax-only -Iulib/c -include cherry.h -x c /dev/null \
    >/dev/null 2>&1 && { echo $$c; break; }; done)
ifneq ($(CHERRY_CC),)
CHERRY_CXX ?= $(if $(filter $(CC),$(CHERRY_CC)),$(CXX),\
  $(patsubst gcc%,g++%,$(patsubst clang%,clang++%,$(CHERRY_CC))))
endif
endif
ifeq ($(CHERRY_CC),)
ifeq ($(CHERRY),1)
$(error CHERRY=1 needs a C compiler that Cherry supports (GCC 15 or later, or clang); set CHERRY_CC)
endif
$(warning No C compiler that Cherry supports (GCC 15 or later, or clang) was found: building the OCaml compiler only.  Set CHERRY_CC, or CHERRY=0 to silence this.)
CHERRY := 0
endif
endif
CHERRY ?= 1
export CHERRY
ifneq ($(CHERRY_CC),)
export CHERRY_CC
endif
ifneq ($(CHERRY_CXX),)
export CHERRY_CXX
endif
