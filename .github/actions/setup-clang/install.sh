#!/usr/bin/env bash
# Installs clang $1 (from the distribution when it has that version, and
# from apt.llvm.org otherwise) and makes it Cherry's C compiler for the rest
# of the job (CHERRY_CC, CHERRY_CXX).  Used by the setup-clang and
# setup-fstar-deps actions.
set -eu
V=$1
if ! command -v clang-$V >/dev/null || ! command -v clang++-$V >/dev/null; then
  sudo apt-get update -qq
  if ! sudo apt-get install -y -qq --no-install-recommends clang-$V; then
    wget -qO /tmp/llvm.sh https://apt.llvm.org/llvm.sh
    sudo bash /tmp/llvm.sh $V
  fi
fi
clang-$V --version | head -1
{
  echo "CHERRY_CC=clang-$V"
  echo "CHERRY_CXX=clang++-$V"
} >> "$GITHUB_ENV"
