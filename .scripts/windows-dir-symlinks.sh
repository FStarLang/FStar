#!/usr/bin/env bash
# On Windows, Git (with core.symlinks) creates a symbolic link to a
# directory as a directory link only if the directory exists when it checks
# the link out.  These link to directories that the build creates, or that
# Git checks out after the link (dune-lib/ sorts before dune/), so they
# start out as file links, which native programs (dune, OCaml) cannot open
# as directories.  This recreates any of them that is a file link as a
# directory link.  The top-level Makefile runs it on Windows (MSYS2).
set -euo pipefail

cd "$(dirname "$0")/.."

links=(
  stage1/dune/fstar-guts/fstarc.ml
  stage1/dune/tests/tests.ml
  stage1/dune-lib/libapp
  stage2/dune/fstar-guts/fstarc.ml
  stage2/dune/tests/tests.ml
  stage2/dune-lib/libapp
  stage3/dune/fstar-guts/fstarc.ml
  stage3/dune/tests/tests.ml
  stage3/dune/pulse-plugin/plugin.ml
  stage3/dune-lib/libapp
  stage3/fstarc.ml
  stage3/fstarc.checked
  stage3/ulib.checked
  stage3/plugin.ml
  pulse/build/ocaml/plugin/ml
)

# One `dir /AL` lists the links in all their directories, each under a
# " Directory of D" line, as "<SYMLINK> name [target]" for a file link and
# "<SYMLINKD> ..." for a directory link.  (Forks are slow here: no cygpath.)
dirs=" "
for l in "${links[@]}"; do
  if [ -L "$l" ]; then
    d=${l%/*}; d=${d//\//\\}
    case "$dirs" in *" $d "*) ;; *) dirs+="$d " ;; esac
  fi
done
[ "$dirs" != " " ] || exit 0
WIN_ROOT="${PWD#/?/}"; WIN_ROOT="${PWD:1:1}:\\${WIN_ROOT//\//\\}\\"; export WIN_ROOT
cmd //d //c "dir /AL $dirs" 2>/dev/null | tr -d '\r' |
  awk '
    /^ Directory of / { d = substr($0, 15); r = ENVIRON["WIN_ROOT"]
      if (tolower(substr(d, 1, length(r))) == tolower(r)) d = substr(d, length(r) + 1)
      next }
    /<SYMLINK> / { s = $0; sub(/^.*<SYMLINK> +/, "", s)
      i = index(s, " ["); print d "\\" substr(s, 1, i - 1) "\t" substr(s, i + 2, length(s) - i - 2) }' |
  while IFS=$'\t' read -r link target; do
    for l in "${links[@]}"; do
      if [ "${l//\//\\}" = "$link" ]; then
        rm -f "$l"
        # Not last on the command line, where MSYS2 would double a final "\".
        cmd //d //c "mklink /D $link $target >nul"
      fi
    done
  done