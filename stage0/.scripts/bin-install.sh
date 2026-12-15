#!/bin/bash

# This is called by the Makefile *after* an installation into the
# prefix, so we add the rest of the files that go into a binary package.

set -eu

windows () {
  # This seems portable enough and does not trigger an
  # undefined variable error (see set -u above) if $OS
  # is unset (like in linux/mac). Note: OSX's bash is usually
  # old and does not support '[ -v OS ]'.
  [[ "${OS:-}" = "Windows_NT" ]]
}

if [ $# -ne 1 ]; then
  echo "Usage: $0 <prefix>" >&2
  exit 1
fi

PREFIX="$1"
mkdir -p "$PREFIX"
PREFIX="$(realpath "$PREFIX")"

if ! [ -v FSTAR_PACKAGE_Z3 ] || ! [ "$FSTAR_PACKAGE_Z3" = false ]; then
  .scripts/package_z3.sh "$PREFIX"
fi

if windows; then
    # Ship the DLLs that the binaries load and Windows does not provide:
    # krml, an OCaml program, needs libgmp (and libzstd, with MSYS2's
    # OCaml); a Cherry fstar.exe is linked statically and needs none.
    # LIBGMP can name one more to ship.
    for f in "$PREFIX"/bin/*; do
      ldd "$f" 2>/dev/null || true
    done | awk '$2 == "=>" && $3 ~ /^\// && tolower($3) !~ /^\/c\/windows\// { print $3 }' \
         | sort -u | while read -r dll; do
      cp "$dll" "$PREFIX/bin"
    done
    if [ -n "${LIBGMP:-}" ]; then
      cp "$LIBGMP" "$PREFIX/bin"
    fi
fi

# License and extra files. Not there on normal installs, but present in
# package.
cp LICENSE* "$PREFIX"
cp README.md "$PREFIX"
cp INSTALL.md "$PREFIX"
cp version.txt "$PREFIX"

# Save the megabytes! Strip binaries
STRIP=strip

if windows; then
  strip_prefix="$(cygpath -m "$PREFIX")"
else
  strip_prefix="$PREFIX"
fi

$STRIP "$strip_prefix"/bin/* || true
$STRIP "$strip_prefix"/lib/fstar/z3-*/bin/* || true
