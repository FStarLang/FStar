#!/usr/bin/env bash
# Checks that the Mach-O files under a directory (an unpacked binary package)
# run on macOS $MACOSX_DEPLOYMENT_TARGET (default 13.0) and later: none
# requires a newer macOS, and none loads a library from outside the system
# (e.g. Homebrew's GMP).
#
# Usage: check_macos_package.sh <dir>

set -euo pipefail

dir=${1:?usage: check_macos_package.sh <dir>}
target=${MACOSX_DEPLOYMENT_TARGET:-13.0}

# Whether version $1 is newer than version $2.
newer() {
  [ "$1" != "$2" ] && [ "$(printf '%s\n%s\n' "$1" "$2" | sort -t. -k1,1n -k2,2n -k3,3n | tail -n 1)" = "$1" ]
}

fail=0
n=0
while IFS= read -r -d '' f; do
  file -b "$f" | grep -q '^Mach-O' || continue
  n=$((n + 1))
  # LC_BUILD_VERSION has "minos", the older LC_VERSION_MIN_MACOSX "version".
  minos=$(otool -l "$f" | awk '
    /cmd LC_BUILD_VERSION/ || /cmd LC_VERSION_MIN_MACOSX/ { m = 1; next }
    m && ($1 == "minos" || $1 == "version") { print $2; exit }')
  if [ -z "$minos" ]; then
    echo "$f: no minimum macOS version recorded"
    fail=1
  elif newer "$minos" "$target"; then
    echo "$f: needs macOS $minos, newer than $target"
    fail=1
  fi
  # Past the first line, which names the file; a dylib also lists its own id.
  id=$(otool -D "$f" | tail -n +2)
  libs=$(otool -L "$f" | tail -n +2 | awk '{ print $1 }' \
           | grep -v -x -F -e "${id:-/usr/lib/}" \
           | grep -v -e '^/usr/lib/' -e '^/System/Library/' -e '^@' || true)
  if [ -n "$libs" ]; then
    echo "$f: loads non-system libraries:" $libs
    fail=1
  fi
done < <(find "$dir" -type f -print0)

if [ "$fail" -ne 0 ]; then
  echo "check_macos_package: some binaries do not run on macOS $target" >&2
  exit 1
fi
echo "check_macos_package: $n Mach-O files run on macOS $target and later"
