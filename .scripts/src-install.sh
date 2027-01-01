#!/bin/bash

set -eu

if [ $# -ne 2 ]; then
	echo "Usage: $0 <build_root> <prefix>" >&2
	exit 1
fi

BROOT="$(realpath "$1")"

PREFIX="$2"
mkdir -p "$PREFIX"
PREFIX="$(realpath "$PREFIX")"

# The tests.ml directory may not exist after a build, and rsync
# in src-install will complain if so. Create it just in case.
mkdir -p "${BROOT}/tests.ml"

# A Cherry source package builds no OCaml compiler, so it has no use for the
# stage's dune/ project and OCaml sources (links to OCaml extraction outputs,
# which may dangle, as these are not generated when building with Cherry).
NO_OCAML=()
if [ -n "${SRC_INSTALL_CHERRY:-}" ]; then
  NO_OCAML=(--filter="- /dune" --filter="- /*.ml")
fi

# Note: we must exclude everything in the Dune build directories, since
# if some files "vanish" during this copy, rsync will fail (even if
# ignored). We could also copy everything over and then remove the
# leftovers, but cp -r will also abort if some file disappears just
# before it tries to copy it. This seems robust.
rsync -r --copy-links                   \
  --delete-excluded                     \
  --delete-after                        \
  --filter="- **/*.checked"             \
  --filter="- **/*.checked.inputs"      \
  --filter="- **/*.checked.lax"         \
  --filter="- **/_build"                \
  --filter="- **/*.o"                   \
  --filter="- **/*.a"                   \
  --filter="- **/*.exe"                 \
  --filter="- **/*.cm*"                 \
  --filter="- **/*.*depend*"            \
  --filter="- /out"                     \
  --filter="- /.gitignore"              \
  --filter="- /.fstarlock"              \
  --filter="- /dune-lib"                \
  --filter="- /cherry"                  \
  --filter="- /fstarc.c"                \
  --filter="- /tests.c"                 \
  ${NO_OCAML[@]+"${NO_OCAML[@]}"}        \
  "${BROOT}/" "${PREFIX}/"

# Of the mimalloc submodule, only its sources and license (and no .git file).
find "${PREFIX}/ulib/c/mimalloc" -mindepth 1 -maxdepth 1 \
  ! -name include ! -name src ! -name LICENSE -exec rm -rf {} +

cp LICENSE* "${PREFIX}"
cp README.md "${PREFIX}"
cp INSTALL.md "${PREFIX}"
cp version.txt "${PREFIX}"

cp -H -r src "${PREFIX}/src"
cp .scripts/get_fstar_z3.sh "${PREFIX}/get_fstar_z3.sh"
cp fstar.opam "${PREFIX}/fstar.opam"
mkdir "${PREFIX}/mk"
cp mk/lib.mk "${PREFIX}/mk/lib.mk"
cp mk/common.mk "${PREFIX}/mk/common.mk"
cp -H mk/fstar-12.mk "${PREFIX}/mk/fstar-12.mk"
cp mk/generic-1.mk "${PREFIX}/mk/generic-1.mk"
cp mk/custard-extract.mk "${PREFIX}/mk/custard-extract.mk"
cp mk/cherry-cc.mk "${PREFIX}/mk/cherry-cc.mk"
cp mk/cherry-exe.mk "${PREFIX}/mk/cherry-exe.mk"
mkdir "${PREFIX}/.scripts"
cp .scripts/bin-install.sh  "${PREFIX}/.scripts"
cp .scripts/mk-package.sh   "${PREFIX}/.scripts"
cp .scripts/get_fstar_z3.sh "${PREFIX}/.scripts"
cp .scripts/package_z3.sh   "${PREFIX}/.scripts"

# Copy a clean checkout of karamel
mkdir "${PREFIX}/karamel"
git -C karamel archive HEAD | tar -C "${PREFIX}/karamel" -x

cp mk/src_package_mk.mk "${PREFIX}/Makefile"

# The makefiles above are copied by name, so a new `include mk/...' in any of
# them is a file the package silently lacks -- which is how mk/custard-extract.mk
# went missing, and the package only fails much later, in check_lib.  Every
# include one of them names has to have been copied.
MISSING=""
for f in "${PREFIX}"/mk/*.mk "${PREFIX}/Makefile"; do
  for inc in $(sed -n 's,^-\?include \(mk/[^ ]*\.mk\).*,\1,p' "$f"); do
    if ! [ -f "${PREFIX}/${inc}" ]; then
      MISSING="${MISSING} ${f} -> ${inc}"
    fi
  done
done
if [ -n "${MISSING}" ]; then
  echo "src-install.sh: the package includes makefiles it does not ship:${MISSING}" >&2
  exit 1
fi

# Make sure the source package has a proper version.
FSTAR_COMMIT=$(git describe --match="" --always --abbrev=40 --dirty 2>/dev/null || echo unset)
FSTAR_COMMITDATE=$(git log --pretty=format:%ci -n 1 2>/dev/null || echo unset)
# NB: ^ has to be in-sync with make_fstar_version.sh
echo "## LINES BELOW ADDED BY src-install.sh" >> "${PREFIX}/Makefile"
echo "export FSTAR_COMMITDATE=$FSTAR_COMMITDATE" >> "${PREFIX}/Makefile"
echo "export FSTAR_COMMIT=$FSTAR_COMMIT" >> "${PREFIX}/Makefile"
if [[ -n "${FSTAR_VERSION:-}" ]]; then
  echo "export FSTAR_VERSION=$FSTAR_VERSION" >> "${PREFIX}/Makefile"
fi

# Remove extra ML files, rsync has resolved the links
# into the corresponding files already, and these would be
# duplicates.
rm -rf "$PREFIX"/*.ml
rm -rf "$PREFIX"/*.pluginml
