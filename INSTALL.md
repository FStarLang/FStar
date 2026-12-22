## Table of Contents ##

  * [Binary package](#binary-package)
  * [Online editor](#online-editor)
  * [OPAM package](#opam-package)
  * [Running F* from a docker image](#running-f-from-a-docker-image)
  * [Nix Package](#nix-package)
  * [Building F* from source](#building-f-from-source)
    * [Prerequisites: OCaml and native build tools](#prerequisites-ocaml-and-native-build-tools)
      * [Instructions for Windows](#instructions-for-windows)
      * [Instructions for Linux and macOS](#instructions-for-linux-and-macos)
      * [Instructions for all OSes](#instructions-for-all-oses)
    * [Building F* and the libraries](#building-f-and-its-libraries)
  * [Runtime dependency: Particular version of Z3](#runtime-dependency-particular-version-of-z3)

## Binary package ##

The easiest way to get a recent binary installation of F\* is to use the 
.scripts/install-fstar.sh script.

The simplest way is to run the following command, which will install the latest
weekly binary release for your platform, including the necessary Z3 binaries.

```
curl -fsSL https://aka.ms/install-fstar | bash -s -- --release
```

The installer will instruct you to add the F* installation directory to your path.

On Windows, run the command in Git Bash (which comes with
[Git for Windows](https://gitforwindows.org/)), MSYS2 or Cygwin.  It links
the binaries into `~/.local/bin` only if it can make symlinks, which needs
Developer Mode (in the Windows settings); otherwise, it tells you
to add the installation's `bin` directory (`~/.local/fstar/bin` by default)
to your `PATH` instead.  On ARM64 Windows it installs the ARM64 package, or
the x86_64 one, which Windows runs emulated, for versions without an ARM64
package.  Without a bash, download the `Windows_NT` zip from the releases
page below, extract it, and add its `fstar\bin` directory to your `PATH`.
F\* on Windows does not need MSYS2 or Cygwin at run time: the package
includes the DLLs that it needs.

You can also manually download the binary of your choice from 
[F\* binaries on GitHub]: https://github.com/FStarLang/FStar/releases

Using a binary package allows you to use F* even if you do not want to
install OCaml on your machine. You will be able to verify F* code, and
to generate OCaml code from F*; but if you want to compile such
generated OCaml code, then you will need OCaml.

### Testing a binary package ###

After installing a F* binary package as described above, you can quickly test
that the binary works on a simple example from the library by doing the following
and observing the expected output shown below.

```
$ fstar.exe -f FStar.List.Tot.Base.fst              
Verified module: FStar.List.Tot.Base
All verification conditions discharged successfully
```

## Online editor ##

You can also try out F\* quickly in your browser by
using the [online F\* editor] that's part of the [F\* tutorial].

[online F\* editor]: https://www.fstar-lang.org/run.php
[F\* tutorial]: https://www.fstar-lang.org/tutorial

## Runtime dependency: Particular version of Z3 ##

If you install from an F* binary package, then it comes with its
own versions of Z3 and you should not need to configure anything
else.

Otherwise, F\* requires specific versions of Z3 to work correctly,
and will refuse to run if the version string does not match.
You should have `z3-5.3.0` in your `$PATH`:

```
❯ z3-5.3.0 --version
Z3 version 5.3.0 - 64 bit
```

On Linux x86_64, the installer uses the standalone binary from Z3's
official manylinux wheel to retain compatibility with Ubuntu 22.04.

On Linux and macOS you can install several Z3 versions usable with F* with
the following command, run from a clone of this repository (any directory
in your `PATH` will do in place of `/usr/local/bin`, for instance `~/bin`):
```bash
sudo .scripts/get_fstar_z3.sh /usr/local/bin
```

## OPAM package ##

If the OCaml package manager (OPAM version 2.0 or later) is present on your platform,
you can install the latest released version of F* and required dependencies
using the following command:

    $ opam install fstar

To instead install the latest development version (`master` branch) you can
use the following command:

    $ opam pin add fstar --dev-repo

Note: To install OCaml and OPAM on your platform please read the
[OCaml and native build tools](#prerequisites-ocaml-and-native-build-tools)
section further below, steps 0 to 3.


## Running F\* from a docker image ##

An alternative to installing binaries is to install a docker image.
We currently provide the following two on docker hub: `fstarlang/fstar-emacs`
with emacs support and `fstarlang/fstar` for purists.
The image is automatically kept up to date through a cloud build.

You only have to install docker and an X server for your platform and you are good to go.
See [Running F\* from a docker image](https://github.com/FStarLang/FStar/wiki/Running-F%2A-from-a-docker-image)
for the details on how to use docker.

## Nix Package ##

On [Linux](https://nixos.org/download.html#nix-install-linux),
[MacOS](https://nixos.org/download.html#nix-install-macos) or
[Windows](https://nixos.org/download.html#nix-install-windows) (using
WSL2), you can use the [Nix package manager](https://nixos.org/) to
install F* from sources in a reproducible way, possibly with binaries
cached.

**Bleeding-edge F\* from sources:**

Install Nix and F\* `master` in one go with two lines of bash:
```bash
# 1. Install the Nix package manager manager (as https://nixos.org/download.html)
sh <(curl -L https://nixos.org/nix/install) --daemon
# 2. Build and install F\* in your profile environment
nix profile install github:FStarLang/FStar --experimental-features 'nix-command flakes'
```

For more information about building F\* from sources with Nix, see
[`./.nix/README.md`](./.nix/README.md).

**F\* release with binary cache**:

If you don't need bleeding-edge F\*, the Nix package collection
[Nixpkgs](https://github.com/NixOS/nixpkgs) provides F\* builds with
binary cache. The command `nix-shell -p fstar` will drop you in a bash
shell with F\*'s binary availaible in path.


## Building F\* from source ##

If you have a serious interest in F\* then we recommend that you build
F\* from the sources on GitHub (the `master` branch).

**Short version**:
Once you have the [required build tools](#prerequisites-ocaml-and-native-build-tools),
clone the repository *with its submodules*, and run `make -j 6` (`gmake -j 6`
on macOS) from the `master` branch of the clone:

```sh
$ git clone --recurse-submodules https://github.com/FStarLang/FStar.git
$ cd FStar
$ make -j 6
```

First we explain how to set up the required build tools.

**Note:** The build needs the `karamel` and `ulib/c/mimalloc` git
  submodules. If you cloned without `--recurse-submodules`, the build
  fails (for instance, on a missing `mimalloc` header); fetch them with:
  ```sh
  $ git submodule update --init --recursive
  ```

**Note:** To compile and use F\* from its sources, you will also need
  to [get a particular version of
  Z3](#runtime-dependency-particular-version-of-z3).

### Prerequisites: OCaml and native build tools ###

The compiler sources are F\* modules. With the default Cherry build, the
compiler is bootstrapped through C; OCaml is not used to build the compiler.
The build still needs an OPAM/OCaml setup to build Karamel (`krml`) and the
OCaml library (`fstar.lib`) for programs extracted to OCaml. Use OCaml 4.14
or later; our CI uses OCaml 5.3.0, which we recommend.

You also need GNU make 4 or later, and a C compiler for the Cherry build
of `fstar.exe`: GCC 15 or later, or clang (see [Building F\* and its
libraries](#building-f-and-its-libraries)).

#### Instructions for Windows ####

F\* builds natively on Windows (the binaries do not depend on
`cygwin1.dll`) in [MSYS2](https://www.msys2.org/)'s CLANG64 environment,
which provides `make`, a shell, and the clang that the Cherry build of
`fstar.exe` needs (see `doc/ref/cherry.md`, "Windows").

On ARM64 Windows, use the *CLANGARM64* environment instead, and
`mingw-w64-clang-aarch64-` in place of `mingw-w64-clang-x86_64-` below:
the Cherry `fstar.exe` is then a native ARM64 binary. OCaml has no
Windows ARM64 port, so the OCaml switch (and `krml`) stays x86_64, which
Windows runs emulated; set `OPAMVAR_arch=x86_64` before step 2.

1. Install MSYS2, open its *CLANG64* shell, and install the tools:
  ```sh
  $ pacman -S --needed make git diffutils unzip zip rsync patch \
      mingw-w64-clang-x86_64-clang mingw-w64-clang-x86_64-lld \
      mingw-w64-clang-x86_64-gmp mingw-w64-clang-x86_64-pkgconf
  ```

2. Install [opam](https://opam.ocaml.org/doc/Install.html) 2.2 or later
   (for instance its Windows binary, in `/usr/local/bin`) and create a
   switch from the CLANG64 shell. Pointing `opam init` at the MSYS2 root
   makes opam use MSYS2 (rather than an internal Cygwin) for system
   packages; the switch is the MinGW-w64 port of OCaml, with its gcc, which
   only the OCaml stages use:
  ```sh
  $ opam init --bare -y --cygwin-local-install --cygwin-location="$(cygpath -w /)"
  $ opam switch create fstar 5.3.0
  $ eval $(opam env --switch=fstar --set-switch)
  ```

3. Clone with symlinks enabled, which needs Developer Mode (or an
   administrator shell), and have MSYS2's `ln -s` make native symlinks:
  ```sh
  $ git clone -c core.symlinks=true -c core.autocrlf=false --recurse-submodules https://github.com/FStarLang/FStar.git
  $ export MSYS=winsymlinks:native
  ```
   The `Makefile` repairs the directory symlinks that git makes as file
   symlinks (`.scripts/windows-dir-symlinks.sh`).

4. Get Z3 with `.scripts/get_fstar_z3.sh ~/bin` (from the clone) and put
   that directory in your `PATH`.

Then follow step 4 in [Instructions for all OSes](#instructions-for-all-oses) below.

#### Instructions for Linux and macOS ####

0. Install the system tools.

   - On Linux, install `git`, GNU `make`, a C compiler (GCC 15 or later,
     or clang), GMP and `pkg-config` with your package manager.

   - On macOS, install the Xcode command line tools (`xcode-select
     --install`), which provide `git` and clang, and then, with
     [Homebrew](https://brew.sh):
     ```sh
     $ brew install opam make gmp pkg-config coreutils
     ```
     Homebrew's `make` is GNU make 4, installed as `gmake`: use `gmake`
     wherever these instructions say `make`. The `make` that comes with
     macOS is GNU make 3.81, which cannot build F\*.

1. Install OPAM (version 2.0 or later), if you did not already above.

   - Installation instructions are available at
     [various](http://opam.ocaml.org/doc/Install.html)
     [places](https://dev.realworldocaml.org/install.html).

2. Initialize OPAM and create a switch with a supported version of OCaml
   ([see above](#prerequisites-ocaml-and-native-build-tools)):
   ```sh
   $ opam init
   $ opam switch create fstar 5.3.0
   $ eval $(opam env --switch=fstar --set-switch)
   ```
   If you allow `opam init` to edit your shell configuration, `opam env`
   is run automatically in new shells. `opam switch list` shows the
   switches you have; any OCaml 4.14 or later works.

3. Get Z3: from the clone, run `.scripts/get_fstar_z3.sh ~/bin` and put
   `~/bin` in your `PATH` (see
   [Runtime dependency](#runtime-dependency-particular-version-of-z3)).

  Then follow [step 4](#instructions-for-all-oses) below.

#### Instructions for all OSes ####

4. F\* depends on a bunch of external OCaml packages which you should install using OPAM:

  ```sh
  $ opam install --deps-only .
  ```

  **Note:** On some Linux distributions, for example Gentoo, where `opambuild` comes pre-installed, you may need run
  `CHECK_IF_PREINSTALLED=false opam install .` instead to prevent build failures.

  **Note:** Some of these opam packages depend on binary packages that you need to install locally
  (eg, using your Linux package manager). So if the command above gives you errors like this:
  ```sh
  [ERROR] The compilation of conf-gmp failed at "./test-win.sh".
  ```
  You can use `depext` to install the missing binary packages, for instance:
  ```sh
  $ opam depext -i conf-gmp
  ```
  On Windows, the OCaml programs (the OCaml `fstar.exe`, `krml`) need DLLs
  such as `libgmp-10.dll` from MSYS2's MinGW-w64 `bin` directory: add it to
  your Windows `PATH` to run them outside MSYS2, or you will get popups like
  this one (the Cherry `fstar.exe` is linked statically and needs none):
  ```sh
  The code execution cannot proceed because libgmp-10.dll was not found. Reinstall the program may fix this problem.
  ```

### Building F\* and its libraries ###

Once you have the required build tools (see above), run the following
command (you can use -j N, where N is a parallel factor suitable for
your machine):

    $ make -j N

(on macOS, `gmake -j N`; `make -j $(nproc)` on Linux and
`gmake -j $(sysctl -n hw.ncpu)` on macOS use all your cores).

This builds the F\* compiler (with Pulse support baked in), verifies
the standard library and the Pulse library, and installs the result
into `out/`. You can then add `out/bin` to your `PATH`.

The installed `fstar.exe` is compiled to C with F\*'s Cherry backend,
which needs GCC 15 or later, or clang. Clang gives the fastest compiler.
The build picks the first that works of `$CC` (if set), `clang`,
`clang-22` down to `clang-18`, `gcc-16`, `gcc-15` and `cc`; set
`CHERRY_CC` to choose another (on Windows only clang works). Without one,
or with `CHERRY=0`, the build installs the OCaml-compiled `fstar.exe`
instead. OCaml is needed
either way. See `doc/ref/cherry.md`, "The compiler".

Run `make help` for a list of all available targets.

   **Note:** On Windows this generates a *native* F\* binary, that is,
   a binary that does *not* depend on `cygwin1.dll`, since [the setup above](#instructions-for-windows)
   uses a *native* Windows
   port of OCaml and MSYS2's MinGW-w64 clang.  MSYS2 is just there to provide `make` and other
   utilities required for the build.  This also means that when
   linking C libraries with OCaml compiled objects one needs to use
   the *correct* mingw libraries and *not* the Cygwin ones. OCaml uses
   special `flexlink` technology for this. See `examples/crypto` and
   `contrib/CoreCrypto/ml` for examples.

The build is a multi-stage bootstrapping process (stage0 → stage1 →
stage2 → stage3). For details see [doc/ref/bootstrapping](doc/ref/bootstrapping).
