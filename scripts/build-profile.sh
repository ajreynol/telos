#!/usr/bin/env bash
# Build telos and telos-fuzz with the profiling probes (`--profile`), in
# .lake/profile, and print the directory of the executables.
#
# The probes time pure code, which takes `unsafe` code (profiling/Profile.lean),
# so telos itself is built without them (Telos/Core/Profile.lean). This copies
# the sources and puts the probes in the copy.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
root=$PWD
dir=$root/.lake/profile
[ -d .lake/packages ] || { echo "error: build telos first: lake build telos" >&2; exit 1; }
mkdir -p "$dir/.lake"
ln -sfn "$root/.lake/packages" "$dir/.lake/packages"
rm -rf "$dir/Telos"
cp -rp Telos Telos.lean Main.lean FuzzMain.lean lakefile.toml lake-manifest.json lean-toolchain "$dir/"
cp -p profiling/Profile.lean "$dir/Telos/Core/Profile.lean"
(cd "$dir" && lake build telos telos-fuzz >&2)
echo "$dir/.lake/build/bin"
