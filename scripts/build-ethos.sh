#!/usr/bin/env bash
# Build Ethos, the reference checker of Eunoia proofs, at the commit that the
# pinned Logos pins (`ETHOS_VERSION` in Logos's install/get-eo-compiler.sh), so
# that it agrees with the CPC signature telos's proofs are checked against
# (`.lake/packages/Cpc/install/defs/Cpc.cached.eo`). Prints the path of the
# `ethos` executable. A second run with the same pin reuses the build.
#
#   scripts/build-ethos.sh [--jobs N]
#
# Needs cmake >= 3.12, a C++17 compiler, the GMP development headers
# (libgmp-dev) and curl, and `lake build` or `lake update` run first, for the
# Logos package.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."

jobs="$(nproc 2>/dev/null || echo 4)"
if [ "${1:-}" = "--jobs" ]; then jobs="${2:?--jobs needs a value}"; fi

pin_file=.lake/packages/Cpc/install/get-eo-compiler.sh
[ -f "${pin_file}" ] || { echo "error: ${pin_file} is missing: run lake build first" >&2; exit 1; }
version="$(sed -n 's/^ETHOS_VERSION="\([0-9a-f]*\)"$/\1/p' "${pin_file}")"
[ -n "${version}" ] || { echo "error: no ETHOS_VERSION in ${pin_file}" >&2; exit 1; }

dir=".lake/ethos/${version}"
exe="${dir}/build/src/ethos"
if [ ! -x "${exe}" ]; then
  rm -rf "${dir}"
  mkdir -p "${dir}/src"
  curl -sSLf "https://github.com/cvc5/ethos/archive/${version}.tar.gz" |
    tar --strip-components 1 -xz -C "${dir}/src"
  cmake -S "${dir}/src" -B "${dir}/build" -DCMAKE_BUILD_TYPE=Release >&2
  cmake --build "${dir}/build" --parallel "${jobs}" --target ethos >&2
fi
echo "$(pwd)/${exe}"
