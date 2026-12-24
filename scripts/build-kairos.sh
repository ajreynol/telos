#!/usr/bin/env bash
# Build Kairos (https://github.com/cvc5/kairos), the fast CPC proof checker
# that `telos --check-proof` and `scripts/testbed.py check --proofs` run. It is
# proven to refine Logos: it accepts only refutations that Logos accepts. Prints
# the path of the `kairos` executable, `.lake/kairos/bin/kairos`. A second run
# with the same pin reuses the build.
#
#   scripts/build-kairos.sh
#
# A tool of its own, not a Lake dependency: neither telos nor its proofs
# (`verification/`) use it. Needs curl, tar, python3 and Lake.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."

# Kairos must refine the same Logos checker that telos uses.
KAIROS_VERSION="71693286a469e6668909cd5fb28753a2088b4ea9"

root="$(pwd)/.lake/kairos"
exe="${root}/bin/kairos"
stamp="${root}/bin/version"
logos="$(sed -n '/^name = "Cpc"/,/^rev/s/^rev = "\([0-9a-f]*\)"$/\1/p' lakefile.toml)"
want="${KAIROS_VERSION} ${logos}"
if [ ! -x "${exe}" ] || [ "$(cat "${stamp}" 2>/dev/null)" != "${want}" ]; then
  src="${root}/${KAIROS_VERSION}"
  if [ ! -f "${src}/lakefile.toml" ]; then
    tmp="$(mktemp -d)"
    trap 'rm -rf "${tmp:?}"' EXIT
    curl -sSLf "https://github.com/cvc5/kairos/archive/${KAIROS_VERSION}.tar.gz" |
      tar --strip-components 1 -xz -C "${tmp}"
    mkdir -p "${root}"
    mv "${tmp}" "${src}"
  fi
  refines="$(python3 -c 'import json, sys
print(next(p["rev"] for p in json.load(open(sys.argv[1]))["packages"] if p["name"] == "Cpc"))' \
    "${src}/lake-manifest.json")"
  if [ "${refines}" != "${logos}" ]; then
    # Logos can advance its proofs without changing the checker. Compare the
    # pinned trees, including the signature, parser, semantics and toolchain.
    pkg=.lake/packages/Cpc
    if ! git -C "${pkg}" merge-base --is-ancestor "${refines}" "${logos}" ||
       ! git -C "${pkg}" diff --quiet "${refines}" "${logos}" -- . ':!Cpc/Proofs/' ':!docs/' ':!scripts/'; then
      echo "error: cannot confirm identical Logos checkers for Kairos (${refines}) and telos (${logos})" >&2
      exit 1
    fi
  fi
  (cd "${src}" && lake build kairos) >&2
  mkdir -p "${root}/bin"
  cp "${src}/.lake/build/bin/kairos" "${exe}"
  echo "${want}" > "${stamp}"
fi
echo "${exe}"
