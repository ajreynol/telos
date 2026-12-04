#!/usr/bin/env bash
#
# Fetch Logos's prebuilt proof build for the pinned Logos commit, so that
# `lake -d verification build TelosFull` builds only telos's own proofs instead
# of Logos's (hours of Lean).
#
# Logos's CI publishes, for each commit of its main whose proof it built, the
# pre-release build-<commit> of github.com/cvc5/logos: Lake's .lake/build and
# verification/.lake/build of the whole proof (scripts/cpc-proofs-publish.sh in
# Logos). This script downloads the one of the commit that
# verification/lake-manifest.json pins, checks it against its SHA256SUMS, and
# unpacks it into the Logos packages of verification/.lake/packages:
#
#   .lake/build               -> verification/.lake/packages/Cpc/.lake/build
#   verification/.lake/build  -> verification/.lake/packages/LogosVerification/verification/.lake/build
#
# Lake takes it as up to date only if the Lean toolchain, the platform, Mathlib
# and its dependencies, and Logos's sources are those Logos built it with (it
# decides by the hashes in the .trace files): otherwise it rebuilds what
# differs. Lean does not check an imported module's proofs again, so using the
# build trusts the Logos CI run that made it, as its release notes say.
#
#   scripts/fetch-logos-build.sh          fetch and unpack it
#   scripts/fetch-logos-build.sh --check  only say whether it is published
#
# Run it after Lake has fetched the dependencies (e.g. after
# `lake -d verification exe cache get`). Exit status: 0 done (or published,
# with --check), 2 no build is published for the commit (yet: Logos's CI
# publishes it some hours after the commit lands on main), 1 another error.

set -euo pipefail

root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
ver="${root}/verification"
pkgs="${ver}/.lake/packages"
repo="cvc5/logos"

check_only=false
case "${1:-}" in
  "") ;;
  --check) check_only=true ;;
  *) echo "Usage: $0 [--check]" >&2; exit 1 ;;
esac

rev="$(python3 -c 'import json,sys
for p in json.load(open(sys.argv[1]))["packages"]:
    if p["name"] == "LogosVerification": print(p["rev"])' "${ver}/lake-manifest.json")"
[ -n "${rev}" ] || { echo "error: no LogosVerification in verification/lake-manifest.json" >&2; exit 1; }
tag="build-${rev}"
url="https://github.com/${repo}/releases/download/${tag}"

dl="${ver}/.lake/logos-build"
rm -rf "${dl}"
mkdir -p "${dl}"
trap 'rm -rf "${dl}"' EXIT

if ! curl -fsL -o "${dl}/SHA256SUMS" "${url}/SHA256SUMS"; then
  echo "No Logos proof build is published for ${rev} (no release ${tag} of ${repo})." >&2
  exit 2
fi
mapfile -t parts < <(awk '{print $2}' "${dl}/SHA256SUMS" | sed 's/^\*//' | sort)
[ "${#parts[@]}" -gt 0 ] || { echo "error: ${tag}'s SHA256SUMS lists no files" >&2; exit 1; }
os="$(uname -s | tr '[:upper:]' '[:lower:]')"
arch="$(uname -m)"
case "${parts[0]}" in
  *-"${os}-${arch}".tar.zst.*) ;;
  *) echo "error: ${tag} is for another platform (${parts[0]}), not ${os} ${arch}" >&2; exit 1 ;;
esac
if ${check_only}; then
  echo "${tag} is published: ${parts[*]}"
  exit 0
fi

for d in Cpc LogosVerification; do
  [ -d "${pkgs}/${d}" ] || {
    echo "error: ${pkgs}/${d} is missing: let Lake fetch the dependencies first (lake -d verification exe cache get)" >&2
    exit 1
  }
  have="$(git -C "${pkgs}/${d}" rev-parse HEAD)"
  [ "${have}" = "${rev}" ] || {
    echo "error: ${pkgs}/${d} is at ${have}, not the pinned ${rev}: run lake -d verification exe cache get" >&2
    exit 1
  }
done

echo "Downloading ${tag} (${#parts[@]} part(s), about 2 GB)"
for p in "${parts[@]}"; do
  curl -fsSL --retry 3 -o "${dl}/${p}" "${url}/${p}"
done
(cd "${dl}" && sha256sum --quiet -c SHA256SUMS)

echo "Unpacking"
mkdir -p "${dl}/x"
for p in "${parts[@]}"; do cat "${dl}/${p}"; rm -f "${dl}/${p}"; done | zstd -dc | tar -xf - -C "${dl}/x"
[ -d "${dl}/x/.lake/build" ] && [ -d "${dl}/x/verification/.lake/build" ] || {
  echo "error: ${tag} does not hold .lake/build and verification/.lake/build" >&2
  exit 1
}

place() {
  rm -rf "$2"
  mkdir -p "$(dirname "$2")"
  mv "$1" "$2"
}
place "${dl}/x/.lake/build" "${pkgs}/Cpc/.lake/build"
place "${dl}/x/verification/.lake/build" "${pkgs}/LogosVerification/verification/.lake/build"
echo "Logos's proof build for ${rev} is in place."
