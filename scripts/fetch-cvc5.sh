#!/usr/bin/env bash
# Fetch a release of cvc5, for `scripts/check/models.py`, which only evaluates
# printed models with it: any recent version will do, so this is not the pin of
# `cvc5.toml`. Prints the path of the `cvc5` executable. A second run reuses it.
#
#   scripts/fetch-cvc5.sh
#
# Needs curl, sha256sum and unzip, on Linux x86-64.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."

version=1.5.0
sha256=1627d6a1debbb64d1f7ae3659233d8e14e1ac53db22c1f4e5663da8972ddd6a6

dir=".lake/cvc5/${version}"
if [ ! -x "${dir}/cvc5" ]; then
  mkdir -p "${dir}"
  curl -sSLf -o "${dir}/cvc5.zip" \
    "https://github.com/cvc5/cvc5/releases/download/cvc5-${version}/cvc5-Linux-x86_64-static.zip"
  echo "${sha256}  ${dir}/cvc5.zip" | sha256sum --check --quiet >&2
  unzip -q -o -j "${dir}/cvc5.zip" '*/bin/cvc5' -d "${dir}"
  rm "${dir}/cvc5.zip"
fi
echo "$(pwd)/${dir}/cvc5"
