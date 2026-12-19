#!/usr/bin/env bash
# Check telos's reader of terms (Telos/Frontend/Elab.lean) against Logos's
# parser: `telos-reader-check` (ReaderCheck/) on each file, by default the
# SMT-LIB files of test/. Prints the files that do not agree and fails if a
# file mismatches. Any other files may be given, e.g. a benchmark set:
#   scripts/check/reader.sh $(find DIR -name '*.smt2')
# Environment: JOBS (default 8), TIMEOUT per file in seconds (default 120).
set -uo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/../.."
lake build telos-reader-check >/dev/null || exit 1
bin=.lake/build/bin/telos-reader-check
if [ "$#" -eq 0 ]; then
  mapfile -t files < <(find test -name '*.smt2' | sort)
else
  files=("$@")
fi
out=$(printf '%s\0' "${files[@]}" | xargs -0 -P "${JOBS:-8}" -n 1 sh -c \
  'r=$(timeout '"${TIMEOUT:-120}"' '"$bin"' "$1" 2>&1) || [ -n "$r" ] || r="$1	timeout or crash"; printf "%s\n" "$r" | head -c 2000; echo' _)
agree=$(grep -c "	agree$" <<<"$out")
refuse=$(grep -c "	both refuse" <<<"$out")
capture=$(grep -c "	capture refused:" <<<"$out")
bad=$(grep -v "	agree$\|	both refuse\|	capture refused:\|^$" <<<"$out")
echo "${#files[@]} files: ${agree} agree, ${refuse} refused by both, ${capture} refused for capture by telos"
if [ -n "$bad" ]; then
  echo "$bad"
  exit 1
fi
