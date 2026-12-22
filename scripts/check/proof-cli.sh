#!/usr/bin/env bash
# Exercise the opt-in checker on files and mixed SMT-LIB responses.
set -euo pipefail
cd "$(dirname "$0")/../.."
telos=.lake/build/bin/telos
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

for f in test/rewriter/*.smt2; do
  "$telos" --proof-dir "$tmp" --check-proof "$f" | diff - "${f%.smt2}.expected"
done
for f in test/preprocess/*.smt2; do
  "$telos" --post-asserts --proof-dir "$tmp" --check-proof "$f" | diff - "${f%.smt2}.expected"
done

# The checker gets only the commands inside each proof, never other responses.
cat > "$tmp/script.smt2" <<'EOF'
(echo "(not a proof)")
(simplify (not false))
(assert false)
(check-sat)
(get-proof)
EOF
"$telos" --proof --dump-proofs "$tmp/script.smt2" > "$tmp/expected"
"$telos" --proof --dump-proofs --check-proof "$tmp/script.smt2" | diff - "$tmp/expected"
"$telos" --theory-events --proof --check-proof test/theory-events/dt-clash.smt2 > "$tmp/events"
grep -q '^(step ' "$tmp/events"

# Exercise the installed binary's PATH lookup outside the Lake build tree.
cp "$telos" "$tmp/telos"
reject() {
  if PATH="$tmp" "$tmp/telos" --check-proof "$@" > "$tmp/out" 2> "$tmp/err"; then
    echo "export succeeded without a valid checker verdict" >&2
    exit 1
  fi
  grep -q -- '--check-proof' "$tmp/err"
  if grep -q '^(step ' "$tmp/out"; then exit 1; fi
}
reject --produce-proofs "$tmp/script.smt2"  # missing checker
echo unchanged > "$tmp/proof-0.cpc"
for verdict in 'incorrect 1' 'incomplete 2' 'correct 1' 'unexpected 0'; do
  printf '#!/bin/sh\necho %s\nexit %s\n' "${verdict% *}" "${verdict#* }" > "$tmp/kairos"
  chmod +x "$tmp/kairos"
  reject --proof-dir "$tmp" "$tmp/script.smt2"
  grep -qx unchanged "$tmp/proof-0.cpc"
  reject --proof "$tmp/script.smt2"
  reject --dump-proofs "$tmp/script.smt2"
  reject --post-asserts --proof test/preprocess/basic.smt2
  reject --theory-events --proof test/theory-events/dt-clash.smt2
done
PATH="$tmp" "$tmp/telos" --proof --dump-proofs "$tmp/script.smt2" | diff - "$tmp/expected"
