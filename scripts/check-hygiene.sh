#!/usr/bin/env bash
# Fails on proof escape hatches (sorry/admit/axiom) anywhere in the solver, and on
# trusted-code markers (unsafe/@[extern]/implemented_by) that are not listed in
# TRUSTED.md. Textual, so it needs no toolchain. Comments are scanned too.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."

mapfile -d '' files < <(find Telos TelosTests ReaderCheck verification/TelosProofs verification/TelosFull Main.lean FuzzMain.lean ReaderCheckMain.lean Telos.lean -name '*.lean' -print0)
status=0

if LC_ALL=C grep -nHE "(^|[^[:alnum:]_'])(sorry|admit|axiom)([^[:alnum:]_']|$)" "${files[@]}"; then
  echo "error: forbidden proof escape hatch (sorry/admit/axiom) found" >&2
  status=1
fi

# Each trusted marker must sit in a file that TRUSTED.md names.
while IFS=: read -r file line _; do
  if ! grep -qF "\`${file}\`" TRUSTED.md; then
    echo "error: ${file}:${line} uses unsafe/@[extern]/implemented_by but is not listed in TRUSTED.md" >&2
    status=1
  fi
done < <(LC_ALL=C grep -nHE "(^|[^[:alnum:]_'])(unsafe|implemented_by)([^[:alnum:]_']|$)|@\[extern" "${files[@]}" || true)

# The specification (TRUSTED.md) builds only on Logos's specification, not on the
# Eunoia programs compiled from Cpc.eo (Cpc.Logos: the rules, the checker,
# __eo_typeof, __eo_nil). Its files import only each other and these modules.
spec_files=(Telos/Core/Node/Kind.lean Telos/Core/Node/TypeNode.lean Telos/Core/Node/SkolemId.lean
  Telos/Core/Node/TypeRules.lean Telos/Core/Node/TypeToEo.lean Telos/Core/Node/KindTy.lean Telos/Core/Node/Node.lean
  Telos/Core/Node/ToEo.lean verification/TelosProofs/Core/Spec.lean)
spec_imports='^(Telos\.Core\.Node\.(Kind|TypeNode|SkolemId|TypeRules|TypeToEo|KindTy|Node|ToEo)|Std\.Data\.HashMap|Cpc\.(LogosTerm|SmtEval|SmtSyntax|SmtTyping|SmtTranslate|SmtModel|Spec))$'
while IFS=: read -r file line text; do
  mod=$(sed -E 's/^[[:space:]]*(public[[:space:]]+)?import[[:space:]]+(all[[:space:]]+)?//; s/[[:space:]]+$//' <<<"${text}")
  if ! LC_ALL=C grep -qE "${spec_imports}" <<<"${mod}"; then
    echo "error: ${file}:${line}: specification file imports ${mod}, outside the trusted base (TRUSTED.md)" >&2
    status=1
  fi
done < <(LC_ALL=C grep -nHE '^[[:space:]]*(public[[:space:]]+)?import[[:space:]]' "${spec_files[@]}")

# Layers (lakefile.toml): Telos/Core imports only Core (and Logos, Lean);
# Telos/Rewriter does not import the preprocessor, the solver or the front end;
# the preprocessor not the solver or the front end; the solver not the front
# end. Likewise the proofs of Core (verification/TelosProofs/Core) import only
# Core.
layer_check() {  # dir, pattern of forbidden imports
  while IFS=: read -r file line text; do
    echo "error: ${file}:${line}: ${text} crosses a layer (lakefile.toml)" >&2
    status=1
  done < <(find "$1" -name '*.lean' -print0 | xargs -0 grep -nHE "^[[:space:]]*(public[[:space:]]+)?import[[:space:]]+(all[[:space:]]+)?($2)" || true)
}
layer_check Telos/Core 'Telos\.(Rewriter|Frontend|Preprocess|Solver)\b'
layer_check Telos/Rewriter 'Telos\.(Frontend|Preprocess|Solver)\b'
layer_check Telos/Preprocess 'Telos\.(Frontend|Solver)\b'
layer_check Telos/Solver 'Telos\.Frontend\b'
# The SAT layer (Telos/Solver/Prop/Minisat) knows no terms: it imports only
# itself, so that another CDCL(T) solver can replace it
# (docs/theory-engine-plan.md, Stage 6).
layer_check Telos/Solver/Prop/Minisat 'Telos\.(Core|Rewriter|Frontend|Preprocess)\b'
while IFS=: read -r file line text; do
  echo "error: ${file}:${line}: ${text} leaves the SAT layer (Telos/Solver/Prop/Minisat)" >&2
  status=1
done < <(find Telos/Solver/Prop/Minisat -name '*.lean' -print0 |
  xargs -0 grep -nHE '^[[:space:]]*(public[[:space:]]+)?import[[:space:]]+(all[[:space:]]+)?Telos\.Solver\.' |
  grep -vE ':[[:space:]]*(public[[:space:]]+)?import[[:space:]]+(all[[:space:]]+)?Telos\.Solver\.Prop\.Minisat\.' || true)
# telos reads terms without Logos's parser (only its lexical rules,
# `Logos.Parser.Core`); `ReaderCheck/` compares the two and is not part of telos.
layer_check Telos 'ReaderCheck\b'
for f in Telos/Frontend/Script.lean Telos/Frontend/Elab.lean Telos/Frontend/SmtOpsGen.lean; do
  if LC_ALL=C grep -nHE "^[[:space:]]*(public[[:space:]]+)?import[[:space:]]+(all[[:space:]]+)?(Cpc\.(Api|Parser)|Logos\.Parser(\.Datatypes)?)[[:space:]]*$" "$f"; then
    echo "error: ${f} imports Logos's parser: telos reads terms itself (Telos/Frontend/Elab.lean)" >&2
    status=1
  fi
done
layer_check verification/TelosProofs/Core '(Telos\.(Rewriter|Frontend|Preprocess)|TelosProofs\.(Rewriter|Preprocess))\b|Telos$'

[ "${status}" -eq 0 ] && echo "Hygiene check passed (${#files[@]} Lean files)."
exit "${status}"
