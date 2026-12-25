#!/usr/bin/env bash
# Fails on proof escape hatches (sorry/admit/axiom) anywhere in the solver, and on
# implementations that Lean does not check (unsafe/@[extern]/implemented_by):
# telos has none (TRUSTED.md). Textual, so it needs no toolchain. Comments are
# scanned too. (profiling/, which is not part of telos, is not scanned.)
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/../.."

mapfile -d '' files < <(find Telos TelosTests ReaderCheck verification/TelosProofs verification/TelosFull Main.lean FuzzMain.lean ReaderCheckMain.lean Telos.lean -name '*.lean' -print0)
status=0

if LC_ALL=C grep -nHE "(^|[^[:alnum:]_'])(sorry|admit|axiom)([^[:alnum:]_']|$)" "${files[@]}"; then
  echo "error: forbidden proof escape hatch (sorry/admit/axiom) found" >&2
  status=1
fi

if LC_ALL=C grep -nHE "(^|[^[:alnum:]_'])(unsafe[A-Za-z]*|implemented_by|ptrAddrUnsafe)([^[:alnum:]_']|$)|extern[[:space:]]" "${files[@]}"; then
  echo "error: unsafe/@[extern]/implemented_by found: telos has none (TRUSTED.md)" >&2
  status=1
fi

# Addresses are used only in caches proven not to depend on them.
if LC_ALL=C grep -nHE "withPtrAddr" "${files[@]}" | grep -v "^Telos/Core/PtrMemo.lean:"; then
  echo "error: withPtrAddr outside Telos/Core/PtrMemo.lean: use its caches" >&2
  status=1
fi

# The specification (TRUSTED.md) builds only on Logos's specification, not on the
# Eunoia programs compiled from Cpc.eo (Cpc.Logos: the rules, the checker,
# __eo_typeof, __eo_nil). Also audit the proven compiler replacements imported
# by the typing rules: they must stay below the checker too.
spec_files=(Telos/Core/Node/Kind.lean Telos/Core/Node/TypeNode.lean Telos/Core/Node/SkolemId.lean
  Telos/Core/Node/CheckedRules.lean Telos/Core/Node/TypeRules.lean Telos/Core/Node/TypeToEo.lean Telos/Core/Node/KindTy.lean Telos/Core/Node/Node.lean
  Telos/Core/Node/ToEo.lean verification/TelosProofs/Core/Spec.lean
  Telos/Core/LogosNative.lean Telos/Core/Native/Primitives.lean Telos/Core/Native/SmtGen.lean Telos/Core/CopyEq.lean)
spec_imports='^(Telos\.Core\.Node\.(Kind|TypeNode|SkolemId|CheckedRules|TypeRules|TypeToEo|KindTy|Node|ToEo)|Telos\.Core\.(LogosNative|Native\.SmtGen|CopyEq)|Std\.Data\.HashMap|Cpc\.(LogosTerm|SmtEval|SmtSyntax|SmtTyping|SmtTranslate|SmtModel|Spec))$'
while IFS=: read -r file line text; do
  mod=$(sed -E 's/^[[:space:]]*(public[[:space:]]+)?import[[:space:]]+(all[[:space:]]+)?//; s/[[:space:]]+$//' <<<"${text}")
  # Native datatype validation shares the checked names of a declaration block.
  if [ "${file}" = Telos/Core/Node/TypeNode.lean ] && [ "${mod}" = Std.Data.HashSet ]; then continue; fi
  # The proof tactic imports Lean, not any Logos implementation.
  if [ "${file}" = Telos/Core/CopyEq.lean ] && [ "${mod}" = Lean ]; then continue; fi
  # The primitive definitions used by LogosNative have no imports.
  if [ "${file}" = Telos/Core/LogosNative.lean ] && [ "${mod}" = Telos.Core.Native.Primitives ]; then continue; fi
  if ! LC_ALL=C grep -qE "${spec_imports}" <<<"${mod}"; then
    echo "error: ${file}:${line}: ${mod} is outside the allowed specification dependencies (TRUSTED.md)" >&2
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
# A program with a module of Lean's own library initializes all of Lean, about
# 20 ms, each time it starts (Telos/Frontend/NameMap.lean). Only the tactic that
# the proofs use imports it.
while IFS=: read -r file line text; do
  echo "error: ${file}:${line}: ${text}: telos would initialize all of Lean at each start" >&2
  status=1
done < <(find Telos Main.lean -name '*.lean' ! -path Telos/Core/CopyEq.lean -print0 |
  xargs -0 grep -nHE '^[[:space:]]*(public[[:space:]]+)?import[[:space:]]+(all[[:space:]]+)?Lean(\.|[[:space:]]|$)' || true)
# Proofs, independent checkers and tests depend on Telos in one direction.
# Only Core imports Logos directly. The other layers use the Telos API.
for path in Main.lean Telos.lean Telos; do
  layer_check "$path" '(ReaderCheck|TelosTests|TelosProofs|TelosFull)\b'
done
for path in Main.lean Telos.lean Telos/{Frontend,Preprocess,Rewriter,Solver}; do
  layer_check "$path" '(Cpc|Logos)\b'
done
for f in Telos/Core/Sexp.lean Telos/Frontend/{Sexp,Atom,Script,Elab,SmtOpsGen}.lean; do
  if LC_ALL=C grep -nHE "^[[:space:]]*(public[[:space:]]+)?import[[:space:]]+(all[[:space:]]+)?(Cpc\.(Api|Parser)|Logos\.Parser(\.[[:alnum:]_.]+)?)[[:space:]]*$" "$f"; then
    echo "error: ${f} imports Logos's parser: telos reads terms itself (Telos/Frontend/Elab.lean)" >&2
    status=1
  fi
done
layer_check verification/TelosProofs/Core '(Telos\.(Rewriter|Frontend|Preprocess)|TelosProofs\.(Rewriter|Preprocess))\b|Telos$'

# Structure (docs/cvc5-map.md). A hand-written module stays under 1500 lines;
# split a larger one along cvc5's classes, as the theory engine is. Generated
# files (a "do not edit" line near the top) are exempt, and the files below may
# not grow past the size they had when the rule came in.
max_lines=1500
declare -A long_ok=(
  [Telos/Core/Node/SmtTypeFast.lean]=2913
  [Telos/Rewriter/Theory/Strings.lean]=1680
)
while IFS= read -r -d '' f; do
  head -5 "$f" | grep -qi 'do not edit' && continue
  n=$(wc -l < "$f")
  cap=${long_ok[$f]:-${max_lines}}
  if [ "${n}" -gt "${cap}" ]; then
    echo "error: ${f} has ${n} lines, more than ${cap}: split it (docs/cvc5-map.md)" >&2
    status=1
  fi
done < <(find Telos -name '*.lean' -print0)

# Each module of the solver says, in its header, what of cvc5 it ports, or that
# it has no cvc5 counterpart (a certificate, a test tool).
while IFS= read -r -d '' f; do
  if ! awk '/^\/-!/{p=1} p{print} p&&/-\//{exit}' "$f" | grep -q 'cvc5'; then
    echo "error: ${f}: its header (/-! ... -/) names no cvc5 counterpart, nor says it has none" >&2
    status=1
  fi
done < <(find Telos/Solver -name '*.lean' -print0)

# A theory's solver (Telos/Solver/Theory/<theory>/) imports, of the other
# theories, only the equality engine's (Uf/) and those listed here, as
# "importer:imported". What theories share goes in Telos/Solver/Theory/ (the
# engine, the lemma proofs' helpers) or Telos/Solver/Expr/ (datatype types).
# - Quantifiers:Arith: counterexample-guided and enumerative instantiation use
#   arithmetic's monomial sums (`ArithMSum`), as cvc5's do;
# - Uf:*: the theory states the equality engine holds (Uf/EqualityEngine.lean),
#   because the theories react to its notifications.
theory_imports_ok=" Quantifiers:Arith Uf:Arrays Uf:Datatypes Uf:Sets Uf:Strings "
for dir in Telos/Solver/Theory/*/; do
  from=$(basename "${dir}")
  while IFS=: read -r file line text; do
    to=$(sed -E 's/.*import[[:space:]]+(all[[:space:]]+)?Telos\.Solver\.Theory\.([A-Za-z]+)\..*/\2/' <<<"${text}")
    [ "${to}" = "${from}" ] || [ "${to}" = Uf ] && continue
    case "${theory_imports_ok}" in *" ${from}:${to} "*|*" ${from}:${to}"$'\n'*) continue ;; esac
    echo "error: ${file}:${line}: ${text}: the theory ${from} imports the theory ${to} (allow it in check/hygiene.sh, or move what is shared)" >&2
    status=1
  done < <(grep -rnHE '^[[:space:]]*(public[[:space:]]+)?import[[:space:]]+(all[[:space:]]+)?Telos\.Solver\.Theory\.[A-Za-z]+\.' "${dir}" || true)
done

# Namespaces follow folders, as cvc5's do (`theory::strings`): a module of
# Telos/Solver/Theory/<theory>/ is in Telos.Solver.<theory> (or below it), and
# one of Telos/Solver/Prop/Minisat/ in Telos.Solver.Minisat. (`Theory` and
# `Prop` are not in the names: `Theory` is a type of Telos.Solver, and `Prop` a
# keyword.) The modules below extend a namespace that all the theories share:
# the equality proofs (`EqProof`), the linear certificates the SAT proofs use
# (`LinCert`), and the model (`Model`).
namespace_ok=" Telos/Solver/Theory/Uf/EqProof.lean Telos/Solver/Theory/Uf/EqProofCpc.lean
  Telos/Solver/Theory/Arith/Linear/LinCert.lean Telos/Solver/Theory/Quantifiers/FiniteModel.lean "
while IFS= read -r -d '' f; do
  case "${namespace_ok}" in *" ${f} "*|*" ${f}"$'\n'*) continue ;; esac
  case "${f}" in
    Telos/Solver/Theory/*/*) want="Telos.Solver.$(cut -d/ -f4 <<<"${f}")" ;;
    Telos/Solver/Prop/Minisat/*) want="Telos.Solver.Minisat" ;;
    *) continue ;;
  esac
  ns=$(grep -m1 -oE '^namespace [A-Za-z_.]+' "${f}" | cut -d' ' -f2 || true)
  [ -z "${ns}" ] && continue
  case "${ns}" in "${want}"|"${want}".*) ;; *)
    echo "error: ${f}: in namespace ${ns}, not ${want} as its folder" >&2
    status=1 ;;
  esac
done < <(find Telos/Solver -name '*.lean' -print0)

[ "${status}" -eq 0 ] && echo "Hygiene check passed (${#files[@]} Lean files)."
exit "${status}"
