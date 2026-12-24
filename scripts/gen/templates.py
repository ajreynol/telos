#!/usr/bin/env python3
"""Generate the template rules (`TRule`) from the rule specs.

A template rule is a RARE rule whose two sides, and those of its premises, are
patterns of fixed-arity applications over its arguments (`Telos/Core/Template.lean`). This
reads the specs of `Telos/Rewriter/Rules/Generated.lean` (written by
`scripts/gen/rules.py`), and writes

- `Telos/Core/Template/Rules.lean` records the rules, their patterns, the
  argument types a rule needs and the operands that determine typed list
  terminators.
- `Telos/Core/Template/RuleIds.lean` maps between template and CPC rule identifiers.
- `verification/TelosProofs/Core/Template/Rules.lean`: for each rule, that its
  step meets Logos's translation side condition and that its program builds the
  equation of the two patterns.

The rules in `EXCLUDE` are left out: their programs are not the patterns (for
example, a nil computed by `eo::nil`), or their side condition is not the
default one.

    scripts/gen/templates.py            # write the three files
    scripts/gen/templates.py --check    # fail if they are not up to date
"""

import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SPECS = ROOT / "Telos/Rewriter/Rules/Generated.lean"
CORE = ROOT / "Telos/Core/Template/Rules.lean"
IDS = ROOT / "Telos/Core/Template/RuleIds.lean"
PROOF = ROOT / "verification/TelosProofs/Core/Template/Rules.lean"
CHECKS = ROOT / ".lake/packages/Cpc/Cpc/CmdTranslation.lean"

# Rules whose generated proof does not go through.
EXCLUDE: set[str] = {
    # The typed-list nil of distinct depends on the first operand's type.
    "distinct-binary-elim",
}

# The kinds whose CPC nil depends on the type of the first element.
TYPED_NIL = {"ADD", "MULT", "STRING_CONCAT"}

# The translation of the type argument `(Seq Char)`.
TY_SIMPS = (", strTy, __eo_translatable_type, __eo_to_smt_type, __smtx_type_wf, __smtx_typeof_guard, "
            "__smtx_type_wf_component, __smtx_type_wf_rec, __smtx_inhabited_type, SmtEval.native_ite, "
            "native_Teq")

ARG_TYPES = {"some .integer", "some .real", "some .boolean", "some .string"}


def camel(name: str) -> str:
    parts = re.split(r"[-_]", name)
    return parts[0] + "".join(p[:1].upper() + p[1:] for p in parts[1:])


def field(block: str, key: str) -> str | None:
    """The text of `key := …` in a spec, up to the next top-level comma."""
    m = re.search(rf"\b{key} := ", block)
    if not m:
        return None
    return expression(block, m.end())


def expression(block: str, i: int) -> str:
    """Read a single expression, including any nested argument lists."""
    depth, out = 0, []
    while i < len(block):
        c = block[i]
        if c in "([{":
            depth += 1
        elif c in ")]}":
            if depth == 0:
                break
            depth -= 1
        elif c == "," and depth == 0:
            break
        out.append(c)
        i += 1
    return "".join(out).strip()


def bv_heads(lhs: str, rhs: str) -> list[str]:
    """Collect each distinct operand whose width determines a CPC terminator.

    In bv-smod-eliminate the two additions start with the negated remainder
    and the remainder itself. The two widths are checked independently.
    """
    ops = r"\.app \.(?:BITVECTOR_(?:ADD|MULT|XOR|OR|AND)|DISTINCT) \["
    return list(dict.fromkeys(expression(p, m.end()) for p in (lhs, rhs) for m in re.finditer(ops, p)))


def string_heads(patterns: list[str], arg_tys: list[str]) -> list[tuple[str, str]]:
    """Find polymorphic concatenations and sums starting with a string operation.

    CPC chooses the empty sequence from the first operand. A length or
    index at the start of a sum fixes the zero terminator in its premises.
    """
    heads = []
    for p in patterns:
        for m in re.finditer(r"\.app \.(STRING_CONCAT|ADD) \[", p):
            first = expression(p, m.end())
            if m[1] == "STRING_CONCAT":
                v = re.fullmatch(r"\.var (\d+)", first)
                if v and arg_tys and arg_tys[int(v[1])] == "some .string":
                    continue
            elif not first.startswith((".app .STRING_INDEXOF ", ".app .STRING_LENGTH ")):
                continue
            heads.append((m[1], first))
    return list(dict.fromkeys(heads))


def list_mem(i: int) -> str:
    """Proof that the operand at index i belongs to the generated list."""
    proof = "List.Mem.head _"
    for _ in range(i):
        proof = f"List.Mem.tail _ ({proof})"
    return proof


def split_top(s: str) -> list[str]:
    """The comma-separated items of a list's contents."""
    items, depth, cur = [], 0, []
    for c in s:
        if c in "([{":
            depth += 1
        elif c in ")]}":
            depth -= 1
        if c == "," and depth == 0:
            items.append("".join(cur).strip())
            cur = []
        else:
            cur.append(c)
    if "".join(cur).strip():
        items.append("".join(cur).strip())
    return items


def specs():
    src = SPECS.read_text()
    for m in re.finditer(r'\{ name := "([^"]+)".*?varTypes := \[[^\]]*\] \}', src, re.S):
        yield m.group(1), m.group(0)


def premise_sides(item: str) -> tuple[str, str]:
    """The sides of a premise's formula `(= a b)`, as the rule writes it."""
    body = item.strip()[1:-1]
    e, v = field(body, "expr"), field(body, "value")
    other = field(body, "other")
    if other is not None and other.startswith("some "):
        o = other[len("some "):]
        return e, (o[1:-1] if o.startswith("(") and o.endswith(")") else o)
    return (v, e) if field(body, "symm") == "true" else (e, v)


def candidate(name: str, b: str):
    # CPC represents (@bv v w) as ((_ int_to_bv w) v). In sign-extension
    # premises the value is the position of the operand's sign bit.
    atom = r"\((\.const \(\.integer \(-?\d+\)\)|\.var \d+)\)"
    b = re.sub(r"\.bvLit " + atom + " " + atom, r".indexed .INT_TO_BITVECTOR [\2] [\1]", b)
    sign_bit = r"\((\.app \.SUB \[\.app \.BITVECTOR_SIZE \[\.var \d+\], \.const \(\.integer \(1\)\)\])\)"
    b = re.sub(r"\.bvLit " + sign_bit + " " + atom, r".indexed .INT_TO_BITVECTOR [\2] [\1]", b)
    b = b.replace(".app .BITVECTOR_CONCAT ", ".bvConcat ")
    type_args = field(b, "typeArgs")
    type_args = [tuple(map(int, re.findall(r"\d+", t))) for t in split_top(type_args[1:-1])] if type_args else []
    prems = [premise_sides(i) for i in split_top(field(b, "premises")[1:-1])]
    # A rule with type arguments `(Seq @T)` is taken for strings: the type
    # argument is `(Seq Char)` and the right-hand side is the one for strings.
    rhs = field(b, "strRhs" if type_args else "rhs")
    if rhs is None or not rhs.startswith("some "):
        return None
    lhs = field(b, "lhs")
    allp = lhs + rhs + "".join(a + b for a, b in prems)
    if re.search(r"listVar|\.elim|bvLit", allp):
        return None
    rhs = rhs[len("some "):]
    if rhs.startswith("(") and rhs.endswith(")"):
        rhs = rhs[1:-1]
    args = [int(a) for a in split_top(field(b, "args")[1:-1])]
    pos = {v: i for i, v in enumerate(args)}
    used = {int(v) for v in re.findall(r"\.var (\d+)", allp)}
    if not used <= set(pos):
        return None
    remap = lambda p: re.sub(r"\.var (\d+)", lambda m: f".var {pos[int(m.group(1))]}", p)
    tys = split_top(field(b, "varTypes")[1:-1])
    if any(i not in pos for _, i in type_args):
        return None
    owners = {pos[i] for _, i in type_args}
    arg_tys = []
    if name.startswith("bv-ite-merge-"):
        # CPC writes the bvand terminator as the one-bit literal #b1.
        arg_tys = ["some (.bitVector 1)", "some (.bitVector 1)"]
    elif owners or set(re.findall(r"\.app \.(\w+)", allp)) & TYPED_NIL:
        arg_tys = ["some .string" if j in owners else
                   t if t in ARG_TYPES else "none"
                   for j, t in enumerate(tys[v] for v in args)]
        if all(t == "none" for t in arg_tys):
            arg_tys = []
    rule = field(b, "rule")[1:]
    lhs, rhs = remap(lhs), remap(rhs)
    prems = [(remap(a), remap(b)) for a, b in prems]
    return dict(name=name, ctor=camel(name), rule=rule, arity=len(args),
                lhs=lhs, rhs=rhs, tys=arg_tys, heads=[] if name.startswith("bv-ite-merge-") else bv_heads(lhs, rhs),
                indexed=".indexed " in allp, add_one=".app .ADD [.const (.integer (1))," in allp,
                str_heads=string_heads([lhs, rhs, *(p for pair in prems for p in pair)], arg_tys),
                prems=prems, ty_args=[p for p, _ in type_args])


def masks() -> dict[str, list[str]]:
    """What Logos's generated translation check (`__eo_translatable_rule_args`)
    asks of each argument, by rule: `term`, `wfElem`, `wfTerm`, `list` or `type`,
    for the rules that ask more than a translation of every argument."""
    kinds = {"term": "term", "wf_elem": "wfElem", "wf_term": "wfTerm", "list": "list", "type": "type"}
    src = CHECKS.read_text()
    out = {}
    for m in re.finditer(r"^  \| CRule\.(\w+), \(CArgList\.cons .*?=> (.*)$", src, re.M):
        ks = sorted((int(i), kinds[k]) for k, i in re.findall(r"__eo_translatable_(\w+) a(\d+)", m.group(2)))
        out[m.group(1)] = [k for _, k in ks]
    return out


def main():
    ms = masks()
    rules = []
    for n, b in specs():
        if n in EXCLUDE or not (r := candidate(n, b)):
            continue
        mask = ms.get(r["rule"])
        if mask is not None:
            if len(mask) != r["arity"] + len(r["ty_args"]) or any(mask[p] != "type" for p in r["ty_args"]):
                continue
            mask = [k for j, k in enumerate(mask) if j not in r["ty_args"]]
            if set(mask) - {"term", "wfElem"}:
                continue
        elif r["ty_args"]:
            continue
        r["wf"] = [k == "wfElem" for k in mask] if mask else []
        rules.append(r)
    hdr = "-- Generated by scripts/gen/templates.py from Telos/Rewriter/Rules/Generated.lean; do not edit.\n"
    core = [hdr, "import Telos.Core.Template.Pattern\n\n",
            "/-! The template rules (`Telos/Core/Template.lean`). -/\n\n",
            "namespace Telos\n\n",
            "/-- The template rules telos takes statically. -/\n",
            "inductive TRule where\n"]
    core += [f"  | {r['ctor']}\n" for r in rules]
    core += ["  deriving DecidableEq, Repr\n\nnamespace TRule\n\n"]
    ids = [hdr, "import Telos.Core.RuleNames\nimport Telos.Core.Template.Rules\n\n",
           "namespace Telos.TRule\n\n",
           "/-- The CPC rule. -/\ndef rule : TRule → RuleId\n"]
    ids += [f"  | .{r['ctor']} => .{r['rule']}\n" for r in rules]
    ids += ["\n/-- The template rule of a CPC rule, if it is one. -/\ndef ofRule : RuleId → Option TRule\n"]
    ids += [f"  | .{r['rule']} => some .{r['ctor']}\n" for r in rules]
    ids += ["  | _ => none\n\nend Telos.TRule\n"]
    core += ["/-- The number of arguments. -/\ndef arity : TRule → Nat\n"]
    core += [f"  | .{r['ctor']} => {r['arity']}\n" for r in rules]
    core += ["\n/-- The left-hand side. -/\ndef lhsPat : TRule → TPat\n"]
    core += [f"  | .{r['ctor']} => {r['lhs']}\n" for r in rules]
    core += ["\n/-- The right-hand side. -/\ndef rhsPat : TRule → TPat\n"]
    core += [f"  | .{r['ctor']} => {r['rhs']}\n" for r in rules]
    core += ["\n/-- First operands whose bit-vector types determine CPC list terminators. -/\n",
             "def bvHeads : TRule → List TPat\n"]
    core += [f"  | .{r['ctor']} => [{', '.join(r['heads'])}]\n" for r in rules if r["heads"]]
    core += ["  | _ => []\n"]
    core += ["\n/-- First operands that determine terminators in string rules. -/\n",
             "def strHeads : TRule → List (Kind × TPat)\n"]
    for r in rules:
        if r["str_heads"]:
            heads = ", ".join(f"(.{k}, {p})" for k, p in r["str_heads"])
            core.append(f"  | .{r['ctor']} => [{heads}]\n")
    core += ["  | _ => []\n"]
    core += ["\n/-- The argument sorts required by the rule (`tysOk`). -/\n",
             "def argTys : TRule → List (Option TypeNode)\n"]
    core += [f"  | .{r['ctor']} => [{', '.join(r['tys'])}]\n" for r in rules if r["tys"]]
    core += ["  | _ => []\n\n/-- Insert the supplied string sort at the rule’s type argument positions. -/\n",
             "def tyArgsWith {α : Type} (strTy : α) : TRule → List (Nat × α)\n"]
    core += [f"  | .{r['ctor']} => [{', '.join(f'({p}, strTy)' for p in r['ty_args'])}]\n"
             for r in rules if r["ty_args"]]
    core += ["  | _ => []\n\n/-- The premises `(= a b)`, in order. -/\n",
             "def premPats : TRule → List (TPat × TPat)\n"]
    core += [f"  | .{r['ctor']} => [{', '.join(f'({a}, {b})' for a, b in r['prems'])}]\n"
             for r in rules if r["prems"]]
    core += ["  | _ => []\n\n/-- The arguments Logos's side condition asks to be well typed as elements\n",
             "(`wfOk`). -/\ndef wfArgs : TRule → List Bool\n"]
    core += [f"  | .{r['ctor']} => [{', '.join('true' if w else 'false' for w in r['wf'])}]\n"
             for r in rules if r["wf"]]
    core += ["  | _ => []\n\nend TRule\n\nend Telos\n"]

    simps = ("TRule.lhsPat, TRule.rhsPat, TRule.argTys, TPat.term, TPat.termList, Kind.eoShape, "
             "AppShape.toEo, Arity.accepts, eoApp2, eoRightAssocNil, Nil.eval, typedNil, typedNilOfType, "
             "Const.toEo, TysOkT, SmtEval.native_mk_rational, TRule.premTerms, TRule.premPats, __eo_requires, "
             "__eo_eq, __eo_and, native_teq, SmtEval.native_and, SmtEval.native_ite, SmtEval.native_not, provenState, "
             "__eo_state_proven_nth, __eo_StateObj_proven, SmtEval.native_zplus, SmtEval.native_zneg, "
             "TRule.tyArgs, insertAt, strTy, __seq_empty")
    pf = [hdr, "import TelosProofs.Core.LogosFacts\nimport TelosProofs.Core.Node.CheckedSort\nimport TelosProofs.Core.Template.Pattern\n\n",
          "/-! Each template rule's step is its patterns' equation (`TRule.prog_eq`). -/\n\n",
          "open Eo Smtm\n\nset_option linter.unusedSimpArgs false\n\nnamespace Telos\n\n",
          """/-- `tysOk` for the argument terms. -/
def TysOkT : List (Option TypeNode) → List Term → Prop
  | some T :: ts, x :: xs => __smtx_typeof (__eo_to_smt x) = T.asTy ∧ TysOkT ts xs
  | none :: ts, _ :: xs => TysOkT ts xs
  | _, _ => True

/-- `wfOk` for the argument terms. -/
def WfOkT : List Bool → List Term → Prop
  | true :: ws, x :: xs => __smtx_type_wf_component (__smtx_typeof (__eo_to_smt x)) = true ∧ WfOkT ws xs
  | false :: ws, _ :: xs => WfOkT ws xs
  | _, _ => True

end Telos

namespace Telos.TRule
attribute [local simp] TRule.tyArgsWith

""",
          """/-- The terminators computed by CPC for each marked operand. -/
def BvHeadOkT (r : TRule) (xs : List Term) : Prop :=
  ∀ p ∈ r.bvHeads, ∃ w : Nat,
    __smtx_typeof (__eo_to_smt (p.term xs)) = .BitVec w ∧
    __eo_nil (.UOp ._at__at_TypedList_cons) (__eo_typeof (p.term xs)) =
      .Apply (.UOp ._at__at_TypedList_nil) (TypeNode.eoOfSmt (.BitVec w)) ∧
    __eo_nil (.UOp .bvmul) (__eo_typeof (p.term xs)) = .Binary w (1 % (2 : Int) ^ w) ∧
    __eo_nil (.UOp .bvadd) (__eo_typeof (p.term xs)) = .Binary w 0 ∧
    __eo_nil (.UOp .bvxor) (__eo_typeof (p.term xs)) = .Binary w 0 ∧
    __eo_nil (.UOp .bvor) (__eo_typeof (p.term xs)) = .Binary w 0 ∧
    __eo_nil (.UOp .bvand) (__eo_typeof (p.term xs)) = .Binary w (2 ^ w - 1)

/-- The terminators of polymorphic concatenations and integer sums. -/
def StrHeadOkT (k : Kind) (x : Term) : Prop :=
  match k with
  | .STRING_CONCAT =>
    __eo_nil (.UOp .str_concat) (__eo_typeof x) = typedNil .str_concat x ∧
    typedNil .str_concat x ≠ .Stuck
  | .ADD => __smtx_typeof (__eo_to_smt x) = .Int
  | _ => False

def StrHeadsOkT (r : TRule) (xs : List Term) : Prop :=
  ∀ h ∈ r.strHeads, StrHeadOkT h.1 (h.2.term xs)

"""]
    for r in rules:
        k = r["arity"]
        xs = [f"x{i}" for i in range(k)]
        lst = "[" + ", ".join(xs) + "]"
        head = f"\n    (hb : TRule.{r['ctor']}.BvHeadOkT xs)" if r["heads"] else ""
        if r["str_heads"]:
            head += f"\n    (hc : TRule.{r['ctor']}.StrHeadsOkT xs)"
        if r["name"] in {"bv-extract-mult-leading-bit", "bv-smod-eliminate"}:
            pf.append("set_option maxRecDepth 4096 in\n")
        pf.append(f"""theorem prog_eq_{r['ctor']} (xs : List Term) (hl : xs.length = {k})
    (hs : ∀ x ∈ xs, x ≠ .Stuck) (ht : TysOkT TRule.{r['ctor']}.argTys xs)
    (hw : WfOkT TRule.{r['ctor']}.wfArgs xs) (hT : ∀ x ∈ xs, eoHasSmtTranslation x){head} :
    cmdTranslationOk (.step .{r['rule']} (argListT (insertAt TRule.{r['ctor']}.tyArgs xs)) (idxList {len(r['prems'])})) ∧
      __eo_cmd_step_proven (provenState (TRule.{r['ctor']}.premTerms xs)) .{r['rule']}
        (argListT (insertAt TRule.{r['ctor']}.tyArgs xs))
        (idxList {len(r['prems'])}) =
        eoApp2 UserOp.eq (TRule.{r['ctor']}.lhsPat.term xs) (TRule.{r['ctor']}.rhsPat.term xs) := by
  match xs, hl with
  | {lst}, _ =>
""")
        if not xs and not r["prems"]:
            # The command already contains the closed equation. There
            # are no argument or premise cases to split.
            pf.append("    exact ⟨by decide, rfl⟩\n\n")
            continue
        for x in xs:
            pf.append(f"    have h{x} := hs {x} (by simp)\n    have t{x} := hT {x} (by simp)\n")
        if r["tys"]:
            pf.append("    simp only [TRule.argTys, TysOkT, TypeNode.asTy] at ht\n")
        if r["wf"] or r["ty_args"]:
            pf.append("    simp only [TRule.wfArgs, WfOkT] at hw\n")
            pf.append("    refine ⟨by simp_all [cmdTranslationOk, native_and_eq_true, eoHasSmtTranslation, "
                      f"argListT, TRule.tyArgs, insertAt{TY_SIMPS if r['ty_args'] else ''}], ?_⟩\n")
        else:
            pf.append(f"    refine ⟨cmdTranslationOk_of_args {('⟨' + ', '.join('t' + x for x in xs) + ', trivial⟩') if xs else 'trivial'}"
                      f", ?_⟩\n")
        call = list(xs)
        for p in r["ty_args"]:
            call.insert(p, "strTy")
        pf.append(f"    show __eo_prog_{r['rule']} {' '.join(call + ['(Proof.pf _)'] * len(r['prems']))} = _\n")
        ty = ", eq_comm (a := Term.UOp UserOp.Char), __eo_mk_apply" if r["ty_args"] else ""
        if r["indexed"]:
            ty += ", TPat.indexedShape"
        if r["heads"]:
            ty += ", __eo_mk_apply, eoApp1"
            for i, p in enumerate(r["heads"]):
                names = ", ".join(f"{h}{i}" for h in ("w", "hwidth", "hlist", "hmul", "hadd", "hxor", "hor", "hand"))
                mem = list_mem(i)
                pf.append(f"    obtain ⟨{names}⟩ := hb ({p}) ({mem})\n")
            pf.append("    clear hb\n")
        if r["str_heads"]:
            for i, (kind, p) in enumerate(r["str_heads"]):
                mem = list_mem(i)
                pf.append(f"    have hc{i} := hc (.{kind}, {p}) ({mem})\n")
                pf.append(f"    simp only [StrHeadOkT] at hc{i}\n")
            pf.append("    clear hc\n")
        if r["name"] in {"str-in-re-from-int-dig-range", "str-in-re-from-int-nemp-dig-range"}:
            # The program writes the endpoints as string literals.
            pf.append('    have hZero : SmtEval.native_string_lit "0" = [48] := by rfl\n')
            pf.append('    have hNine : SmtEval.native_string_lit "9" = [57] := by rfl\n')
        if r["add_one"]:
            # The integer nil in (+ 1 e) is determined by the first summand.
            pf.append("    have hOne : __smtx_typeof (__eo_to_smt (.Numeral 1)) = .Int := by rfl\n")
        if r["name"] == "str-replace-strip-char-post":
            # CPC uses the empty string for the concatenation headed by str.replace.
            pf.append("""    have hrep : __smtx_typeof (__eo_to_smt
        (.Apply (.Apply (.Apply (.UOp .str_replace) x0) x2) x3)) = .Seq .Char := by
      change __smtx_typeof_seq_op_3 (__smtx_typeof (__eo_to_smt x0))
        (__smtx_typeof (__eo_to_smt x2)) (__smtx_typeof (__eo_to_smt x3)) = _
      rw [ht.1, ht.2.2.1, ht.2.2.2.1]
      rfl
""")
        if r["name"] == "arith-int-geq-tighten":
            # The nil of (+ (to_int c) 1) depends on the type of (to_int c).
            pf.append("""    have hi : __smtx_typeof (__eo_to_smt (.Apply (.UOp .to_int) x1)) = .Int := by
      have hc : __smtx_typeof (__eo_to_smt x1) = .Real := ht.2.1
      simp [__eo_to_smt, __smtx_typeof, hc, SmtEval.native_ite, native_Teq]
""")
        if r["name"] in {"bv-ite-merge-then-else", "bv-ite-merge-else-else"}:
            pf.append("""    have hi : __smtx_typeof (__eo_to_smt (.Apply (.UOp .bvnot) x0)) = .BitVec 1 := by
      change __smtx_typeof_bv_op_1 (__smtx_typeof (__eo_to_smt x0)) = _
      rw [show __smtx_typeof (__eo_to_smt x0) = .BitVec 1 from ht.1]
      rfl
""")
        string_premises = r["name"].startswith(("str-", "re-")) and not r["ty_args"]
        if r["name"] == "bv-extract-mult-leading-bit":
            # The sum of the two leading-zero counts has an ITE as its
            # first operand. Establish its integer type before reducing
            # the typed nil. Split the program only after all seven
            # premises have their final shape.
            pf.append("""    have hTwo : __smtx_typeof (__eo_to_smt (.Numeral 2)) = .Int := by rfl
    have h2 : __smtx_typeof (__eo_to_smt x2) = .Int := ht.2.2.1
    have h3 : __smtx_typeof (__eo_to_smt x3) = .Int := ht.2.2.2.1
    have hi : __smtx_typeof (__eo_to_smt
        (.Apply (.Apply (.Apply (.UOp .ite) (.Apply (.Apply (.UOp .eq) x2) (.Numeral 0))) x3)
          (.Apply (.Apply (.UOp .neg) x3) (.Apply (.Apply (.UOp .plus) (.Numeral 1))
            (.Apply (.Apply (.UOp .plus) (.Apply (.UOp .int_log2) x2)) (.Numeral 0)))))) = .Int := by
      change __smtx_typeof_ite (__smtx_typeof_eq (__smtx_typeof (__eo_to_smt x2)) .Int)
        (__smtx_typeof (__eo_to_smt x3))
        (__smtx_typeof_arith_overload_op_2 (__smtx_typeof (__eo_to_smt x3))
          (__smtx_typeof_arith_overload_op_2 .Int (__smtx_typeof_arith_overload_op_2
            (SmtEval.native_ite (native_Teq (__smtx_typeof (__eo_to_smt x2)) .Int) SmtType.Int SmtType.None)
            .Int))) = .Int
      rw [h2, h3]
      rfl
""")
            terms = simps.replace(", typedNilOfType", "")
            pf.append(f"""    simp [{terms}, TPat.indexedShape, __eo_mk_apply, eoApp1] at hwidth0 hmul0 ⊢
    simp only [hOne, hTwo, h3, hi, hwidth0, typedNilOfType]
    clear hs ht hw hT hlist0 hadd0 hxor0 hor0 hand0 hwidth0 hOne hTwo h2 h3 hi tx0 tx1 tx2 tx3 tx4 tx5 tx6 tx7 tx8
    unfold __eo_prog_bv_extract_mult_leading_bit
    split <;> try contradiction
    · subst_vars
      simp only [Proof.pf.injEq, Term.Apply.injEq, true_and, and_true, and_self] at *
      casesm* _ ∧ _
      subst_vars
      simp [*, __eo_and, __eo_eq, native_teq, __eo_requires, SmtEval.native_ite, SmtEval.native_and,
        SmtEval.native_not, __eo_mk_apply]
    · subst_vars
      rename_i h
      exfalso
      apply h <;> rfl

""")
        elif (r["prems"] and (r["indexed"] or string_premises)) or r["name"] in {
            "arith-int-eq-conflict", "arith-int-geq-tighten"
        }:
            # Put the nested premise terms in constructor form before the
            # program matches them.
            extra = ", TPat.indexedShape" if r["indexed"] else ""
            if r["heads"] or r["str_heads"]:
                extra += ", __eo_mk_apply, eoApp1"
            pf.append(f"    simp_all [{simps}{extra}, __eo_prog_{r['rule']}]\n\n")
        else:
            pf.append(f"    unfold __eo_prog_{r['rule']}\n")
            pf.append(f"    split <;> simp_all [{simps}{ty}]\n\n")
    pf.append("""/-- **A template rule's step is the equation of its patterns**, for arguments
that are not stuck, have SMT translations, and have the types `argTys` asks. -/
theorem prog_eq (r : TRule) (xs : List Term) (hl : xs.length = r.arity)
    (hs : ∀ x ∈ xs, x ≠ .Stuck) (ht : TysOkT r.argTys xs) (hw : WfOkT r.wfArgs xs)
    (hT : ∀ x ∈ xs, eoHasSmtTranslation x) (hb : r.BvHeadOkT xs) (hc : r.StrHeadsOkT xs) :
    cmdTranslationOk (.step r.rule.toCpc (argListT (insertAt r.tyArgs xs)) (idxList r.premPats.length)) ∧
      __eo_cmd_step_proven (provenState (r.premTerms xs)) r.rule.toCpc (argListT (insertAt r.tyArgs xs))
        (idxList r.premPats.length) =
        eoApp2 UserOp.eq (r.lhsPat.term xs) (r.rhsPat.term xs) :=
  match r with
""")
    pf += [f"  | .{r['ctor']} => prog_eq_{r['ctor']} xs hl hs ht hw hT"
           + (" hb" if r["heads"] else "") + (" hc" if r["str_heads"] else "") + "\n" for r in rules]
    pf.append("\nend Telos.TRule\n")
    out = {CORE: "".join(core), IDS: "".join(ids), PROOF: "".join(pf)}
    if "--check" in sys.argv[1:]:
        stale = [str(p.relative_to(ROOT)) for p, t in out.items() if not p.exists() or p.read_text() != t]
        if stale:
            sys.exit("out of date (run scripts/gen/templates.py): " + ", ".join(stale))
        print(f"{len(rules)} template rules, up to date")
        return
    for p, t in out.items():
        p.write_text(t)
    print(f"{len(rules)} template rules")


if __name__ == "__main__":
    main()
