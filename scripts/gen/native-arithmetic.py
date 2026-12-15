#!/usr/bin/env python3
"""Generate executable CPC programs for arithmetic, evaluation, typing, strings, and clauses.

The checker programs and their helpers have local definitions so that
Lean can compile them with short-circuiting conditionals and Telos's shared
term equality. The corresponding Lean modules prove equality to the reference
programs.
"""

import re
import sys
from pathlib import Path


ROOT = Path(__file__).resolve().parents[2]
CPC = ROOT / ".lake/packages/Cpc/Cpc"
OUT = ROOT / "Telos/Core/Native/ArithmeticGen.lean"
STRINGS_OUT = ROOT / "Telos/Core/Native/StringsGen.lean"
BV_OUT = ROOT / "Telos/Core/Native/BvRules.lean"
ORDER_OUT = ROOT / "Telos/Core/Native/TermOrderGen.lean"
SMT_OUT = ROOT / "Telos/Core/Native/SmtGen.lean"
EVAL_OUT = ROOT / "Telos/Core/Native/EvalGen.lean"
SPECS = ROOT / "Telos/Rewriter/Rules/Generated.lean"
CHECK_TYPE = ROOT / "Telos/Core/Check/CheckType.lean"
ROOT_DEFINITIONS = {
    "__eo_prog_arith_poly_norm", "__eo_prog_arith_poly_norm_rel",
    "__eo_prog_arith_string_pred_safe_approx",
    "__eo_concat", "__eo_extract", "__eo_len",
    # The operators the evaluator (`Native/Eval.lean`) computes with.
    "__eo_to_z", "__eo_is_z", "__eo_pow", "__eo_log", "__bv_bitwidth", "__eo_to_bin",
    "__eo_gt", "__eo_zdiv", "__eo_zmod", "__eo_is_bin", "__eo_is_str", "__eo_is_bool",
    "__eo_xor",
    # The checks that `Check/Closed.lean`, `Check/BvPolyNorm.lean` and
    # `Native/Quantifiers.lean` compute on shared terms.
    "__eo_is_closed", "__get_bv_poly_norm_rec", "__poly_mod_coeffs",
    "__eo_prog_quant_miniscope_or", "__eo_prog_quant_unused_vars",
}


def typing_rules() -> set[str]:
    """The typing rules that `CheckType.lean` applies to the cached types of
    the arguments: copies, so that the checker's typing runs no Logos code."""
    return set(re.findall(r"\b(__eo_typeof_\w+)", CHECK_TYPE.read_text()))


STRING_AND_CLAUSE_RULES = {
    "__eo_prog_resolution",
    "__eo_prog_factoring",
    "__eo_prog_str_ctn_multiset_subset",
    "__eo_prog_str_indexof_contains_concat_pre",
    "__eo_prog_str_overlap_endpoints_ctn",
    "__eo_prog_str_overlap_endpoints_replace",
    "__eo_prog_str_overlap_split_ctn",
    "__eo_prog_str_substr_len_include",
    "__eo_prog_aci_norm",
    # Regular expressions and sequence evaluation: Logos's programs compare
    # with `eo::eq` as on trees and evaluate both branches of each `eo::ite`
    # (`$str_re_consume_rec` recurses three times per `re.*`). The strings
    # rewriter computes their results with these copies too.
    "__eo_prog_str_in_re_consume",
    "__eo_prog_str_in_re_concat_star_char",
    "__eo_prog_seq_eval_op",
    "__str_re_consume",
    "__seq_eval",
    "__str_fixed_len_re",
    # The core rules of the strings solver, which its proofs (`InferProofCons`)
    # check one step at a time: on the terms of a long run their arguments
    # share large subterms (nested skolems, regular expressions).
    "__eo_prog_string_length_pos",
    "__eo_prog_string_length_non_empty",
    "__eo_prog_concat_eq",
    "__eo_prog_concat_unify",
    "__eo_prog_concat_csplit",
    "__eo_prog_concat_split",
    "__eo_prog_concat_lprop",
    "__eo_prog_concat_cprop",
    "__eo_prog_string_decompose",
    "__eo_prog_string_code_inj",
    "__eo_prog_string_seq_unit_inj",
    "__eo_prog_re_inter",
    "__eo_prog_re_unfold_pos",
    "__eo_prog_re_unfold_neg_concat_fixed",
    "__eo_prog_re_unfold_neg",
    "__eo_prog_string_ext",
    "__str_reduction_pred",
    "__eo_prog_string_eager_reduction",
    "__eo_prog_str_in_re_eval",
    "__eo_prog_re_loop_elim",
    "__eo_prog_re_eq_elim",
    "__eo_prog_re_inter_inclusion",
    "__eo_prog_re_union_inclusion",
    # Bit-vector rules computed by programs, and the slicing that the
    # bit-vector rewriter computes with.
    "__eo_prog_bv_bitwise_slicing",
    "__eo_prog_bv_repeat_elim",
    "__eo_prog_bv_smulo_elim",
    "__bv_mk_bitwise_slicing",
    # Rules that compare large shared terms in their `eo::requires` (checked
    # by Logos's equality, as trees), in the proofs of the equality engine,
    # arithmetic, datatypes and quantifiers.
    "__eo_prog_eq_resolve",
    "__eo_prog_and_intro",
    "__eo_prog_arith_sum_ub",
    "__eo_prog_instantiate",
    "__eo_prog_skolemize",
    "__eo_prog_dt_cons_eq",
    "__eo_prog_dt_collapse_selector",
    "__eo_prog_dt_inst",
    "__eo_prog_bv_sub_eliminate",
    "__eo_prog_bv_poly_norm_eq",
    # The type of a bit-vector argument gives the zero of `bvor` and `bvand`.
    "__eo_prog_absorb",
    # The right-hand side the bit-vector rewriter computes for `bvumulo`
    # (`Telos/Rewriter/Rules/Programs.lean`).
    "__eo_prog_bv_umulo_elim",
}


# Rules whose equation lemmas (generated with the default limits) are too large
# to elaborate: they keep Logos's programs.
BV_EXCLUDE = {
    "bv_and_concat_pullup2", "bv_or_concat_pullup2", "bv_xor_concat_pullup2",
    "bv_and_concat_pullup3", "bv_or_concat_pullup3", "bv_xor_concat_pullup3",
    "bv_extract_mult_leading_bit",
}


def bv_premise_rules() -> list[str]:
    """The bit-vector RARE rules with premises: their programs compare their
    arguments with the terms of the premises (`eo::eq`), which Logos's compiled
    equality does as on trees, and type them by `__eo_typeof`, without a cache."""
    specs = SPECS.read_text()
    out = []
    for m in re.finditer(r'\{ name := "[^"]+", rule := \.(bv_\w+),(.*?)varTypes', specs, re.S):
        if "premises := [" in m[2] and "premises := []" not in m[2] and m[1] not in BV_EXCLUDE:
            out.append("__eo_prog_" + m[1])
    return out


# The optimized type checker replaces __eo_typeof.
STRING_EXTERNAL = {"__eo_typeof"}

# An explicit decreasing measure for the recursive helpers where neither
# argument alone decreases in every call. The sum of sizes still decreases.
MEASURES = {
    "__poly_add": "a b => sizeOf a + sizeOf b",
    "__mvar_mul_mvar": "a b => sizeOf a + sizeOf b",
    "__str_arith_entail_simple_rec": "p => sizeOf p",
    "__eo_l_1___str_arith_entail_is_approx": "a b _ => 2 * (sizeOf a + sizeOf b)",
    "__str_arith_entail_is_approx": "a b _ => 2 * (sizeOf a + sizeOf b) + 1",
}


def definitions(text: str) -> dict[str, str]:
    """Each definition's text. A block between blank lines may hold several
    (the start of Logos's programs: `__eo_Numeral`, …, `__eo_prepend_if`)."""
    out = {}
    for block in re.split(r"\n[ \t]*\n", text):
        starts = [m for m in re.finditer(r"(?m)^(?:def|abbrev) (\w+)", block)]
        for m, after in zip(starts, starts[1:] + [None]):
            out[m[1]] = block[m.start():after.start() if after else len(block)].rstrip("\n")
    return out


def identifiers(text: str) -> set[str]:
    return set(re.findall(r"\b\w+\b", text))


def closure(roots: set[str], defs: dict[str, str]) -> set[str]:
    needed = set(roots)
    todo = list(roots)
    while todo:
        name = todo.pop()
        new = (identifiers(defs[name]) & defs.keys()) - needed
        needed.update(new)
        todo.extend(new)
    return needed


def sources() -> tuple[dict[str, str], dict[str, str]]:
    prefix, body = (CPC / "Logos.lean").read_text().split("\nmutual\n", 1)
    programs = definitions(body.split("\nend\n", 1)[0])
    prims = definitions((CPC / "SmtEval.lean").read_text()) | definitions(prefix)
    return programs, prims


def emit_programs(roots: set[str], programs: dict[str, str], prims: dict[str, str]) -> tuple[str, str]:
    used = closure(roots, programs)
    for name, measure in MEASURES.items():
        if name in used:
            programs[name] += f"\ntermination_by {measure}\ndecreasing_by\n  all_goals simp_wf\n  all_goals omega"
    rule_source = "\n\n".join(text for name, text in programs.items() if name in used)
    used_prims = closure(identifiers(rule_source) & prims.keys(), prims)
    prim_source = "\n\n".join(prims[name] for name in prims if name in used_prims)
    for head in ("def native_ite ", "abbrev __eo_ite "):
        prim_source = prim_source.replace(head, "@[macro_inline] def " + head.split()[1] + " ")
    return prim_source, rule_source


DAG_EQUALITY = """private def dagEq (a b : Term) : Bool := @decide (a = b) (Telos.Node.decTermEq a b)

@[csimp] private theorem nativeTeq_csimp : @Eo.native_teq = @dagEq := by
  funext a b
  rw [Eo.native_teq.eq_1]
  exact congrArg (fun inst => @decide (a = b) inst) (Subsingleton.elim _ _)"""


def render_order() -> str:
    """Logos's term order, before the programs: `TermOrder.lean` compiles
    `termCmp` to a comparison of shared terms (by `@[csimp]`), for the
    programs compiled after it."""
    order_source = (CPC / "LogosTermOrder.lean").read_text()
    order_source = order_source[order_source.index("@[expose] def natCmp"):order_source.index("\nend Eo")]
    order_source = order_source.replace("@[expose] ", "").strip()
    return f"""-- Generated by scripts/gen/native-arithmetic.py from the pinned Logos signature.
-- Do not edit. Regenerate with: python3 scripts/gen/native-arithmetic.py
import Cpc.Logos
import Telos.Core.LogosNative

open Eo SmtEval

set_option linter.unusedVariables false

namespace Telos.NativeArithmetic

{order_source}

end Telos.NativeArithmetic
"""


def render() -> str:
    programs, prims = sources()
    roots = ROOT_DEFINITIONS | (typing_rules() & programs.keys())
    prim_source, rule_source = emit_programs(roots, programs, prims)
    return f"""-- Generated by scripts/gen/native-arithmetic.py from the pinned Logos signature.
-- Do not edit. Regenerate with: python3 scripts/gen/native-arithmetic.py
import Cpc.Logos
import Telos.Core.RatFast
import Telos.Core.Node.TermEq
import Telos.Core.Native.TermOrder

open Eo SmtEval

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Telos.NativeArithmetic

{DAG_EQUALITY}

{prim_source}

mutual

{rule_source}

end

end Telos.NativeArithmetic
"""


def render_strings() -> str:
    programs, prims = sources()
    # Keep the result expression behind the guard in the executable programs.
    requires = programs.pop("__eo_requires")
    signature = "def __eo_requires : Term -> Term -> Term -> Term\n  | x1, x2, x3 =>"
    assert requires.startswith(signature)
    prims["__eo_requires"] = (
        "@[macro_inline] def __eo_requires (x1 x2 x3 : Term) : Term :="
        + requires[len(signature):]
    )
    prim_source, rule_source = emit_programs(
        STRING_AND_CLAUSE_RULES | set(bv_premise_rules()),
        {name: body for name, body in programs.items() if name not in STRING_EXTERNAL},
        prims,
    )
    return f"""-- Generated by scripts/gen/native-arithmetic.py from the pinned Logos signature.
-- Do not edit. Regenerate with: python3 scripts/gen/native-arithmetic.py
import Telos.Core.Check.CheckType
import Telos.Core.Node.TermEq

open Eo SmtEval

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Telos.NativeStrings

{DAG_EQUALITY}

def __eo_typeof (t : Term) : Term := (CheckType.inferType t).1

{prim_source}

mutual

{rule_source}

end

end Telos.NativeStrings
"""


# Logos's SMT functions that telos replaces by its own versions (`@[csimp]` in
# `Telos/Core/LogosNative.lean`): their copies are proven equal, not substituted.
SMT_OWN_CSIMP = {"__smtx_typeof_apply", "__smtx_typeof_eq"}


def sccs(names: list[str], deps: dict[str, set[str]]) -> list[list[str]]:
    """The strongly connected components, each after those it depends on."""
    sys.setrecursionlimit(10000)
    index, low, stack, on, out = {}, {}, [], set(), []

    def visit(v: str) -> None:
        index[v] = low[v] = len(index)
        stack.append(v)
        on.add(v)
        for w in sorted(deps[v]):
            if w not in index:
                visit(w)
                low[v] = min(low[v], low[w])
            elif w in on:
                low[v] = min(low[v], index[w])
        if low[v] == index[v]:
            comp = []
            while True:
                w = stack.pop()
                on.discard(w)
                comp.append(w)
                if w == v:
                    break
            out.append(sorted(comp))

    for v in names:
        if v not in index:
            visit(v)
    return out


def copy_lemmas(defs: dict[str, str], logos: dict[str, str], own_csimp: set[str]) -> str:
    """For each copied definition, `@[csimp] theorem f_same : @Logos.f = @f`,
    those of the functions each calls first, proven by `delta_copy`
    (`Telos/Core/CopyEq.lean`) from those lemmas. A function that telos
    replaces by its own version (`own_csimp`) gets the lemma only."""
    deps = {n: (identifiers(body) & defs.keys()) - {n} for n, body in defs.items()}
    lemmas = []
    for comp in sccs(list(defs), deps):
        outside = sorted(set().union(*(deps[n] for n in comp)) - set(comp))
        using = f" [{', '.join(f'{d}_same' for d in outside)}]" if outside else ""
        for n in comp:
            attr = "" if n in own_csimp else "@[csimp] "
            lemmas.append(f"{attr}theorem {n}_same : @{logos[n]} = @{n} := by\n"
                          f"  delta_copy {logos[n]} {n}{using}")
    return "\n\n".join(lemmas)


def render_smt() -> str:
    """Logos's SMT typing and translation (`SmtTyping.lean`, `SmtTranslate.lean`),
    copied, and an `@[csimp]` lemma for each (`copy_lemmas`): telos's compiled
    code that calls Logos's function runs the copy."""
    typing = (CPC / "SmtTyping.lean").read_text()
    typing = typing[typing.index("namespace Smtm\n") + len("namespace Smtm\n"):typing.rindex("end Smtm")]
    typing = typing.replace("\nopen SmtEval\n", "\n", 1).strip()
    translate = (CPC / "SmtTranslate.lean").read_text()
    marker = "set_option maxHeartbeats 10000000\n"
    translate = translate[translate.index(marker) + len(marker):].strip()
    typing_defs, translate_defs = definitions(typing), definitions(translate)
    defs = typing_defs | translate_defs
    logos = {n: f"Smtm.{n}" for n in typing_defs} | {n: f"_root_.{n}" for n in translate_defs}
    lemma_source = copy_lemmas(defs, logos, SMT_OWN_CSIMP)
    return f"""-- Generated by scripts/gen/native-arithmetic.py from the pinned Logos signature.
-- Do not edit. Regenerate with: python3 scripts/gen/native-arithmetic.py
import Cpc.SmtTranslate
import Telos.Core.LogosNative
import Telos.Core.CopyEq

/-!
Logos's SMT typing and translation (`Cpc/SmtTyping.lean`, `Cpc/SmtTranslate.lean`),
copied, and an `@[csimp]` lemma for each of Logos's functions: the code that
telos compiles after this module runs the copies.
-/

open SmtEval Eo Smtm

set_option linter.unusedVariables false
set_option maxHeartbeats 10000000

namespace Telos.NativeSmt

{typing}

{translate}

/-! ## Equal to Logos's -/

{lemma_source}

end Telos.NativeSmt
"""


# Logos's programs that `EvalGen.lean` copies with all they call: the type of
# a term and the evaluator, which `CheckType.lean` and `Native/Eval.lean` fall
# back on where they have no rule of their own.
EVAL_ROOTS = {"__eo_typeof", "__run_evaluate"}
# Logos's functions it calls but does not copy: telos compiles them its own way
# already (`@[csimp]`: `__eo_to_q` in `Native/Arithmetic.lean`, the string
# primitives in `Native/LogosStrings.lean`, `SmtEval`'s in `LogosNative.lean`).
EVAL_EXTERNAL = {"__eo_to_q", "native_str_len", "native_str_concat", "native_str_substr",
                 "native_str_indexof", "impl_native_str_indexof_rec"}


def render_eval() -> str:
    """Logos's `__eo_typeof` and `__run_evaluate`, with the programs and the
    primitives of `Cpc/Logos.lean` they call, copied, and an `@[csimp]` lemma
    for each (`copy_lemmas`)."""
    text = (CPC / "Logos.lean").read_text()
    prefix, body = text.split("\nmutual\n", 1)
    prefix = prefix[prefix.index("open SmtEval\n") + len("open SmtEval\n"):]
    programs = {n: b for n, b in definitions(body.split("\nend\n", 1)[0]).items()
                if n not in EVAL_EXTERNAL}
    prims = {n: b for n, b in definitions(prefix).items() if n not in EVAL_EXTERNAL}
    used = closure(EVAL_ROOTS, programs)
    rule_source = "\n\n".join(text for name, text in programs.items() if name in used)
    used_prims = closure(identifiers(rule_source) & prims.keys(), prims)
    prim_source = "\n\n".join(prims[name] for name in prims if name in used_prims)
    prim_source = prim_source.replace("abbrev __eo_ite ", "@[macro_inline] def __eo_ite ")
    defs = ({n: b for n, b in prims.items() if n in used_prims}
            | {n: b for n, b in programs.items() if n in used})
    lemma_source = copy_lemmas(defs, {n: f"Eo.{n}" for n in defs}, set())
    return f"""-- Generated by scripts/gen/native-arithmetic.py from the pinned Logos signature.
-- Do not edit. Regenerate with: python3 scripts/gen/native-arithmetic.py
import Cpc.Logos
import Telos.Core.Native.Arithmetic
import Telos.Core.Native.LogosStrings
import Telos.Core.CopyEq

/-!
Logos's type of a term (`__eo_typeof`) and evaluator (`__run_evaluate`), with
the programs and primitives of `Cpc/Logos.lean` they call, copied, and an
`@[csimp]` lemma for each of Logos's functions: the code that telos compiles
after this module runs the copies. `CheckType.lean` and `Native/Eval.lean`
compute types and values on shared terms, and fall back on these where they
have no rule of their own.
-/

open SmtEval Eo

set_option linter.unusedVariables false
set_option maxHeartbeats 10000000

namespace Telos.NativeEo

{prim_source.strip()}

mutual

{rule_source}

end

/-! ## Equal to Logos's -/

{lemma_source}

end Telos.NativeEo
"""


def render_bv() -> str:
    """Each bit-vector rule program equals Logos's, and the step of each such
    rule computed by it (`bvStep`)."""
    programs, _ = sources()
    step = (CPC / "Logos.lean").read_text()
    lemmas, cases = [], []
    for name in bv_premise_rules():
        sig = re.search(rf"^def {name} : (.*?) -> Term$", programs[name], re.M)[1].split(" -> ")
        rule = name[len("__eo_prog_"):]
        names = [f"a{i}" for i in range(sig.count("Term"))] + [f"p{i}" for i in range(sig.count("Proof"))]
        binders = " ".join(f"({x} : {t})" for x, t in zip(names, sig))
        args = " ".join(names)
        lemmas.append(f"""theorem {rule}_eq {binders} :
    {name} {args} = Eo.{name} {args} := by
  rw [{name}.eq_def, Eo.{name}.eq_def]
  (try split) <;> (try split) <;> simp_all (config := {{ zetaDelta := true }}) <;>
  first | rfl | (exfalso; rename_i h; apply h <;> rfl)""")
        case = re.search(rf"^  \| CRule\.{rule}, (.*) => \({name} (.*)\)$", step, re.M)
        cases.append(f"""  | .{rule}, {case[1].replace("CArgList.", ".").replace("CIndexList.", ".")} =>
    some ⟨{name} {case[2].replace("__eo_state_proven_nth S n", "look n")}, by
      rw [{rule}_eq]; simp only [hl] <;> rfl⟩""")
    body = "\n\n".join(lemmas)
    dispatch = "\n".join(cases)
    return f"""-- Generated by scripts/gen/native-arithmetic.py from the pinned Logos signature.
-- Do not edit. Regenerate with: python3 scripts/gen/native-arithmetic.py
import Telos.Core.Native.Strings

/-! The bit-vector RARE rules with premises, run with shared-term equality and
cached typing (`StringsGen.lean`), and their equality to the CPC programs. -/

open Eo SmtEval

set_option maxHeartbeats 1000000

namespace Telos.NativeStrings

{body}

/-- The step of a bit-vector rule with premises, by its executable program;
premises are read through `look`, which agrees with the state `s`. -/
def bvStep (s : CState) (look : Int → Term) (hl : ∀ i, look i = __eo_state_proven_nth s i) :
    (r : CRule) → (args : CArgList) → (ps : CIndexList) →
    Option {{ result : Term // result = __eo_cmd_step_proven s r args ps }}
{dispatch}
  | _, _, _ => none

end Telos.NativeStrings
"""


def main() -> None:
    for path, text in ((ORDER_OUT, render_order()), (OUT, render()), (STRINGS_OUT, render_strings()),
                       (BV_OUT, render_bv()), (SMT_OUT, render_smt()),
                       (EVAL_OUT, render_eval())):
        if "--check" in sys.argv[1:]:
            if not path.exists() or path.read_text() != text:
                sys.exit(f"out of date (run scripts/gen/native-arithmetic.py): {path.relative_to(ROOT)}")
        else:
            path.write_text(text)
    if "--check" in sys.argv[1:]:
        print("native CPC programs up to date")


if __name__ == "__main__":
    main()
