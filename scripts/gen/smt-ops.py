#!/usr/bin/env python3
"""Generate Telos/Frontend/SmtOpsGen.lean: what each SMT-LIB symbol of CPC builds.

telos reads SMT-LIB terms itself (Telos/Frontend/Elab.lean) rather than through
Logos's parser, but they must mean what Logos's parser makes of them. That
parser is a table (`parserOps` in Logos's Cpc/Parser.lean): each symbol has a
number of indices, an arity (exact, left or right associative, right
associative with a nil, chainable, an argument list) and the CPC head it
builds. This script copies the table, with each head replaced by what telos
builds for it, read off telos's own translation of nodes to CPC
(Telos/Core/Node/ToEo.lean: `Kind.eoShape`, `indexedEoShape`,
`SkolemId.eoShape`). A node built from the table therefore translates to the
term Logos's parser builds, by construction of `toEo`.

Usage:
  scripts/gen/smt-ops.py           regenerate
  scripts/gen/smt-ops.py --check   exit 1 if it is out of date
"""
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PARSER = ROOT / ".lake/packages/Cpc/Cpc/Parser.lean"
TOEO = ROOT / "Telos/Core/Node/ToEo.lean"
OUT = ROOT / "Telos/Frontend/SmtOpsGen.lean"


def fail(msg: str) -> None:
    sys.exit("gen-smt-ops: " + msg)


def parser_ops() -> list[tuple[str, int, str, str]]:
    """(name, index arity, arity, head) of each entry of `parserOps`."""
    src = PARSER.read_text()
    m = re.search(r"def parserOps : List \(Logos\.Parser\.OpDecl ParserHead\) := \[\n(.*?)\n\]\n", src, re.S)
    if not m:
        fail(f"no parserOps in {PARSER}")
    out = []
    for e in re.split(r"\n  \{ ", "\n" + m.group(1))[1:]:
        name = re.match(r'name := "((?:[^"\\]|\\.)*)"', e)
        if not name:
            fail("an entry without a name: " + e[:80])
        ia = re.search(r"indexArity := (\d+)", e)
        ar = re.search(r"arity := \.(exact (\d+)|leftAssoc|rightAssocNil|rightAssoc|chainable|argList)", e)
        if not ar:
            fail("an entry without a known arity: " + e[:80])
        head = re.search(r"head := \.([^\n,}]+)", e)
        if not head:
            fail("an entry without a parser head: " + e[:80])
        out.append((name.group(1), int(ia.group(1)) if ia else 0, ar.group(1),
                    head.group(1).strip()))
    return out


def shapes():
    """The inverses of telos's shapes: CPC head -> kind, skolem."""
    src = TOEO.read_text()
    spine, nary, indexed, skolem = {}, {}, {}, {}

    def section(header: str) -> str:
        m = re.search(re.escape(header) + r".*?\n(.*?)\n\n", src, re.S)
        if not m:
            fail(f"no {header} in {TOEO}")
        return m.group(1)

    for line in section("def Kind.eoShape : Kind → AppShape").splitlines():
        m = re.match(r"\s*\| \.(\w+) => \.spine \(Term\.UOp UserOp\.(\w+)\) \(\.exactly (\d+)\)", line)
        if m:
            spine.setdefault(m.group(2), []).append((m.group(1), int(m.group(3))))
            continue
        m = re.match(r"\s*\| \.(\w+) => \.(rightAssocNil|typedList|binder) UserOp\.(\w+)", line)
        if m:
            nary[m.group(3)] = m.group(1)
    # (a case's shape may be on the line after it)
    body = section("def indexedEoShape : Kind → List Int → AppShape")
    for m in re.finditer(r"\| \.(\w+), \[[^\]]*\] =>\s*\.spine \(Term\.UOp([12]) UserOp\2\.(\w+)", body):
        indexed[m.group(3)] = m.group(1)
    for line in section("def _root_.Telos.SkolemId.eoShape : SkolemId → AppShape").splitlines():
        m = re.match(r"\s*\| \.(\w+) => \.spine \(Term\.UOp UserOp\.(\w+)\)", line)
        if m:
            skolem[m.group(2)] = m.group(1)
    return spine, nary, indexed, skolem


def head_of(name: str, head: str, arity: str, spine, nary, indexed, skolem) -> str:
    if head in ("boolTrue", "boolFalse"):
        return ".bool true" if head == "boolTrue" else ".bool false"
    m = re.fullmatch(r"uop UserOp\.(\w+)", head)
    if m:
        op = m.group(1)
        if op in skolem:
            return f".skolem .{skolem[op]}"
        if op in nary:
            return f".kind .{nary[op]}"
        if op in spine:
            kinds = spine[op]
            if len(kinds) != 1:
                fail(f"{op} has several kinds: {kinds}")
            k, n = kinds[0]
            # an n-ary symbol whose kind is binary, applied pairwise
            if arity in ("leftAssoc", "rightAssoc", "chainable") and n != 2:
                fail(f"{name}: {arity} with a kind of arity {n}")
            if arity == "rightAssocNil":
                # (only `tuple`, whose nil is `tuple.unit`: `Elab.lean`)
                return f".nested .{k}" if name == "tuple" else ".none"
            return f".kind .{k}"
        return ".none"
    m = re.fullmatch(r"uop([123]) UserOp\1\.(\w+)", head)
    if m:
        op = m.group(2)
        if op in indexed:
            return f".indexed .{indexed[op]}"
        return {
            "is": ".tester",
            "update": ".updater",
            "seq_empty": ".seqEmpty",
            "set_empty": ".setEmpty",
            "_at_quantifiers_skolemize": ".skolem .QUANTIFIERS_SKOLEMIZE",
            "_at_re_unfold_pos_component": ".skolem .RE_UNFOLD_POS_COMPONENT",
        }.get(op, ".none")
    if head in ("bool", "funType", "listCons", "listNil") or head.startswith("defn "):
        return ".none"
    fail(f"{name}: unknown parser head {head}")


def render() -> str:
    spine, nary, indexed, skolem = shapes()
    rows = []
    for name, ia, arity, head in parser_ops():
        ar = f".exact {arity.split()[1]}" if arity.startswith("exact") else "." + arity
        h = head_of(name, head, arity, spine, nary, indexed, skolem)
        lit = name.replace("\\", "\\\\").replace('"', '\\"')
        rows.append(f'  {{ name := "{lit}", indexArity := {ia}, arity := {ar}, head := {h} }}')
    return f"""-- Generated by scripts/gen/smt-ops.py from Logos's Cpc/Parser.lean (`parserOps`)
-- and Telos/Core/Node/ToEo.lean; do not edit.
import Telos.Core.Node.Kind
import Telos.Core.Node.SkolemId

/-!
# The SMT-LIB symbols of CPC

Each entry of Logos's parser table (`parserOps`), in its order, with what telos
builds for its CPC head: the kind whose CPC shape has that head
(`Kind.eoShape`, `indexedEoShape`), or the skolem (`SkolemId.eoShape`).
`Telos/Frontend/Elab.lean` reads terms with it.
-/

namespace Telos.Frontend.SmtOps

/-- How the arguments of a symbol are combined (Logos's `Arity`). -/
inductive Arity where
  | exact (n : Nat)
  | leftAssoc
  | rightAssoc
  | rightAssocNil
  | chainable
  | argList
  deriving BEq, Inhabited, Repr

/-- What a symbol builds. -/
inductive Head where
  /-- An application of the kind. -/
  | kind (k : Kind)
  /-- An application of the kind, nested right to left with its nil (`tuple`). -/
  | nested (k : Kind)
  /-- An application of the kind indexed by the numerals of the indices. -/
  | indexed (k : Kind)
  /-- The skolem, its cache values first. -/
  | skolem (id : SkolemId)
  /-- `((_ is C) t)` and `((_ update s) t u)`. -/
  | tester
  | updater
  /-- `(as seq.empty S)` and `(as set.empty S)`. -/
  | seqEmpty
  | setEmpty
  | bool (b : Bool)
  /-- No node: a type, or a term telos does not read. -/
  | none
  deriving Inhabited

structure Decl where
  name : String
  indexArity : Nat
  arity : Arity
  head : Head
  deriving Inhabited

def decls : Array Decl := #[
{",\n".join(rows)}
]

end Telos.Frontend.SmtOps
"""


def main() -> None:
    out = render()
    if "--check" in sys.argv:
        if not OUT.exists() or OUT.read_text() != out:
            print(f"{OUT} is out of date: run scripts/gen/smt-ops.py")
            sys.exit(1)
        return
    OUT.write_text(out)


if __name__ == "__main__":
    main()
