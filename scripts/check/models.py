#!/usr/bin/env python3
"""Check the models that telos prints, with cvc5.

Runs `telos --dump-models FILE` on each benchmark. After `sat`, puts the printed
model back into the script, each declared constant and function replaced by its
`define-fun`, and asks cvc5 whether the assertions hold. telos's theorems say
that a model exists, not that the printed one is a model (`TRUSTED.md`): this
tests the printing. It does not use telos's reader or its evaluator.

A declared sort becomes an enumeration of the values that the model lists for
it, `; rep: (as @U_0 U)`, since cvc5 does not read those back.

Each benchmark is classified as:
  ok          the assertions hold in the printed model;
  WRONG       cvc5 finds that they do not (a bug);
  error       telos printed no model, or cvc5 cannot read it (a bug);
  undecided   cvc5 does not decide it (quantifiers) or ran out of time;
  other       the answer is not sat (nothing to check).

Usage:
  scripts/check/models.py [--cvc5 PATH] [--timeout S] [--jobs N] [-v] FILE.smt2 ...

A line `; telos: OPTIONS` of a benchmark gives options for telos. Any cvc5 will
do (`scripts/fetch-cvc5.sh` fetches a release). The exit status is 1 if a result
is WRONG or an error. Build first: `lake build`.
"""

import argparse
import collections
import concurrent.futures as cf
import os
import re
import shlex
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
TELOS = ROOT / ".lake" / "build" / "bin" / "telos"
TOKEN = re.compile(r'\s+|;[^\n]*|("(?:[^"]|"")*"|\|[^|]*\||[()]|[^\s();"|]+)')
# the commands that give the assertions their meaning
KEPT = {"assert", "define-fun", "define-const", "define-sort", "define-fun-rec", "define-funs-rec",
        "declare-datatype", "declare-datatypes"}


def parse(text):
    """The s-expressions of `text`: strings and lists."""
    out, stack = [], []
    for m in TOKEN.finditer(text):
        t = m.group(1)
        if t is None:
            continue
        if t == "(":
            stack.append([])
            continue
        x = stack.pop() if t == ")" else t
        (stack[-1] if stack else out).append(x)
    if stack:
        raise ValueError("unbalanced parentheses")
    return out


def show(x):
    """`x` as text (without recursion: terms can be deep)."""
    out, work = [], [x]
    while work:
        y = work.pop()
        if y is None:
            out.append(")")
        elif isinstance(y, str):
            out.append(y)
        else:
            out.append("(")
            work.append(None)
            work.extend(reversed(y))
    return " ".join(out)


def name(symbol):
    """The name of a symbol, quoted or not."""
    return symbol[1:-1] if symbol.startswith("|") else symbol


def logic_of(script):
    """The logic of the script, and whether it has reals and no integers, so that
    `0` is a real."""
    logic = next((c[1] for c in script if c[0] == "set-logic"), "ALL")
    return logic, ("RA" in logic or "RDL" in logic) and "I" not in logic


REP = re.compile(r"^; rep: (.*)$", re.M)


def sort_value(x):
    """The sort and the name of the value `x`, if it is a printed value of a
    declared sort, `(as @U_0 U)`. `@` starts a reserved name: rename it."""
    if len(x) == 3 and x[0] == "as" and isinstance(x[1], str) and name(x[1]).startswith("@"):
        return show(x[2]), f"|value {name(x[1])}|"
    return None


def sublists(x):
    """The lists in `x`, each before those in it, with the list and index of each."""
    work = [x]
    while work:
        y = work.pop()
        for i, z in enumerate(y):
            if isinstance(z, list) and z:
                yield y, i
                if y[i] is z:
                    work.append(z)


def enumerate_sorts(text, script, model):
    """The declarations of the sorts with values in the printed model `text`, as
    enumerations; replaces the sorts and their values in `script` and `model`.
    The values are those the model lists, and for a sort application, `(S U)`,
    for which it lists none, those it uses."""
    values = collections.defaultdict(dict)
    listed = [parse(m)[0] for m in REP.findall(text)]
    for v in filter(None, map(sort_value, listed + [x[i] for x, i in sublists(model)])):
        values[v[0]][v[1]] = None
    symbol = {s: f"|sort {i}|" if s[0] == "(" else s for i, s in enumerate(values)}
    for x, i in sublists([script, model]) if values else ():
        v = sort_value(x[i])
        if v:
            x[i] = v[1]
        elif len(x[i]) < 10 and show(x[i]) in symbol:
            x[i] = symbol[show(x[i])]
    return [["declare-datatypes", [[symbol[s], "0"]], [[[v] for v in vs]]] for s, vs in values.items()]


class Overloaded(Exception):
    """The script overloads a name, which cvc5 does not read in definitions."""


def with_model(script, text):
    """The commands of `script` with its declarations given their values in the
    printed model `text`, and the symbols that have none."""
    model = parse(text)
    if not model or not isinstance(model[0], list) or model[0][:1] == ["error"]:
        raise ValueError(text[:100].strip() or "no model")
    model = model[0]
    names = [name(c[1]) for c in script if c[0] in ("declare-fun", "declare-const")]
    if len(set(names)) < len(names):
        raise Overloaded
    # `ALL` has every value a model may use, but reads `0` as an integer
    logic, reals = logic_of(script)
    out = [["set-logic", logic if reals else "ALL"], *enumerate_sorts(text, script, model)]
    enumerated = {name(c[1][0][0]) for c in out[1:]}
    defs = {name(d[1]): d for d in model if isinstance(d, list) and d[0] == "define-fun"}
    missing = []
    for c in script:
        if c[0] in ("declare-fun", "declare-const"):
            if name(c[1]) not in defs:
                missing.append(c[1])
            out.append(defs.get(name(c[1]), c))
        elif c[0] in KEPT or c[0] == "declare-sort" and name(c[1]) not in enumerated:
            out.append(c)
    return "\n".join(map(show, out)) + "\n(check-sat)\n", missing


def run(cmd, timeout):
    """The standard output, or None after `timeout` seconds."""
    try:
        return subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL,
                              timeout=timeout).stdout.decode(errors="replace")
    except subprocess.TimeoutExpired:
        return None


def check(path, cvc5, timeout, tmp):
    """(kind, message)"""
    text = path.read_text(errors="replace")
    options = [o for line in re.findall(r"^; telos: (.*)$", text, re.M) for o in shlex.split(line)]
    # only the answer and its model, not what the script prints besides
    script = [c for c in parse(text) if isinstance(c, list) and c]
    query = Path(tmp) / f"{abs(hash(str(path)))}.smt2"
    quiet = ("get-model", "get-value", "get-proof", "get-info", "echo", "simplify")
    query.write_text("\n".join(show(c) for c in script if c[0] not in quiet) + "\n")
    options = [o for o in options if o not in ("--dump-models", "--dump-proofs", "--solve")]
    out = run([str(TELOS), "-q", *options, "--dump-models", str(query)], timeout)
    if out is None:
        return "other", "timeout"
    answer, _, rest = out.partition("\n")
    if answer != "sat":
        return "other", answer[:60]
    try:
        text, missing = with_model(script, rest)
    except Overloaded:
        return "undecided", "the script overloads a name"
    except (ValueError, IndexError) as e:
        return "error", f"telos's model is not well formed: {e}"
    query.write_text(text)
    out = run([cvc5, "--arrays-exp", "-q", str(query)], timeout)
    if out is None:
        return "undecided", "cvc5: timeout"
    answer = out.strip().split("\n")[0]
    if answer == "sat":
        return "ok", f"no value for {', '.join(missing)}" if missing else ""
    if answer == "unsat":
        return "WRONG", "the assertions do not hold in the printed model"
    return ("undecided", "cvc5: unknown") if answer == "unknown" else ("error", f"cvc5: {out.strip()[:200]}")


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("files", nargs="+", type=Path)
    ap.add_argument("--cvc5", default=shutil.which("cvc5") or "cvc5")
    ap.add_argument("--timeout", type=float, default=20)
    ap.add_argument("--jobs", type=int, default=os.cpu_count() or 4)
    ap.add_argument("-v", "--verbose", action="store_true", help="list every benchmark")
    a = ap.parse_args()
    with tempfile.TemporaryDirectory() as tmp, cf.ThreadPoolExecutor(a.jobs) as ex:
        res = list(ex.map(lambda f: (f, *check(f, a.cvc5, a.timeout, tmp)), a.files))
    for f, k, m in res:
        if a.verbose or k in ("WRONG", "error", "undecided"):
            print(f"{k:9} {f}" + (f"  ({m})" if m else ""))
    counts = collections.Counter(k for _, k, _ in res)
    print(f"{len(res)} benchmarks: " + ", ".join(
        f"{counts[k]} {k}" for k in ("ok", "WRONG", "error", "undecided", "other") if counts[k]))
    return 1 if counts["WRONG"] or counts["error"] else 0


if __name__ == "__main__":
    sys.exit(main())
