#!/usr/bin/env python3
"""Check how telos reads a script, with cvc5.

`telos --pre-asserts FILE` prints the assertions of a script as telos reads
them: the terms that its theorems are about. This puts them next to the
assertions as written, and asks cvc5 whether each pair is equivalent. A constant
or function that telos read with another type is an error of cvc5's, since the
printed declarations have the types as read.

No part of telos's reader is used for the comparison, unlike in
`telos-reader-check`, which shares the first pass over the commands with telos
(`TRUSTED.md`). Both do rely on telos's terms being printed as they are.

Each benchmark is classified as:
  ok          every assertion is equivalent to its reading;
  WRONG       cvc5 finds one that is not, or there are more or fewer (a bug);
  error       cvc5 reads the script, but not what telos printed (a bug);
  undecided   cvc5 does not decide it or ran out of time;
  other       telos or cvc5 refuses the script, or telos ran out of time.

Usage:
  scripts/check/reader-cvc5.py [--cvc5 PATH] [--timeout S] [--jobs N] [-v] FILE.smt2 ...

Any cvc5 will do (`scripts/fetch-cvc5.sh` fetches a release). The exit status is
1 if a result is WRONG or an error. Build first: `lake build`.
"""

import argparse
import collections
import concurrent.futures as cf
import os
import shutil
import sys
import tempfile
from pathlib import Path

from models import TELOS, logic_of, parse, run, show

# the commands that give the assertions their meaning
KEPT = {"set-logic", "declare-sort", "declare-fun", "declare-const", "declare-datatype", "declare-datatypes",
        "define-sort", "define-fun", "define-const", "define-fun-rec", "define-funs-rec"}
OPTIONS = ["-q", "--arrays-exp"]


def plain_constructors(x):
    """`x` with `(C a ...)` for each `((as C T) a ...)`. cvc5 may take the two for
    different values (`(distinct (pair 1 2) ((as pair (Pair Int Int)) 1 2))` is
    `sat` in 1.5.0), so the comparison is tried both ways."""
    if not isinstance(x, list):
        return x
    if len(x) > 1 and isinstance(x[0], list) and len(x[0]) == 3 and x[0][0] == "as" and x[0][1] != "const":
        x = [x[0][1], *x[1:]]
    return [plain_constructors(y) for y in x]


def read(path, script, tmp, timeout):
    """What telos prints for the script. If telos refuses it, then for its
    declarations and assertions alone: an option or a command that telos does
    not have is no matter here."""
    out = run([str(TELOS), "-q", "--pre-asserts", str(path)], timeout)
    if out == "":
        only = Path(tmp) / f"{abs(hash(str(path)))}.only.smt2"
        only.write_text("\n".join(show(c) for c in script) + "\n")
        out = run([str(TELOS), "-q", "--pre-asserts", str(only)], timeout)
    return out


def queries(script, printed):
    """The script that defines `|script i|` and `|telos i|` for the `i`-th
    assertion and its reading, and the number of assertions. A declared function
    must have the type that telos read: `|type i|` is it, applied."""
    read = [c[1] for c in printed if c[0] == "assert"]
    types = [c for c in printed if c[0] == "declare-fun"]
    out, n = [], 0
    for c in script:
        if c[0] == "assert" and len(c) == 2:
            out.append(["define-fun", f"|script {n}|", [], "Bool", c[1]])
            if n < len(read):
                out.append(["define-fun", f"|telos {n}|", [], "Bool", read[n]])
            n += 1
        elif c[0] in KEPT:
            out.append(c)
        if c[0] == "set-logic" and logic_of(script)[1]:
            # telos may read a sum of numerals as an integer, cast to a real; this
            # logic has no integers, so for cvc5 the numerals are reals already
            out.append(["define-fun", "to_real", [["x", "Real"]], "Real", "x"])
    for i, (_, f, args, ret) in enumerate(types):
        xs = [f"|arg {k}|" for k in range(len(args))]
        out.append(["define-fun", f"|type {i}|", [[x, T] for x, T in zip(xs, args)], ret, [f, *xs] if xs else f])
    return out, n, len(read)


def ask(cvc5, path, commands, goal, timeout):
    """cvc5's answer on the formula `goal` after `commands`."""
    path.write_text("\n".join(map(show, [*commands, ["assert", goal], ["check-sat"]])) + "\n")
    out = run([cvc5, *OPTIONS, str(path)], timeout)
    return None if out is None else out.strip()


def check(path, cvc5, timeout, tmp):
    """(kind, message)"""
    query = Path(tmp) / f"{abs(hash(str(path)))}.smt2"
    try:
        script = parse(path.read_text(errors="replace"))
    except (ValueError, IndexError):
        return "other", "not a script"
    script = [c for c in script if isinstance(c, list) and c and (c[0] in KEPT or c[0] == "assert")]
    out = read(path, script, tmp, timeout)
    if out is None:
        return "other", "telos: timeout"
    if not out.startswith(";; pre-asserts start"):
        # (a script that cvc5 reads and telos does not is a gap, not an error)
        plain = ask(cvc5, query, script, "false", timeout)
        return "other", "telos refuses it" + (", cvc5 reads it" if plain == "unsat" else "")
    commands, n, m = queries(script, parse(out))
    if n != m:
        return "WRONG", f"{n} assertions, telos reads {m}"
    pairs = [["=", f"|script {i}|", f"|telos {i}|"] for i in range(n)]
    answer = ask(cvc5, query, commands, ["not", ["and", "true", "true", *pairs]], timeout)
    if answer == "unsat":
        return "ok", ""
    if answer is not None and answer not in ("sat", "unknown"):
        if "Overloaded" in answer:
            return "undecided", "telos prints an overloaded constructor without its sort"
        plain = [c for c in commands if not str(c[1]).startswith(("|telos ", "|type "))]
        if ask(cvc5, query, plain, "false", timeout) != "unsat":
            return "other", "cvc5 refuses it"
        return "error", f"cvc5: {answer[:200]}"
    # find the assertion
    kind, message = "undecided", "cvc5: timeout" if answer is None else "cvc5: unknown"
    for i, p in enumerate(pairs[:200]):
        answer = ask(cvc5, query, commands, ["not", p], timeout)
        if answer == "sat":
            answer = ask(cvc5, query, list(map(plain_constructors, commands)), ["not", p], timeout)
        if answer == "sat":
            return "WRONG", f"assertion {i + 1} is not equivalent to its reading"
        if answer != "unsat":
            message = f"cvc5: {answer or 'timeout'} on assertion {i + 1}"
            break
    else:
        if len(pairs) <= 200:
            return "ok", ""
    return kind, message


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
