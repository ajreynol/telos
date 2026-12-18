#!/usr/bin/env python3
"""Count CPC replay and typing fallbacks on fixed inputs after scripts/build-profile.sh."""

import os
import re
import subprocess
import sys
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
BIN = ROOT / ".lake/profile/.lake/build/bin"
MODES = ("bool", "arith", "arrays", "datatypes", "quantifiers", "uf", "sets", "bv", "strings", "mixed")
COLUMNS = ("checker: run", "checker: read back", "types: node fallback", "types: Logos fallback")


def profile(exe, *args):
    process = subprocess.run([BIN / exe, *args, "--profile"], check=True, capture_output=True,
                             text=True, env=dict(os.environ, TELOS_PROFILE_TOP="0"), timeout=120)
    if "telos profile" not in process.stderr:
        sys.exit(f"Missing profile for {args}")
    # The profiler omits categories with no probes. Parse only the summary
    # rows, whose call counts precede the elapsed times.
    counts = Counter()
    for line in process.stderr.splitlines():
        if match := re.match(r"^(\S.*?)\s+(\d+)\s+[\d.]+ms", line):
            counts[match[1]] = int(match[2])
    return process.stdout, counts


def check_profile(label, counts):
    print(f"{label:<24}" + "".join(f"{counts[c]:>23,}" for c in COLUMNS))
    if any(counts[c] for c in COLUMNS):
        sys.exit(f"Unexpected checker run, readback or typing fallback for {label}")


def main():
    if not all((BIN / name).is_file() for name in ("telos", "telos-fuzz")):
        sys.exit("Build the profiling executables first with scripts/build-profile.sh")
    print(f"{'input':<24}" + "".join(f"{c:>23}" for c in COLUMNS))
    for option, path in (("--solve", "test/solve/bv-shared-sum.smt2"),
                         ("--solve", "test/solve/strings-extf-d-part.smt2"),
                         ("--solve", "test/solve/strings-fact-derivations.smt2"),
                         ("--solve", "test/solve/proj-issue779-2-extr.smt2"),
                         ("--solve", "test/solve/strings-re-inclusion.smt2"),
                         ("--solve", "test/solve/sequences-singleton-alphabet.smt2"),
                         ("--solve", "test/solve/seq-replace-all.smt2"),
                         ("--post-asserts", "test/preprocess/static-learning.smt2"),
                         ("--post-asserts", "test/preprocess/pp-rewrite.smt2"),
                         ("--post-asserts", "test/preprocess/regex-equality.smt2"),
                         ("--post-asserts", "test/preprocess/strings-len-unify.smt2"),
                         ("--post-asserts", "test/preprocess/ncs-rebuilt.smt2"),
                         ("--post-asserts", "test/preprocess/bv-extract-solve.smt2"),
                         ("--post-asserts", "test/preprocess/fuzz-gaps.smt2")):
        case = ROOT / path
        answer, counts = profile("telos", option, case)
        check_profile(case.stem, counts)
        if answer != case.with_suffix(".expected").read_text() or not counts["pass"]:
            sys.exit(f"Unexpected output or missing pass profile for {case.stem}")
    # Numeric list rules, distinct constants, symbolic regex operands, strings and sequences.
    for name in ("arith", "datatypes", "uf", "regex-consume", "seq-extract", "seq-eval", "strings", "sequences"):
        case = ROOT / f"test/rewriter/{name}.smt2"
        answer, counts = profile("telos", case)
        check_profile(f"{name} rewrites", counts)
        if answer != case.with_suffix(".expected").read_text() or not counts["frontend"]:
            sys.exit(f"Unexpected output or missing profile for {name} rewrites")
    total = Counter()
    for mode in MODES:
        output, counts = profile("telos-fuzz", "1", "3000", "4", mode)
        if counts["total"] != 3000 or len(output.splitlines()) != 3000:
            sys.exit(f"Incomplete profile for {mode}")
        check_profile(mode, counts)
        total.update(counts)
    check_profile("fuzz total", total)


if __name__ == "__main__":
    main()
