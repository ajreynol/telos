#!/usr/bin/env python3
"""Check for CPC replay, typing fallbacks and term translations on fixed inputs."""

import os
import re
import subprocess
import sys
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
BIN = ROOT / ".lake/profile/.lake/build/bin"
MODES = ("bool", "arith", "arrays", "datatypes", "quantifiers", "uf", "sets", "bv", "strings", "mixed")
COLUMNS = ("checker: run", "checker: read back", "types: node fallback", "types: Logos fallback",
           "strategy: sequence comparison", "strategy: regex inclusion fallback",
           "strategy: regex consumption fallback", "strategy: RARE replay arguments",
           "strategy: theory replay formula")


def profile(exe, *args, details=False):
    process = subprocess.run([BIN / exe, *args, "--profile"], check=True, capture_output=True,
                             text=True, env=dict(os.environ, TELOS_PROFILE_TOP="100" if details else "0"),
                             timeout=120)
    if "telos profile" not in process.stderr:
        sys.exit(f"Missing profile for {args}")
    # The profiler omits categories with no probes. Keep summary rows and
    # the inclusion and consumption rules under static side conditions.
    counts = Counter()
    category = None
    for line in process.stderr.splitlines():
        if match := re.match(r"^(\S.*?)\s+(\d+)\s+[\d.]+ms", line):
            category = match[1]
            counts[category] = int(match[2])
        elif category == "static: side conditions":
            if match := re.match(r"^  (re-(?:inter|union)-inclusion|str_in_re_consume)\s+(\d+)\s+[\d.]+ms", line):
                counts[match[1]] = int(match[2])
    return process.stdout, counts


def check_profile(label, counts):
    print(f"{label:<32}" + "".join(f"{counts[c]:>{max(23, len(c) + 2)},}" for c in COLUMNS))
    for c in COLUMNS:
        if counts[c]:
            sys.exit(f"Unexpected {c} for {label} ({counts[c]} calls)")


def check_inclusion(label, counts, expected=None):
    # Both constant and symbolic operands in these examples should stay on nodes.
    actual = counts["re-inter-inclusion"], counts["re-union-inclusion"]
    if not any(actual) or (expected is not None and actual != expected):
        sys.exit(f"Unexpected inclusion counts for {label} (intersection {actual[0]}, union {actual[1]})")


def main():
    if not all((BIN / name).is_file() for name in ("telos", "telos-fuzz")):
        sys.exit("Build the profiling executables first with scripts/build-profile.sh")
    print(f"{'input':<32}" + "".join(f"{c:>{max(23, len(c) + 2)}}" for c in COLUMNS))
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
        answer, counts = profile("telos", option, case, details=case.stem == "strings-re-inclusion")
        check_profile(case.stem, counts)
        if case.stem == "strings-re-inclusion":
            check_inclusion(case.stem, counts)
        if answer != case.with_suffix(".expected").read_text() or not counts["pass"]:
            sys.exit(f"Unexpected output or missing pass profile for {case.stem}")
    inclusions = {"regex-inclusion": (1, 1), "regex-inclusion-concat": (3, 1),
                  "regex-inclusion-symbolic": (8, 2), "regex-inclusion-complement": (7, 6),
                  "regex-inclusion-merge": (4, 9), "regex-inclusion-prefix": (4, 8),
                  "regex-inclusion-star": (6, 8), "regex-inclusion-nested": (4, 6),
                  "regex-inclusion-symbolic-prefix": (5, 6), "regex-inclusion-skipped": (7, 5),
                  "regex-inclusion-flat": (8, 5), "regex-inclusion-ite": (8, 4),
                  "regex-inclusion-range": (7, 5), "regex-inclusion-uf": (8, 5)}
    consumptions = {"regex-inclusion-ite": 10, "regex-inclusion-range": 9, "regex-inclusion-uf": 10}
    rewrites = {case.stem: case for case in (ROOT / "test/rewriter").glob("*.smt2")}
    if missing := inclusions.keys() - rewrites.keys():
        sys.exit(f"Missing regex inclusion examples {sorted(missing)}")
    for name, case in sorted(rewrites.items()):
        answer, counts = profile("telos", case, details=name in inclusions)
        check_profile(f"{name} rewrites", counts)
        if answer != case.with_suffix(".expected").read_text() or not counts["frontend"]:
            sys.exit(f"Unexpected output or missing profile for {name} rewrites")
        if name in inclusions:
            check_inclusion(name, counts, inclusions[name])
        if name in consumptions and counts["str_in_re_consume"] != consumptions[name]:
            sys.exit(f"Unexpected consumption count for {name} ({counts['str_in_re_consume']} calls)")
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
