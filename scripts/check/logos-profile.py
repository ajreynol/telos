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


def report(label, counts):
    print(f"{label:<16}" + "".join(f"{counts[c]:>23,}" for c in COLUMNS))


def main():
    if not all((BIN / name).is_file() for name in ("telos", "telos-fuzz")):
        sys.exit("Build the profiling executables first with scripts/build-profile.sh")
    print(f"{'input':<16}" + "".join(f"{c:>23}" for c in COLUMNS))
    # Shared rewriter checks remain in the two string arithmetic examples.
    for option, path, max_runs in (("--solve", "test/solve/bv-shared-sum.smt2", 0),
                                   ("--post-asserts", "test/preprocess/static-learning.smt2", 0),
                                   ("--post-asserts", "test/preprocess/strings-len-unify.smt2", 4),
                                   ("--post-asserts", "test/preprocess/ncs-rebuilt.smt2", 0),
                                   ("--post-asserts", "test/preprocess/bv-extract-solve.smt2", 0),
                                   ("--post-asserts", "test/preprocess/fuzz-gaps.smt2", 5)):
        case = ROOT / path
        answer, counts = profile("telos", option, case)
        report(case.stem, counts)
        if answer != case.with_suffix(".expected").read_text() or not counts["pass"]:
            sys.exit(f"Unexpected output or missing pass profile for {case.stem}")
        if counts["checker: run"] > max_runs or counts["checker: read back"]:
            sys.exit(f"Expected at most {max_runs} checker runs and no readbacks for {case.stem}")
    # Only the distinct singleton sets still need the checker here.
    case = ROOT / "test/rewriter/uf.smt2"
    answer, counts = profile("telos", case)
    report("uf rewrites", counts)
    if answer != case.with_suffix(".expected").read_text() or not counts["frontend"]:
        sys.exit("Unexpected output or missing profile for UF rewrites")
    if counts["checker: run"] > 1 or counts["checker: read back"]:
        sys.exit("Expected at most one checker run and no readbacks for UF rewrites")
    total = Counter()
    for mode in MODES:
        output, counts = profile("telos-fuzz", "1", "3000", "4", mode)
        if counts["total"] != 3000 or len(output.splitlines()) != 3000:
            sys.exit(f"Incomplete profile for {mode}")
        report(mode, counts)
        if mode == "uf" and counts["checker: run"]:
            sys.exit("Unexpected CPC checker run in the fixed UF sample")
        total.update(counts)
    report("fuzz total", total)
    if total["checker: run"] > 7_838:
        sys.exit("Expected at most 7,838 CPC checker runs in the fixed fuzz sample")
    if total["checker: read back"]:
        sys.exit("Unexpected CPC result readback in the fixed fuzz sample")


if __name__ == "__main__":
    main()
