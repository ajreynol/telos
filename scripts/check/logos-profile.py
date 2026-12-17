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
    shared = ROOT / "test/solve/bv-shared-sum.smt2"
    answer, counts = profile("telos", "--solve", shared)
    report(shared.stem, counts)
    if answer != shared.with_suffix(".expected").read_text() or not counts["pass"] or counts["checker: run"]:
        sys.exit("Expected bv-shared-sum to solve without CPC replay")
    total = Counter()
    for mode in MODES:
        output, counts = profile("telos-fuzz", "1", "3000", "4", mode)
        if counts["total"] != 3000 or len(output.splitlines()) != 3000:
            sys.exit(f"Incomplete profile for {mode}")
        report(mode, counts)
        total.update(counts)
    report("fuzz total", total)
    if total["checker: read back"]:
        sys.exit("Unexpected CPC result readback in the fixed fuzz sample")


if __name__ == "__main__":
    main()
