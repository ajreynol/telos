#!/usr/bin/env python3
"""Which terms telos types without a rule of its own.

telos computes the SMT type of a term's translation by its own typing rules,
each proved equal to Logos's (`Telos/Core/Node/SmtTypeFast.lean`): on nodes
(`Node.smtTypeF`, from the type each node keeps, `Node.kept`) and on CPC terms
(`Node.termTyF`, for the arguments of the proofs the checks run). A node with no
rule of its own is typed by `termTyF` of its translation (`types: node fallback`
in a profile), and a CPC term with no rule by Logos's typing of its translation
(`types: Logos fallback`), which is slow on large terms. Both are probes of
`--profile`: this script runs telos with it on benchmarks and sums, for each
kind of term without a rule, the number of calls and of benchmarks, with an
example, the most frequent first. They are the rules to write.

Usage:
  scripts/type-coverage.py [--jobs N] [--timeout S] [--testbed [--regress DIR] [--filter RE]] [FILE[:OPTIONS] ...]

With `--testbed`, the benchmarks of the test bed (`scripts/testbed.py`), with
their options; a FILE may carry options after a colon, as `f.smt2:--opt`.
Build first: `scripts/build-profile.sh`.
"""

import argparse
import os
import re
import subprocess
import sys
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import importlib.util

spec = importlib.util.spec_from_file_location("testbed", Path(__file__).resolve().parent / "testbed.py")
testbed = importlib.util.module_from_spec(spec)
spec.loader.exec_module(testbed)

# the profiling build
TELOS = Path(__file__).resolve().parent.parent / ".lake/profile/.lake/build/bin/telos"
CATEGORIES = ("types: node fallback", "types: Logos fallback")
ENTRY = re.compile(r"^  (.*?)\s{2,}(\d+)\s+[\d.]+ms")


def profile(f, opts, timeout):
    """The fallback entries of telos's profile of `f`: {(category, key): calls}."""
    cmd = [str(TELOS), "--profile", "--profile-after", str(max(1, timeout - 3))] + opts.split() + [f]
    env = dict(os.environ, TELOS_PROFILE_TOP="1000000")
    try:
        r = subprocess.run(cmd, capture_output=True, timeout=timeout, preexec_fn=testbed.limited, env=env)
        err = r.stderr.decode(errors="replace")
    except subprocess.TimeoutExpired as e:
        err = (e.stderr or b"").decode(errors="replace")
    # the last table printed (`--profile-after` prints one before the end)
    out, cat = {}, None
    for l in err.splitlines():
        if l.startswith("telos profile"):
            out, cat = {}, None
        elif not l.startswith(" "):
            cat = next((c for c in CATEGORIES if l.startswith(c)), None)
        elif cat:
            m = ENTRY.match(l)
            if m:
                out[(cat, m.group(1))] = int(m.group(2))
    return out


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("files", nargs="*")
    ap.add_argument("--testbed", action="store_true")
    ap.add_argument("--regress")
    ap.add_argument("--filter")
    ap.add_argument("--jobs", type=int, default=10)
    ap.add_argument("--timeout", type=int, default=20)
    a = ap.parse_args()
    if not TELOS.exists():
        sys.exit("error: build the profiling telos first: scripts/build-profile.sh")
    runs = []
    for x in a.files:
        f, _, opts = x.partition(":")
        runs.append((str(Path(f).resolve()), opts, Path(f).name))
    if a.testbed:
        head, rows = testbed.read_list()
        base = Path(a.regress or head["regress"])
        for r in rows:
            if a.filter and not re.search(a.filter, r[0]):
                continue
            runs.append((testbed.input_file(base, r[4]), r[5], r[0]))
    with ThreadPoolExecutor(a.jobs) as ex:
        results = list(ex.map(lambda r: profile(r[0], r[1], a.timeout), runs))
    calls, files, example = Counter(), Counter(), {}
    with_fallback = defaultdict(int)
    for (_, _, name), res in zip(runs, results):
        for cat in CATEGORIES:
            if any(k[0] == cat for k in res):
                with_fallback[cat] += 1
        for k, n in res.items():
            calls[k] += n
            files[k] += 1
            example.setdefault(k, name)
    print(f"{len(runs)} benchmarks")
    for cat in CATEGORIES:
        keys = sorted((k for k in calls if k[0] == cat), key=lambda k: (-files[k], -calls[k]))
        print(f"\n{cat}: {with_fallback[cat]} benchmarks, {len(keys)} kinds of terms")
        for k in keys:
            print(f"  {files[k]:5d} benchmarks {calls[k]:10d} calls  {k[1]}   (e.g. {example[k]})")


if __name__ == "__main__":
    main()
