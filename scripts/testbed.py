#!/usr/bin/env python3
"""The test bed: the cvc5 regressions that telos aims to solve, and how many it does.

    scripts/testbed.py compile --cvc5 PATH --regress DIR     # (re)compile the list
    scripts/testbed.py run --regress DIR                     # run telos on it, compare with the record
    scripts/testbed.py run --regress DIR --update            # ... and record the results
    scripts/testbed.py check --level 0                      # run the bundled quick regressions
    scripts/testbed.py check --proofs                       # run all bundled regressions and check printed proofs
    scripts/testbed.py check --ethos PATH                   # run all bundled regressions, printed proofs checked by Ethos
    scripts/testbed.py report                                # summarize the record

DIR is cvc5's `test/regress/cli` (default: the one recorded in the list).

The regressions and the cvc5 that compiles the list are those of the cvc5 pin
(`cvc5.toml`); `compile` and `run` warn when they are not.

**The list** (`test/testbed/list.tsv`) has the benchmarks that

- are SMT-LIB 2 files of cvc5's regress0, regress1 or regress2
  (`CMakeLists.txt`, so without the disabled ones);
- have a single query: exactly one `check-sat`, with no `check-sat-assuming`,
  `push`, `pop`, `reset`, nor another command that is a query (`get-abduct`,
  `get-interpolant`, `get-qe`, SyGuS, …);
- state their answer, `sat` or `unsat`: a single `; EXPECT:`, else a
  `(set-info :status …)` (not cvc5's answer: cvc5 should solve all of them);
- run in cvc5's safe mode: are not left out of a safe build by cvc5's
  regression runner (`; REQUIRES: unrestricted-mode`, `no-safe-mode` or
  `stable-mode`; nor `poly`, as `--nl-cov` is off in safe mode), and `cvc5 --safe-mode=safe
  --sat-solver=minisat --ee-mode=central OPTIONS FILE` (what telos ports) gives an answer
  (`sat`, `unsat`, `unknown`) or reaches the timeout, and no error.

Each `; COMMAND-LINE:` of a regression is a run of its own (as cvc5's
`run_regression.py`), with the same options for cvc5 and telos; an entry is the
file, followed by its options if it has any. cvc5 runs in safe mode with them
(an entry whose options safe mode refuses is left out), and so does telos,
which refuses an option it does not implement (`unsupported/option`). Neither
gets the options telos won't support (`docs/cvc5-options.txt`). Each line has the
options, the expected answer, and cvc5's answer and time.

**The record** (`test/testbed/results.tsv`): the tested Telos revision, cvc5
input revision, run settings and Telos's result on each benchmark. A benchmark
is *solved* when Telos gives the expected answer. Every definitive answer is
certified. Other results include the codes of Telos's `unknown`, `timeout`,
`crash` and `unsupported/…`. `WRONG` means Telos contradicted the expected answer.

**The bundled regressions** (`test/regress/cli`): each run must give the expected
answer. With `--proofs`, each `unsat` proof must also be accepted by the
Kairos checker (built by `scripts/build-kairos.sh`).
"""

import argparse
import collections
import os
import re
import resource
import shlex
import shutil
import subprocess
import sys
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.dont_write_bytecode = True
sys.path.insert(0, str(ROOT / "scripts"))
import cvc5pin  # noqa: E402
TELOS = ROOT / ".lake/build/bin/telos"
# What telos ports: cvc5's MiniSat and its central equality engine (cvc5's
# defaults are CaDiCaL and the distributed engine).
EE_MODE = "--ee-mode=central"
CVC5_OPTS = ["--safe-mode=safe", "--sat-solver=minisat", EE_MODE]
LOGOS_PACKAGE = ROOT / ".lake/packages/Cpc"
BUILD_KAIROS = ROOT / "scripts/build-kairos.sh"
# The CPC signature, for Ethos (`check --ethos`), as Logos's pin has it.
SIGNATURE = LOGOS_PACKAGE / "install/defs/Cpc.cached.eo"
BED = ROOT / "test/testbed"
LIST = BED / "list.tsv"
REGRESSIONS = ROOT / "test/regress/cli"
# The features of a `; REQUIRES:` line by which cvc5's regression runner leaves
# a benchmark out of a safe build (`run_regression.py`: safe and stable builds
# are the restricted ones).
# (`poly`: libpoly's algorithms, `--nl-cov`, which safe mode turns off)
NOT_SAFE = {"unrestricted-mode", "no-safe-mode", "stable-mode", "poly"}
# Current cvc5 safe mode rejects these passes even if an older reference accepts them.
NOT_SAFE_OPTIONS = {"bv-to-bool", "bool-to-bv"}
RECORD = BED / "results.tsv"
INPUTS = ROOT / ".lake" / "testbed-inputs"
MEMORY = 8 << 30

BAD = ("WRONG", "crash", "cert-sat/model-false", "cert-unsat/broken", "cert-unsat/bad-justification", "internal")

# The options of regressions (`COMMAND-LINE`, and `set-option` in the files)
# that the test bed does not use, for cvc5 and telos alike: they do not change
# what is solved on a single query (the declarations' scoping, what is produced
# or printed for other commands, cvc5's own checks, verbosity, a time limit,
# which the test bed sets), and the options telos won't support, which choose
# among cvc5's own solvers and outputs (`wont_support`). The value is whether the
# option takes an argument.
OPTIONS = ROOT / "docs/cvc5-options.txt"


def wont_support():
    """The options telos won't support, from the last section of `OPTIONS`, and
    their short forms: ({name: takes an argument}, {letter: name})."""
    section = OPTIONS.read_text().split("\nWon't be supported", 1)[1]
    names, shorts = {}, {}
    for name, arg, short in re.findall(r"^  --(?:\[no-\])?([\w-]+)(=\S+)?(?:, -(\w))?", section, re.M):
        names[name] = bool(arg)
        if short:
            shorts[short] = name
    return names, shorts


WONT_SUPPORT, WONT_SUPPORT_SHORT = wont_support()
IGNORED = WONT_SUPPORT | {
    "incremental": False, "global-declarations": False,
    "produce-unsat-cores": False, "produce-difficulty": False, "produce-learned-literals": False,
    "produce-assignments": False,
    "produce-unsat-assumptions": False, "produce-assertions": False,
    "dump-instantiations": False, "dump-unsat-cores": False, "dump-difficulty": False,
    "model-cores": True, "model-u-print": True, "default-function-value-mode": True,
    "output": True, "print-success": False, "print-inst": True, "print-inst-full": False,
    "tlimit": True, "tlimit-per": True, "rlimit": True, "rlimit-per": True,
}
# the short forms among them
IGNORED_SHORT = WONT_SUPPORT_SHORT | {"o": "output", "i": "incremental"}


def used_options(line):
    """The options of a `COMMAND-LINE` the test bed uses: without `IGNORED`."""
    toks, out, i = shlex.split(line), [], 0
    while i < len(toks):
        t = toks[i]
        i += 1
        if t.startswith("--"):
            name = t[2:].split("=")[0]
            base = name[3:] if name.startswith("no-") and name[3:] in IGNORED else name
            if base in IGNORED:
                if "=" not in t and IGNORED[base] and not name.startswith("no-"):
                    i += 1
                continue
        elif len(t) == 2 and t[0] == "-" and t[1] in IGNORED_SHORT:
            if IGNORED[IGNORED_SHORT[t[1]]]:
                i += 1
            continue
        elif re.fullmatch(r"-[A-Za-z]{2,}", t):
            # grouped Boolean short options (`-qm`)
            t = "-" + "".join(c for c in t[1:] if c not in IGNORED_SHORT)
            if t == "-":
                continue
        out.append(t)
    return " ".join(shlex.quote(t) for t in out)


SET_OPTION = re.compile(r"\(set-option\s+:([A-Za-z0-9_-]+)\s+[^()]*?\)")


def input_file(base, f, inputs=INPUTS):
    """The input of the regression `f` the solvers run on: the file, or a copy
    without the `set-option`s of `IGNORED`."""
    text = (base / f).read_text(errors="replace")
    if not any(m.group(1) in IGNORED for m in SET_OPTION.finditer(text)):
        return str(base / f)
    out = inputs / f
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(SET_OPTION.sub(lambda m: "" if m.group(1) in IGNORED else m.group(0), text))
    return str(out)


# commands that a single-query script may have, besides its one check-sat
COMMANDS = {
    "set-logic", "set-info", "set-option", "declare-sort", "define-sort", "declare-fun", "declare-const",
    "define-fun", "define-const", "define-fun-rec", "define-funs-rec", "declare-datatype", "declare-datatypes",
    "assert", "check-sat", "exit", "echo", "get-model", "get-value", "get-assignment", "get-info", "get-option",
    "get-proof", "get-unsat-core", "get-unsat-assumptions", "get-assertions", "declare-codatatype",
    "declare-codatatypes", "get-difficulty", "get-learned-literals", "get-unsat-core-lemmas",
    "declare-heap", "declare-pool", "simplify", "include", "get-timeout-core", "block-model",
}
TOKEN = re.compile(r';[^\n]*|"(?:[^"]|"")*"|\|[^|]*\||[()]|[^\s()"|;]+')


def tokens(s):
    return [t for t in TOKEN.findall(s) if not t.startswith(";")]


def commands(toks):
    """The names of the top-level commands."""
    out, depth = [], 0
    for i, t in enumerate(toks):
        if t == "(":
            if depth == 0:
                out.append(toks[i + 1] if i + 1 < len(toks) else "")
            depth += 1
        elif t == ")":
            depth -= 1
    return out


def expected(s):
    """The answer of the single query that the file states: `EXPECT`, else `:status`."""
    exp = [e for e in re.findall(r"^[;%] *EXPECT: *(\S+)", s, re.M) if e in ("sat", "unsat", "unknown")]
    st = re.findall(r"\(set-info\s+:status\s+(sat|unsat)\s*\)", s)
    if len(exp) == 1 and exp[0] != "unknown":
        return exp[0]
    if not exp and len(st) == 1:
        return st[0]
    return "-"


def option_variants(s):
    """One run per distinct command line after removing ignored options."""
    lines = re.findall(r"^[;%]\s*COMMAND-LINE:(.*)$", s, re.M) or [""]
    return dict.fromkeys(used_options(line) for line in lines)


def limited():
    resource.setrlimit(resource.RLIMIT_AS, (MEMORY, MEMORY))
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))


def run(cmd, timeout):
    """(status, stdout, stderr, seconds)"""
    t0 = time.monotonic()
    try:
        r = subprocess.run(cmd, capture_output=True, timeout=timeout, preexec_fn=limited)
        return r.returncode, r.stdout.decode(errors="replace"), r.stderr.decode(errors="replace"), time.monotonic() - t0
    except subprocess.TimeoutExpired:
        return None, "", "", timeout


def candidates(base):
    """(tests, why) the single-query inputs of the lists, and the counts of the others."""
    why = collections.Counter()
    out = []
    s = (base / "CMakeLists.txt").read_text()
    for d in (0, 1, 2):
        m = re.search(r"set\(regress_%d_tests(.*?)^\)" % d, s, re.S | re.M)
        for f in re.findall(r"^\s*(regress\S+)", m.group(1), re.M):
            if not f.endswith(".smt2"):
                why["not smt2"] += 1
                continue
            if not (base / f).exists():
                why["listed but missing"] += 1
                continue
            text = (base / f).read_text(errors="replace")
            toks = tokens(text)
            cmds = commands(toks)
            if cmds.count("check-sat") != 1 or any(c not in COMMANDS for c in cmds):
                why["not a single query"] += 1
            elif set(re.findall(r"^; REQUIRES:\s*(\S+)", text, re.M)) & NOT_SAFE:
                why["not in a safe build (REQUIRES)"] += 1
            elif any(a == "(" and b == "set-option" and c.removeprefix(":") in NOT_SAFE_OPTIONS
                     for a, b, c in zip(toks, toks[1:], toks[2:])):
                why["sets an option outside safe mode"] += 1
            elif expected(text) not in ("sat", "unsat"):
                why["no expected answer (EXPECT or :status)"] += 1
            else:
                for opts in option_variants(text):
                    if any(t.startswith("--") and t[2:].split("=", 1)[0].removeprefix("no-") in NOT_SAFE_OPTIONS
                           for t in shlex.split(opts)):
                        why["sets an option outside safe mode"] += 1
                        continue
                    out.append((f, opts, expected(text)))
    return out, why


def key(f, opts):
    """An entry of the test bed: the file, and its options if it has any."""
    return f if not opts else f"{f} {opts}"


def git_revision(path):
    """The checkout's revision, when running from a Git checkout."""
    try:
        result = subprocess.run(["git", "-C", str(path), "rev-parse", "--verify", "HEAD"],
                                capture_output=True, text=True)
    except FileNotFoundError:
        return "unavailable"
    return result.stdout.strip() if result.returncode == 0 else "unavailable"


def warn_unless_pinned_inputs(base):
    """Say on stderr when the regressions in `base` are not those of the pinned cvc5."""
    pin = cvc5pin.load()
    rev = git_revision(base)
    if rev != pin.commit:
        print(f"warning: the regressions in {base} are from cvc5 {rev[:12]}, not {pin.commit[:12]} "
              "(cvc5.toml)", file=sys.stderr)


def compile_list(a):
    base = Path(a.regress)
    cvc5pin.warn_unless_pinned(a.cvc5)
    warn_unless_pinned_inputs(base)
    cands, why = candidates(base)

    def one(c):
        def solve(opts):
            return run([a.cvc5, *opts, *shlex.split(c[1]), input_file(base, c[0])], a.timeout)

        st, out, err, secs = solve(CVC5_OPTS)
        # Safe mode allows one regular option, and the equality engine's is one:
        # a regression with its own runs with cvc5's default engine.
        if st is not None and "cannot set two regular options" in (out + err).lower():
            st, out, err, secs = solve([o for o in CVC5_OPTS if o != EE_MODE])
        if st is None:
            return c, "timeout", secs, ""
        # (a get-value with no models, for want of the regression's options, is no matter)
        out = re.sub(r'\(error "cannot get[^\n]*', "", out)
        m = re.search(r'\(error[^\n]*|^cvc5 (?:interrupted|suffered)[^\n]*|Fatal failure[^\n]*', out + "\n" + err, re.M)
        ans = [l.strip() for l in out.splitlines() if l.strip() in ("sat", "unsat", "unknown")]
        if m or st < 0 or not ans:
            return c, "error", secs, (m.group(0) if m else f"exit {st} {(out + err)[:100]!r}")
        return c, ans[0], secs, ""
    with ThreadPoolExecutor(a.jobs) as ex:
        res = list(ex.map(one, cands))
    errs = collections.Counter()
    rows, conflicts = [], []
    for (f, opts, exp), ans, secs, msg in res:
        if ans == "error":
            why["not in safe mode (cvc5 gives an error)"] += 1
            errs[re.sub(r'".*?"|of kind \S+', lambda m: m.group(0) if m.group(0).startswith("of kind") else "…",
                        msg.replace('(error "', ""))[:110]] += 1
            continue
        if ans in ("sat", "unsat") and exp in ("sat", "unsat") and ans != exp:
            conflicts.append((f, exp, ans))
        rows.append((f, opts, exp, ans, f"{secs:.1f}"))
    ver = subprocess.run([a.cvc5, "--version"], capture_output=True, text=True).stdout.splitlines()[0]
    BED.mkdir(parents=True, exist_ok=True)
    LIST.write_text(f"# {ver}\n# cvc5 inputs {git_revision(base)}\n# timeout {a.timeout}\n# regressions {base}\n"
                    "# file\toptions\texpected\tcvc5 (safe mode)\tseconds\n"
                    + "".join("\t".join(r) + "\n" for r in sorted(rows)))
    print(f"{len(rows)} benchmarks; left out:")
    for k, n in why.most_common():
        print(f"  {n:5}  {k}")
    print("errors:")
    for k, n in errs.most_common(a.show):
        print(f"  {n:5}  {k}")
    print("cvc5:", dict(collections.Counter(r[3] for r in rows)))
    for c in conflicts:
        print("  cvc5 does not give the expected answer:", *c)


def read_list():
    head, rows = {}, []
    for l in LIST.read_text().splitlines():
        if l.startswith("# regressions "):
            head["regress"] = l[len("# regressions "):]
        if not l.startswith("#"):
            p = l.split("\t")
            if len(p) == 4:
                # (the list before options: no options)
                p = [p[0], ""] + p[1:]
            f, opts, exp, ans, secs = p[:5]
            rows.append([key(f, opts), exp, ans, secs, f, opts])
    return head, rows


def classify(f, opts, want, timeout):
    st, out, err, secs = run([str(TELOS), "--solve", *shlex.split(opts), f], timeout)
    if st is None:
        return "timeout", secs, ""
    ans = [l.strip() for l in out.splitlines() if l.strip() in ("sat", "unsat", "unknown")]
    lines = [l for l in err.strip().splitlines() if l.strip()]
    msg = (lines or [""])[-1].replace("\t", " ")
    if st < 0 or "Stack overflow" in err or "out of memory" in err.lower():
        return "crash", secs, msg
    if ans and ans[-1] in ("sat", "unsat"):
        if want == "-":
            return "solved", secs, f"{ans[-1]} (no answer to compare with)"
        return ("solved" if ans[-1] == want else "WRONG"), secs, ans[-1]
    if ans:
        m = re.search(r"\[([a-z\-]+(?:/[a-z\-]+)?)\]", msg)
        return (m.group(1) if m else "unknown"), secs, msg
    if "telos: option:" in msg:
        return "unsupported/option", secs, msg
    for k in ("parse", "operator", "command"):
        if k in msg:
            return f"unsupported/{k}", secs, msg
    return "unsupported/other", secs, msg


def do_run(a):
    if not TELOS.exists():
        sys.exit("error: build telos first: lake build telos")
    head, rows = read_list()
    base = Path(a.regress or head["regress"])
    warn_unless_pinned_inputs(base)
    rows = [r for r in rows if not a.filter or re.search(a.filter, r[0])]
    # the answer to give: the benchmark's (`EXPECT`, or `:status`)
    want = lambda r: r[1]
    with ThreadPoolExecutor(a.jobs) as ex:
        got = list(ex.map(lambda r: classify(input_file(base, r[4]), r[5], want(r), a.timeout), rows))
    new = {r[0]: g for r, g in zip(rows, got)}
    old = read_record()
    if a.update and not a.filter:
        RECORD.write_text(f"# telos {git_revision(ROOT)}\n# cvc5 inputs {git_revision(base)}\n"
                          f"# timeout {a.timeout}\n# jobs {a.jobs}\n# file\tresult\tseconds\tmessage\n" + "".join(
            f"{f}\t{g[0]}\t{g[1]:.1f}\t{g[2][:300]}".rstrip("\t") + "\n"
            for f, g in sorted(new.items())))
    report(rows, {f: (g[0], g[1], g[2]) for f, g in new.items()}, a.show)
    changed = [(f, old[f][0], new[f][0]) for f in new if f in old and old[f][0] != new[f][0]]
    if old:
        print(f"\nagainst the record: {len(changed)} changed")
        for c in changed:
            print("  %s: %s -> %s" % c)
    if any(n[0] in BAD and (f not in old or old[f][0] != n[0]) for f, n in new.items()):
        sys.exit(1)


def check_proof(args, proof_file, timeout, kairos, ethos, times):
    """Return the failure reason, if the printed proof does not check: with
    Kairos if `kairos`, and with Ethos if `ethos` (their paths). Appends to
    `times` the time of each step, as (name, seconds)."""
    status, out, err, secs = run([str(TELOS), "--dump-proofs", *args], timeout)
    times.append(("proof", secs))
    if status is None:
        return "proof export timed out"
    _, start, tail = ("\n" + out).partition("\nunsat\n(\n")
    proof, end, _ = tail.partition("\n)\n")
    if status != 0 or not (start and proof and end):
        detail = (err.strip() or out.strip())[:300]
        return f"proof export failed (exit {status}): {detail}"

    proof_file.write_text(proof + "\n")
    checkers = []
    if kairos:
        checkers.append(("Kairos", [kairos, str(proof_file)]))
    if ethos:
        checkers.append(("Ethos", [ethos, f"--include={SIGNATURE}", str(proof_file)]))
    for name, cmd in checkers:
        status, out, err, secs = run(cmd, timeout)
        times.append((name, secs))
        if status is None:
            return f"{name} timed out"
        if status != 0 or out.strip().split("\n")[-1:] != ["correct"]:
            detail = (err.strip() or out.strip())[-300:]
            return f"{name} did not accept the proof (exit {status}): {detail}"
    return None


def do_check(a):
    if not TELOS.is_file():
        sys.exit("error: build telos first: lake build telos")
    # (built now if it is not, or if it is of another pin)
    kairos = subprocess.run([str(BUILD_KAIROS)], stdout=subprocess.PIPE, text=True,
                            check=True).stdout.strip() if a.proofs else None
    if a.ethos and not (shutil.which(a.ethos) and SIGNATURE.is_file()):
        sys.exit(f"error: no Ethos at {a.ethos}, or no CPC signature at {SIGNATURE}")
    rows = []
    for level in range(a.level + 1):
        for path in sorted((REGRESSIONS / f"regress{level}").rglob("*.smt2")):
            text = path.read_text()
            f = str(path.relative_to(REGRESSIONS))
            want = expected(text)
            if want == "-":
                sys.exit(f"{f}: missing expected sat or unsat answer")
            rows.extend((f, opts, want) for opts in option_variants(text))
    if not rows:
        sys.exit("error: no bundled regressions found")

    answers = proofs = failed = 0
    table = []  # (label, result, answer, telos seconds, [(step, seconds)])
    if a.verbose:
        print(f"{len(rows)} runs of telos {git_revision(ROOT)[:12]} (timeout {a.timeout} s)")
        print(f"{'result':6} {'answer':7} {'telos':>7}  regression  [proof steps]", flush=True)
    with tempfile.TemporaryDirectory() as tmp:
        scratch = Path(tmp)
        proof_file = scratch / "proof.cpc"
        for f, opts, want in rows:
            label = key(f, opts)
            args = [*shlex.split(opts), input_file(REGRESSIONS, f, scratch)]
            status, out, err, secs = run([str(TELOS), "--solve", *args], a.timeout)
            times = []
            if status is None:
                failure = f"timed out expecting {want}"
            elif status != 0 or out.strip() != want:
                failure = f"expected {want}, got {out.strip()!r} (exit {status})"
                if err.strip():
                    failure += f": {err.strip()[:300]}"
            else:
                answers += 1
                failure = None
                if (a.proofs or a.ethos) and want == "unsat":
                    failure = check_proof(args, proof_file, a.timeout, kairos, a.ethos, times)
                    if failure is None:
                        proofs += 1
            answer = "timeout" if status is None else (out.strip().split("\n")[0] or f"exit {status}")
            result = "ok" if failure is None else "FAIL"
            table.append((label, result, answer, secs, times))
            if a.verbose:
                steps = " ".join(f"{n} {s:.2f}s" for n, s in times)
                print(f"{result:6} {answer[:7]:7} {secs:6.2f}s  {label}" + (f"  [{steps}]" if steps else ""),
                      flush=True)
            if failure is not None:
                print(f"{label}: {failure}", file=sys.stderr, flush=True)
                failed += 1
    answers_result = f"Solver regressions: {answers}/{len(rows)} expected answers"
    results = [answers_result]
    if a.proofs or a.ethos:
        expected_proofs = sum(want == "unsat" for _, _, want in rows)
        checkers = " and ".join(n for n, on in (("Kairos", a.proofs), ("Ethos", a.ethos)) if on)
        results.append(f"{checkers} accepted {proofs}/{expected_proofs} printed proofs")
    total = sum(r[3] for r in table)
    results.append(f"telos solving time: {total:.1f} s in all")
    if a.verbose:
        slowest = sorted(table, key=lambda r: -r[3])[:5]
        print("slowest: " + ", ".join(f"{r[0]} {r[3]:.2f}s" for r in slowest))
    print("\n".join(results))
    if summary := os.environ.get("GITHUB_STEP_SUMMARY"):
        with Path(summary).open("a") as f:
            f.write("### Bundled solver regressions\n\n"
                    f"- Telos revision: `{git_revision(ROOT)}`\n"
                    f"- Logos revision: `{git_revision(LOGOS_PACKAGE)}`\n"
                    + "".join(f"- {r}\n" for r in results))
            if a.verbose:
                f.write("\n<details><summary>Every run</summary>\n\n"
                        "| result | answer | telos | regression | proof steps |\n"
                        "|---|---|---:|---|---|\n")
                for label, result, answer, secs, times in table:
                    steps = ", ".join(f"{n} {s:.2f} s" for n, s in times)
                    f.write(f"| {'✅' if result == 'ok' else '❌'} | {answer} | {secs:.2f} s | "
                            f"`{label}` | {steps} |\n")
                f.write("\n</details>\n\n")
    if failed:
        sys.exit(1)


def read_record():
    if not RECORD.exists():
        return {}
    out = {}
    for l in RECORD.read_text().splitlines():
        if not l.startswith("#"):
            f, r, s, *m = l.split("\t")
            out[f] = (r, float(s), m[0] if m else "")
    return out


def family(f):
    """The part of cvc5 a regression tests: its directory."""
    p = f.split("/")
    return p[1] if len(p) > 2 else "(top)"


def table(rows, res, key):
    tot, ok, cv = collections.Counter(), collections.Counter(), collections.Counter()
    for r in rows:
        k = key(r)
        tot[k] += 1
        ok[k] += res[r[0]][0] == "solved"
        cv[k] += r[2] in ("sat", "unsat")
    for k, n in sorted(tot.items(), key=lambda x: -x[1]):
        print(f"  {k:22} {ok[k]:5} / {n:<5} {100 * ok[k] / n:5.1f}%   (cvc5 {cv[k]})")


def report(rows, res, show):
    rows = [r for r in rows if r[0] in res]
    n = len(rows)
    ok = sum(res[r[0]][0] == "solved" for r in rows)
    cv = [r for r in rows if r[2] in ("sat", "unsat")]
    okcv = sum(res[r[0]][0] == "solved" for r in cv)
    print(f"solved: {ok} of {n} ({100 * ok / max(n, 1):.1f}%); cvc5 solves {len(cv)}, of which telos {okcv} "
          f"({100 * okcv / max(len(cv), 1):.1f}%)")
    print("by level:")
    table(rows, res, lambda r: r[0].split("/")[0])
    print("by directory:")
    table(rows, res, lambda r: family(r[0]))
    print("by cvc5's answer:")
    table(rows, res, lambda r: r[2])
    print("the others:")
    counts = collections.Counter(res[r[0]][0] for r in rows)
    for k, c in counts.most_common():
        if k != "solved":
            print(f"  {c:5}  {k}{'  !!' if k in BAD else ''}")
            msgs = collections.Counter(re.sub(r"^.*?telos: ", "", res[r[0]][2])[:130] for r in rows if res[r[0]][0] == k)
            for m, i in msgs.most_common(show):
                print(f"            {i:4}  {m}")


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    c = sub.add_parser("compile")
    c.add_argument("--cvc5", required=True)
    c.add_argument("--regress", required=True)
    r = sub.add_parser("run")
    r.add_argument("--regress")
    r.add_argument("--update", action="store_true", help="record the results")
    r.add_argument("--filter", help="only the files that match this regular expression")
    ck = sub.add_parser("check", help="run the bundled solver regressions")
    ck.add_argument("--level", type=int, choices=(0, 1, 2), default=2, help="highest regression level to run")
    ck.add_argument("--proofs", action="store_true", help="check printed unsat proofs with Kairos")
    ck.add_argument("--ethos", metavar="PATH", help="check printed unsat proofs with this Ethos too")
    ck.add_argument("-v", "--verbose", action="store_true",
                    help="print each run: its result, answer and times")
    ck.add_argument("--timeout", type=int, default=20)
    p = sub.add_parser("report")
    for q in (c, r, p):
        q.add_argument("--show", type=int, default=4, help="messages to print per result")
    for q in (c, r):
        q.add_argument("--timeout", type=int, default=20)
        q.add_argument("--jobs", type=int, default=max(1, (os.cpu_count() or 2) // 2))
    a = ap.parse_args()
    if a.cmd == "compile":
        compile_list(a)
    elif a.cmd == "run":
        do_run(a)
    elif a.cmd == "check":
        do_check(a)
    else:
        report(read_list()[1], read_record(), a.show)


if __name__ == "__main__":
    main()
