#!/usr/bin/env python3
"""Inventory runtime references to Logos and check the solver/TCB boundary.

Uses the pinned Lean compiler's saved base LCNF: proof-erased, after early
simplification/specialization. Counts static application/reference sites in all compiled
production declarations, including implicit instances and compiler helpers.
These are neither source-token counts nor dynamic execution counts. Unused
compiled definitions are included. Constructors, types and theorem bodies are
excluded. Applications through variables cannot be resolved by this inventory;
named function references passed to them are counted where they are supplied.
Library code that Lean specialized while compiling a Logos module (a map with
String keys, made for Logos's parser and reused by telos) is not Logos code: it
is not counted, but the Logos functions it calls are, as its caller's.

CI checks Logos references by purpose for both solving and the front end
(including proof export). It also counts declarations that handle Logos terms
and types by area and calls to Telos's CPC replay helpers by caller file.
For Main, trace named references to uses of terms and types separately from
uses of CPC rule and operator identifiers. A single site
can serve many rules. --check-baseline fails when a count increases. After
removing sites, record the lower counts with --update-baseline.

By default builds all production Lean modules first (no verification/Mathlib
build), then reports calls from category (2). --scope all also reports callers
in category (1). --check-no-spec fails on calls from (2) into Telos's TCB/spec
or Logos's specification, including paths through Logos's checker/helpers.
Shared datatype constructors are allowed; functions in TCB files are not.
"""

import argparse
from collections import Counter, defaultdict, deque
import json
import re
import subprocess
import sys

from lean_inventory import (
    ROOT, category_of, lean_files, logos_spec_modules, module_path,
)

BASELINE = ROOT / "scripts/logos-runtime-baseline.json"
FRONT_END = "front end and proof printing"
TERMS = "Logos terms"
REPLAY = "CPC replay"
REPLAY_API = {
    "Telos.applyCmds", "Telos.applyCmdsTo", "Telos.applyCmdsToFormula", "Telos.applyRule",
    "Telos.instDecidableProvesEq", "Telos.runFromEmpty",
    "Telos.FastCheck.runFromEmpty", "Telos.FastCheck.run", "Telos.FastCheck.invoke",
}


def is_logos(module: str) -> bool:
    return module in {"Cpc", "Logos"} or module.startswith(("Cpc.", "Logos."))


def is_spec(module: str, logos_spec: set[str]) -> bool:
    return module in logos_spec or category_of(module_path(module)) == "spec"


def purpose(row: dict) -> str:
    module, name = row["target_module"], row["callee"]
    if module == "Cpc.SmtTranslate":
        return "SMT translation (spec)"
    if module == "Cpc.SmtTyping":
        return "SMT typing (spec)"
    if module == "Cpc.SmtEval":
        return "native primitives (spec)"
    if module in {"Cpc.SmtModel", "Cpc.Spec"}:
        return "model semantics (spec)"
    if module in {"Cpc.TranslationChecks", "Cpc.CmdTranslation"}:
        return "translation side-condition checks"
    if module in {"Cpc.Api", "Cpc.Diagnostics"}:
        return "proof checking API"
    if module in {"Cpc.LogosTerm", "Cpc.SmtSyntax"}:
        return "datatype helpers (spec): " + module
    if module == "Cpc.LogosTermOrder":
        return "term ordering"
    if module == "Logos.Sexp":
        return "S-expression parsing/printing"
    if module == "Cpc.Logos":
        if any(part in name for part in ("__eo_invoke", "__eo_state", "__eo_is_refutation",
                                         "__eo_cmd_step_proven", "__eo_push_assume")):
            return "CPC checker/state"
        if any(part in name for part in ("__eo_typeof", "__eo_nil")):
            return "EO typing/nil"
        return "CPC rule programs/helpers"
    if "Parser" in module or "Elab" in module:
        return "parser/elaborator"
    return module  # New APIs remain visible, never silently dropped.


def group(row: dict) -> str:
    """Who calls: solving code, or the front end and proof printing."""
    path = module_path(row["module"])
    if category_of(path) == "spec":
        return "TCB/spec"
    if path == "Main.lean" or path.startswith(("Telos/Frontend/", "Telos/Core/Proof/")):
        return FRONT_END
    return "solving"


def term_area(module: str) -> str:
    """What the code that uses Logos terms is for, by its module."""
    path = module_path(module)
    if category_of(path) == "spec":
        return "TCB/spec: the translation"
    if path == "Main.lean" or path.startswith("Telos/Frontend/"):
        return "front end"
    if path.startswith("Telos/Core/Proof/"):
        return "proof printing"
    if path.startswith(("Telos/Core/Native/", "Telos/Core/Check/", "Telos/Core/LogosNative")):
        return "term machinery: checker, copies of Logos functions"
    if path == "Telos/Core/Node/OfEo.lean":
        return "reading terms back into nodes"
    if path.startswith("Telos/Core/Node/") or path == "Telos/Core/RuleNames.lean":
        return "typing and term helpers"
    if path.startswith("Telos/Solver/Theory/Model"):
        return "model building"
    if path.startswith("Telos/Solver/"):
        return "solver certificates"
    return "rewriter and preprocessing steps"


def source_decl(name: str) -> str:
    """The source declaration of a compiled one: without the names Lean adds
    for specializations, lambdas, matchers and boxed or closed forms."""
    if "._at_." in name:
        name = name.split("._at_.")[-1]
    name = re.sub(r"^_private\.[A-Za-z0-9_.]*?\.0\.", "", name)
    for _ in range(3):
        name = re.sub(r"\.(spec_\d+|_lambda_\d+|_lam_\d+|_elam_\d+|_redArg|_closed_\d+|_closed|"
                      r"match_\d+|_boxed|_override|_unsafe_rec)$", "", name)
    return name


def is_replay(row: dict) -> bool:
    """Count entry into the replay API, not calls within its implementation."""
    if row["target_module"] not in {"Telos.Core.Step.Certified", "Telos.Core.Check.FastCheck"}:
        return False
    return (source_decl(row["callee"]) in REPLAY_API
            and source_decl(row["caller"]) not in REPLAY_API)


def replay_counts(rows: list[dict]) -> dict[str, int]:
    return dict(sorted(Counter(module_path(r["module"]) for r in rows).items()))


def term_places(rows: list[dict]) -> dict[str, dict[str, set[str]]]:
    """By area, by module, the source declarations that use Logos terms."""
    places: dict[str, dict[str, set[str]]] = defaultdict(lambda: defaultdict(set))
    for row in rows:
        places[term_area(row["module"])][row["module"]].add(source_decl(row["caller"]))
    return places


def term_counts(places) -> dict[str, int]:
    return {area: sum(len(ds) for ds in mods.values()) for area, mods in sorted(places.items())}


def by_purpose(rows: list[dict]) -> dict[str, dict[str, int]]:
    counts: dict[str, dict[str, int]] = defaultdict(dict)
    for (g, p), n in sorted(Counter((r["group"], r["purpose"]) for r in rows).items()):
        counts[g][p] = n
    return dict(counts)


def paths_to(reverse, targets: set[str]) -> dict[str, list[str]]:
    """One shortest named-reference path to a target, including cycles."""
    paths = {name: [name] for name in targets}
    todo = deque(sorted(paths))
    while todo:
        callee = todo.popleft()
        for caller in sorted(reverse[callee]):
            if caller not in paths:
                paths[caller] = [caller] + paths[callee]
                todo.append(caller)
    return paths


def analyze(rows: list[dict], logos_spec: set[str], scope: str) -> dict:
    main = {r["caller"] for r in rows if r["module"] == "Main"}
    term_rows = [r for r in rows if "term_use" in r]
    rows = [r for r in rows if "term_use" not in r]
    reverse = defaultdict(set)
    for row in rows:
        reverse[row["callee"]].add(row["caller"])
    paths = paths_to(reverse, {r["callee"] for r in rows if is_spec(r["target_module"], logos_spec)})
    # Follow through the specification and unused-by-default helpers too.
    terms = paths_to(reverse, {r["caller"] for r in term_rows if r["term_use"] != "identifier"})
    main_paths = [terms[name] for name in sorted(main & terms.keys())]
    logos, library, boundary, replay = [], [], [], []
    for row in rows:
        category = category_of(module_path(row["module"]))
        if category not in {"solver", "spec"}:
            continue
        if scope == "all" or category == "solver":
            if is_logos(row["target_module"]):
                logos.append({**row, "category": category, "purpose": purpose(row), "group": group(row)})
            elif "specialized_in" in row:
                library.append(row)
        if category != "solver":
            continue
        if is_replay(row):
            replay.append(row)
        direct = is_spec(row["target_module"], logos_spec)
        via_logos = is_logos(row["target_module"]) and row["callee"] in paths
        if direct or via_logos:
            boundary.append({**row, "path": [row["caller"]] + paths[row["callee"]],
                             "boundary": "direct" if direct else "via Logos"})
    return {"metric": "static base-LCNF application/reference sites (proof-erased)",
            "scope": scope, "logos_sites": len(logos), "logos": logos,
            "by_purpose": by_purpose(logos),
            "replay_sites": len(replay), "replay": replay,
            "library_specialization_sites": len(library), "library_specializations": library,
            "spec_boundary_sites": len(boundary), "spec_boundary": boundary,
            "main_term_paths": main_paths,
            "term_places": {area: {m: sorted(ds) for m, ds in sorted(mods.items())}
                            for area, mods in sorted(term_places(term_rows).items())}}


def report(data: dict, *, symbols: bool, files: bool, sites: bool):
    rows = data["logos"]
    print("Logos runtime references: " + data["metric"])
    print("Callers: " + ("(2) solver code" if data["scope"] == "solver" else "(1) TCB/spec and (2) solver code"))
    print("Includes unused compiled definitions; excludes constructors, types and proofs.\n")
    titles = {"solving": "Solving", FRONT_END: "Front end and proof printing "
              "(Main.lean, Telos/Frontend/, Telos/Core/Proof/)", "TCB/spec": "(1) TCB/spec"}
    # Keep both production totals visible at zero.
    for g, title in titles.items():
        if g == "TCB/spec" and g not in data["by_purpose"]:
            continue
        counts = data["by_purpose"].get(g, {})
        print(title + ":")
        for p, count in counts.items():
            print(f"  {p:<52} {count:>7}")
        print(f"  {'total':<52} {sum(counts.values()):>7}")
    print(f"{'TOTAL Logos application/reference sites':<54} {len(rows):>7}")
    print(f"Distinct Logos targets: {len({r['callee'] for r in rows})}")
    print(f"Not counted: {data['library_specialization_sites']} calls of library code that Lean "
          "specialized in Logos's modules.")
    print("\nForms:")
    for form, count in sorted(Counter(r["form"] for r in rows).items()):
        print(f"  {form:<52} {count:>7}")
    if symbols:
        print("\nBy Logos target and form:")
        for (module, name, form), count in sorted(Counter(
                (r["target_module"], r["callee"], r["form"]) for r in rows).items()):
            print(f"  {count:>6}  {name} [{module}; {form}]")
    if files:
        print("\nBy caller file:")
        for module, count in sorted(Counter(r["module"] for r in rows).items()):
            print(f"  {count:>6}  {module_path(module)}")
    print(f"\n{REPLAY} (calls to Telos's checker helpers): {data['replay_sites']} sites")
    if files:
        for path, count in replay_counts(data["replay"]).items():
            print(f"  {count:>6}  {path}")
    places = data["term_places"]
    print(f"\nMain declarations reaching Logos terms or types: {len(data['main_term_paths'])}")
    for path in data["main_term_paths"]:
        print("  " + " -> ".join(path))
    print(f"\n{TERMS}: all compiled declarations using terms, types or identifiers")
    for area, mods in places.items():
        print(f"  {area:<60} {sum(len(ds) for ds in mods.values()):>5} in {len(mods)} files")
    if files:
        print(f"\n{TERMS}, by file:")
        for area, mods in places.items():
            for module, ds in mods.items():
                print(f"  {len(ds):>5}  {module_path(module)}  ({area})")
    boundary = data["spec_boundary"]
    print(f"\n(2) -> (1) dependency check: {'FAIL' if boundary else 'PASS'} ({len(boundary)} sites)")
    for (kind, module), count in sorted(Counter(
            (r["boundary"], r["target_module"]) for r in boundary).items()):
        print(f"  {count:>6}  {kind}: {module}")
    if sites:
        print("\nLogos sites (locations identify the containing declaration):")
        for row in rows:
            print(f"  {module_path(row['module'])}:{row['line']}  {row['caller']} -> {row['callee']} ({row['form']})")
        print(f"\n{REPLAY} sites:")
        for row in data["replay"]:
            print(f"  {module_path(row['module'])}:{row['line']}  {row['caller']} -> {row['callee']}")
        print("\nTCB/spec dependency paths:")
        for row in boundary:
            print(f"  {module_path(row['module'])}:{row['line']}  " + " -> ".join(row["path"]))
        print(f"\n{TERMS}, by declaration:")
        for area, mods in places.items():
            for module, ds in mods.items():
                for d in ds:
                    print(f"  {module_path(module)}  {d}")
    print("\nUse --symbols, --files, --sites or --json for details; --check-no-spec enforces the boundary.")
    print("Named references are followed transitively; dynamic calls through variables are not resolved.")
    print("Early compiler simplification/inlining/specialization can remove or duplicate source calls.")


def baseline_counts(data: dict) -> dict[str, dict[str, int]]:
    counts = by_purpose([r for r in data["logos"] if r["category"] == "solver"])
    counts[REPLAY] = replay_counts(data["replay"])
    counts[TERMS] = term_counts(data["term_places"])
    counts[TERMS]["reachable from Main (excluding identifiers)"] = len(data["main_term_paths"])
    return counts


def check_baseline(data: dict) -> bool:
    current = baseline_counts(data)
    recorded = json.loads(BASELINE.read_text())
    more, fewer = [], []
    for g in sorted(set(current) | set(recorded)):
        for p in sorted(set(current.get(g, {})) | set(recorded.get(g, {}))):
            now, then = current.get(g, {}).get(p, 0), recorded.get(g, {}).get(p, 0)
            if now != then:
                (more if now > then else fewer).append(f"  {g}: {p}: {then} -> {now}")
    if more:
        print("New Logos references, CPC replay sites or uses of Logos terms "
              "(scripts/logos-runtime.py --symbols --sites shows them):")
        print("\n".join(more))
    if fewer:
        print("Record the lower runtime counts with "
              "scripts/logos-runtime.py --update-baseline:")
        print("\n".join(fewer))
    if not more and not fewer:
        print(f"Logos and CPC replay counts match {BASELINE.relative_to(ROOT)}.")
    return not more


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--no-build", action="store_true", help="use existing artifacts (caller must ensure they are current)")
    parser.add_argument("--scope", choices=("solver", "all"), default="solver")
    parser.add_argument("--symbols", action="store_true", help="counts by target function and application form")
    parser.add_argument("--files", action="store_true", help="counts by caller file")
    parser.add_argument("--sites", action="store_true", help="list declarations/locations and spec dependency paths")
    parser.add_argument("--json", action="store_true", help="machine-readable report with all sites")
    parser.add_argument("--check-no-spec", action="store_true", help="exit 1 if solver runtime references reach the TCB/spec")
    parser.add_argument("--check-baseline", action="store_true",
                        help="exit 1 if a Logos reference, term use or CPC replay count exceeds the baseline")
    parser.add_argument("--update-baseline", action="store_true",
                        help="record the current Logos, term use and replay counts as the baseline")
    args = parser.parse_args()
    modules = []
    for path in lean_files(ROOT):
        rel = path.relative_to(ROOT).as_posix()
        if category_of(rel) in {"solver", "spec"} and not rel.startswith("verification/"):
            modules.append(rel.removesuffix(".lean").replace("/", "."))
    try:
        if not args.no_build:
            subprocess.run(["lake", "build", *["+" + m for m in modules]], cwd=ROOT,
                           stdout=sys.stderr, check=True)
        spec = logos_spec_modules()
        result = subprocess.run(
            ["lake", "env", "lean", "--run", "scripts/LogosRuntime.lean",
             "--main-dir", str(ROOT / ".lake/build/lib/lean"), *modules],
            cwd=ROOT, capture_output=True, text=True, check=True,
        )
        rows = [json.loads(line) for line in result.stdout.splitlines() if line.strip()]
        data = analyze(rows, spec, args.scope)
    except (OSError, subprocess.CalledProcessError, ValueError) as error:
        print(f"error: {error}", file=sys.stderr)
        if isinstance(error, subprocess.CalledProcessError):
            print((error.stdout or "") + (error.stderr or ""), file=sys.stderr)
        return 2
    if args.update_baseline:
        BASELINE.write_text(json.dumps(baseline_counts(data), indent=2) + "\n")
        print(f"Recorded {BASELINE.relative_to(ROOT)}.")
        return 0
    if args.check_baseline:
        return 0 if check_baseline(data) else 1
    if args.json:
        print(json.dumps(data, indent=2))
    else:
        report(data, symbols=args.symbols, files=args.files, sites=args.sites)
    return 1 if args.check_no_spec and data["spec_boundary_sites"] else 0


if __name__ == "__main__":
    sys.exit(main())
