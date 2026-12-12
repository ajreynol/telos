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

Sites are grouped by caller: solving, and the front end and proof printing
(Main.lean, Telos/Frontend/, Telos/Core/Proof/), where translating to Logos is
allowed (docs/design.md, Roadmap). --check-baseline fails when a group's count
by purpose is above logos-runtime-baseline.json, that is, on new run-time Logos
calls; after removing some, record the lower counts with --update-baseline.
CI runs it.

By default builds all production Lean modules first (no verification/Mathlib
build), then reports calls from category (2). --scope all also reports callers
in category (1). --check-no-spec fails on calls from (2) into Telos's TCB/spec
or Logos's specification, including paths through Logos's checker/helpers.
Shared datatype constructors are allowed; functions in TCB files are not.
"""

import argparse
from collections import Counter, defaultdict, deque
import json
import subprocess
import sys

from lean_inventory import (
    ROOT, category_of, lean_files, logos_spec_modules, module_path,
)

BASELINE = ROOT / "scripts/logos-runtime-baseline.json"
FRONT_END = "front end and proof printing"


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


def by_purpose(rows: list[dict]) -> dict[str, dict[str, int]]:
    counts: dict[str, dict[str, int]] = defaultdict(dict)
    for (g, p), n in sorted(Counter((r["group"], r["purpose"]) for r in rows).items()):
        counts[g][p] = n
    return dict(counts)


def spec_paths(rows: list[dict], logos_spec: set[str]) -> dict[str, list[str]]:
    """One shortest named-reference path to a spec function, including cycles."""
    reverse = defaultdict(set)
    paths = {}
    for row in rows:
        caller, callee = row["caller"], row["callee"]
        reverse[callee].add(caller)
        if is_spec(row["target_module"], logos_spec):
            paths[callee] = [callee]
    todo = deque(sorted(paths))
    while todo:
        callee = todo.popleft()
        for caller in sorted(reverse[callee]):
            if caller not in paths:
                paths[caller] = [caller] + paths[callee]
                todo.append(caller)
    return paths


def analyze(rows: list[dict], logos_spec: set[str], scope: str) -> dict:
    paths = spec_paths(rows, logos_spec)
    logos, library, boundary = [], [], []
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
        direct = is_spec(row["target_module"], logos_spec)
        via_logos = is_logos(row["target_module"]) and row["callee"] in paths
        if direct or via_logos:
            boundary.append({**row, "path": [row["caller"]] + paths[row["callee"]],
                             "boundary": "direct" if direct else "via Logos"})
    return {"metric": "static base-LCNF application/reference sites (proof-erased)",
            "scope": scope, "logos_sites": len(logos), "logos": logos,
            "by_purpose": by_purpose(logos),
            "library_specialization_sites": len(library), "library_specializations": library,
            "spec_boundary_sites": len(boundary), "spec_boundary": boundary}


def report(data: dict, *, symbols: bool, files: bool, sites: bool):
    rows = data["logos"]
    print("Logos runtime references: " + data["metric"])
    print("Callers: " + ("(2) solver code" if data["scope"] == "solver" else "(1) TCB/spec and (2) solver code"))
    print("Includes unused compiled definitions; excludes constructors, types and proofs.\n")
    titles = {"solving": "Solving", FRONT_END: "Front end and proof printing "
              "(Main.lean, Telos/Frontend/, Telos/Core/Proof/)", "TCB/spec": "(1) TCB/spec"}
    for g in (g for g in titles if g in data["by_purpose"]):
        counts = data["by_purpose"][g]
        print(titles[g] + ":")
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
    boundary = data["spec_boundary"]
    print(f"\n(2) -> (1) dependency check: {'FAIL' if boundary else 'PASS'} ({len(boundary)} sites)")
    for (kind, module), count in sorted(Counter(
            (r["boundary"], r["target_module"]) for r in boundary).items()):
        print(f"  {count:>6}  {kind}: {module}")
    if sites:
        print("\nLogos sites (locations identify the containing declaration):")
        for row in rows:
            print(f"  {module_path(row['module'])}:{row['line']}  {row['caller']} -> {row['callee']} ({row['form']})")
        print("\nTCB/spec dependency paths:")
        for row in boundary:
            print(f"  {module_path(row['module'])}:{row['line']}  " + " -> ".join(row["path"]))
    print("\nUse --symbols, --files, --sites or --json for details; --check-no-spec enforces the boundary.")
    print("Named references are followed transitively; dynamic calls through variables are not resolved.")
    print("Early compiler simplification/inlining/specialization can remove or duplicate source calls.")


def baseline_counts(data: dict) -> dict[str, dict[str, int]]:
    return by_purpose([r for r in data["logos"] if r["category"] == "solver"])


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
        print("New run-time references to Logos (scripts/logos-runtime.py --symbols --sites shows them):")
        print("\n".join(more))
    if fewer:
        print("Fewer run-time references to Logos than recorded; record them with "
              "scripts/logos-runtime.py --update-baseline:")
        print("\n".join(fewer))
    if not more and not fewer:
        print(f"Logos references match {BASELINE.relative_to(ROOT)}.")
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
                        help="exit 1 if a count by purpose of the solver code is above the baseline")
    parser.add_argument("--update-baseline", action="store_true",
                        help="record the solver code's counts by purpose as the baseline")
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
            ["lake", "env", "lean", "--run", "scripts/LogosRuntime.lean", *modules],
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
