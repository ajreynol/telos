#!/usr/bin/env python3
"""Regression checks for source accounting and the runtime dependency audit.

The compiler test runs when the pinned Lean/Logos build is available; the
remaining tests need only Python and also run in the hygiene CI job.
"""

import importlib.util
import json
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

from lean_inventory import (
    ROOT, category_of, imports, inline_proof_lines, logos_spec_modules, mask_comments, module_path,
)

spec = importlib.util.spec_from_file_location("logos_runtime", ROOT / "scripts/logos-runtime.py")
runtime = importlib.util.module_from_spec(spec)
spec.loader.exec_module(runtime)


def telos_imports(*roots):
    """Follow source imports, including dependencies erased by the compiler."""
    seen = set()
    pending = list(roots)
    while pending:
        module = pending.pop()
        if module in seen:
            continue
        seen.add(module)
        for dep in imports(ROOT / module_path(module)):
            yield module, dep
            if dep == "Telos" or dep.startswith("Telos."):
                pending.append(dep)


class InventoryTests(unittest.TestCase):
    def test_comments_strings_and_positions(self):
        text = 'def s := "-- /- \\" -/" -- comment\n/- outer\n /- nested -/\n-/ def x := 1\n'
        masked = mask_comments(text)
        self.assertEqual(len(masked), len(text))
        self.assertIn('"-- /- \\" -/"', masked)
        self.assertNotIn("comment", masked)
        self.assertNotIn("nested", masked)
        self.assertEqual([i for i, c in enumerate(text) if c == "\n"],
                         [i for i, c in enumerate(masked) if c == "\n"])
        self.assertEqual(sum(bool(line.strip()) for line in masked.splitlines()), 2)

    def test_theorems_in_runtime_files(self):
        text = ('namespace Demo\n'
                'def x := "theorem fake : True := by trivial"\n'
                '@[simp] theorem ok : x = x := by\n'
                '  rfl\n'
                'def next := 1\n'
                'private theorem last : next = 1 := rfl')
        self.assertEqual(inline_proof_lines(text), {2, 3, 5})
        self.assertEqual(inline_proof_lines('theorem t : True := by trivial\nend Demo\n'), {0})
        self.assertEqual(inline_proof_lines('@[simp]\ntheorem t : True := by trivial\n@[inline]\ndef d := 1\n'), {0, 1})

    def test_raw_strings_and_quote_characters(self):
        text = '''def quote := '"' -- comment
def raw := r#"a " /- literal -/ -- literal"# -- comment
/- actual comment -/
'''
        masked = mask_comments(text)
        self.assertNotIn("comment", masked)
        self.assertIn('/- literal -/ -- literal', masked)
        self.assertEqual(sum(bool(line.strip()) for line in masked.splitlines()), 2)

    def test_category_boundaries(self):
        self.assertEqual(category_of("verification/TelosProofs/Core/Spec.lean"), "spec")
        self.assertEqual(category_of("Telos/Core/Profile.lean"), "solver")
        self.assertEqual(category_of("profiling/Profile.lean"), "support")
        self.assertEqual(category_of("Telos/Solver/Theory/Model.lean"), "solver")
        self.assertEqual(category_of("verification/TelosProofs/Solver/Theory/Model.lean"), "proofs")
        self.assertEqual(category_of("TelosTests/Bool.lean"), "support")
        self.assertEqual(category_of("ReaderCheck/Logos.lean"), "support")
        self.assertIsNone(category_of("NewUnclassified.lean"))

    def test_transitive_spec_dependency_and_cycle(self):
        def row(module, caller, target, callee):
            return dict(module=module, caller=caller, target_module=target,
                        callee=callee, line=1, form="application")
        rows = [row("Telos.Solver.Example", "solve", "Cpc.Logos", "check"),
                row("Cpc.Logos", "check", "Cpc.Logos", "helper"),
                row("Cpc.Logos", "helper", "Cpc.Logos", "check"),
                row("Cpc.Logos", "helper", "Cpc.SmtTyping", "typeof"),
                row("Telos.Core.Node.ToEo", "translate", "Cpc.SmtTyping", "typeof")]
        data = runtime.analyze(rows, {"Cpc.SmtTyping"}, "solver")
        self.assertEqual(data["logos_sites"], 1)
        self.assertEqual(data["spec_boundary_sites"], 1)
        self.assertEqual(data["spec_boundary"][0]["path"], ["solve", "check", "helper", "typeof"])
        self.assertEqual(runtime.analyze(rows, {"Cpc.SmtTyping"}, "all")["logos_sites"], 2)
        self.assertEqual(runtime.analyze(rows[:3], {"Cpc.SmtTyping"}, "solver")["spec_boundary_sites"], 0)

    def test_main_excludes_translation_and_command_specs(self):
        specs = {"Telos.Core.Node.ToEo", "Telos.Core.Node.TypeToEo",
                 "Telos.Core.Node.SmtTypeFast", "Telos.Core.Node.TypeRules",
                 "Telos.Core.Native.SmtGen", "Telos.Core.Step.StaticCommands"}
        allowed = {("Telos.Core.RuleNames", "Cpc.Logos"), ("Telos.Core.Sexp", "Logos.Sexp")}
        for module, dep in telos_imports("Main"):
            self.assertNotIn(dep, specs, f"{module} imports {dep}")
            if dep.split(".")[0] in ("Cpc", "Logos"):
                self.assertIn((module, dep), allowed)

    def test_native_checks_have_no_logos_import_path(self):
        theories = (".".join(p.relative_to(ROOT).with_suffix("").parts)
                    for p in (ROOT / "Telos/Core/Theory").rglob("*.lean"))
        for module, dep in telos_imports("Telos.Core.Step.Certified", *theories):
            self.assertNotIn(dep.split(".")[0], ("Cpc", "Logos"), f"{module} imports {dep}")

    def test_main_reaches_terms_via_helpers(self):
        rows = [
            dict(module="Main", caller="main", target_module="Telos.Frontend.Example", callee="print"),
            dict(module="Telos.Frontend.Example", caller="print", target_module="Telos.Core.Example",
                 callee="emit"),
            dict(module="Telos.Core.Example", caller="emit", callee="Eo.Term.Boolean", term_use="on terms"),
            dict(module="Telos.Core.Example", caller="unused", callee="Eo.Term.Boolean", term_use="on terms"),
        ]
        data = runtime.analyze(rows, set(), "solver")
        self.assertEqual(data["main_term_paths"], [["main", "print", "emit"]])

    def test_replay_counts_entry_sites_by_file(self):
        api = "Telos.Core.Step.Certified"
        checker = "TelosTests.Check.FastCheck"

        def row(module, callee, target=api, caller="example"):
            return dict(module=module, caller="Telos." + caller, target_module=target,
                        callee="Telos." + callee, line=20, form="application")

        call = row("Telos.Rewriter.Example", "applyCmds")
        rows = [call, call, {**call, "term_use": "on terms"},
                row("Telos.Preprocess.Example", "applyCmdsTo._redArg"),
                row("Telos.Solver.Example", "FastCheck.runFromEmpty", checker),
                row("Telos.Solver.Example", "FastCheck.invoke", checker),
                row(checker, "FastCheck.invoke", checker, "FastCheck.run"),
                row("Telos.Rewriter.Example", "other"),
                row(api, "applyRule"),
                row(api, "applyCmdsToFormula", caller="applyCmdsTo"),
                row(api, "FastCheck.runFromEmpty", checker, "applyCmds"),
                row(checker, "FastCheck.run", checker, "FastCheck.runFromEmpty"),
                row("Telos.Frontend.Example", "FastCheck.run", checker),
                {**call, "module": "Telos.Frontend.Example", "term_use": "on terms"}]
        data = runtime.analyze(rows, set(), "solver")
        self.assertEqual(data["logos_sites"], 0)
        self.assertEqual(data["replay_sites"], 7)
        self.assertEqual(runtime.baseline_counts(data)[runtime.TERMS]["front end"], 1)
        self.assertEqual(runtime.baseline_counts(data)[runtime.REPLAY], {
            "Telos/Core/Step/Certified.lean": 1, "Telos/Frontend/Example.lean": 1,
            "Telos/Preprocess/Example.lean": 1, "Telos/Rewriter/Example.lean": 2,
            "Telos/Solver/Example.lean": 2,
        })

    @unittest.skipUnless(shutil.which("lake") and all(
        (ROOT / ".lake/build/lib/lean/Telos/Core/Node" / (name + ".olean")).is_file()
        for name in ("KindTy", "TypeToEo")), "requires the compiled typing modules")
    def test_typing_layer_has_no_logos_runtime_references(self):
        output = subprocess.check_output(
            ["lake", "env", "lean", "--run", "scripts/LogosRuntime.lean",
             "Telos.Core.Node.KindTy", "Telos.Core.Node.TypeToEo"],
            cwd=ROOT, text=True)
        rows = [json.loads(line) for line in output.splitlines()]
        self.assertTrue(any(r["module"] == "Telos.Core.Node.KindTy" for r in rows))
        # Include the cached sort metadata in TypeNode, which the normal
        # solver baseline excludes as specification code, and all helpers.
        data = runtime.analyze(rows, logos_spec_modules(), "all")
        self.assertEqual(data["logos"], [])

    @unittest.skipUnless(shutil.which("lake") and
                         (ROOT / ".lake/packages/Cpc/.lake/build/lib/lean/Cpc/SmtTranslate.olean").is_file(),
                         "requires the pinned Lean/Logos build")
    def test_compiler_erases_proofs_and_keeps_function_arguments(self):
        with tempfile.TemporaryDirectory(prefix="telos-inventory-") as tmp:
            root = Path(tmp)
            # A separate Main module avoids shadowing the Telos package root
            # in Lean's search path while exercising an audited module name.
            # It imports Logos only: telos's `@[csimp]` lemmas would replace
            # the references to Logos's functions.
            source = root / "Main.lean"
            source.write_text('''import Cpc.SmtTranslate
import Cpc.Logos
namespace Telos.AuditFixture
@[noinline] def direct (t : Eo.Term) := Smtm.__smtx_typeof (__eo_to_smt t)
theorem proofOnly (t : Eo.Term) : Smtm.__smtx_typeof (__eo_to_smt t) = Smtm.__smtx_typeof (__eo_to_smt t) := rfl
@[noinline] def higher (ts : List Smtm.SmtTerm) := ts.map Smtm.__smtx_typeof
@[noinline] def implicitDecision (t : Eo.Term) := decide (t = Eo.Term.Boolean true)
@[noinline] def constructorOnly := Eo.Term.Boolean true
@[noinline] def typeOnly := Smtm.SmtType.Bool
@[noinline] def ruleOnly := Eo.CRule.refl
end Telos.AuditFixture
''')
            compiled = subprocess.run(["lake", "env", "lean", "--root=" + tmp,
                                       "-o", str(source.with_suffix(".olean")), str(source)],
                                      cwd=ROOT, capture_output=True, text=True)
            self.assertEqual(compiled.returncode, 0, compiled.stdout + compiled.stderr)
            # The requested executable must win over any other Main.olean
            # on Lake's path, including Telos's and the standalone checker.
            output = subprocess.check_output(
                ["lake", "env", "lean", "--run", "scripts/LogosRuntime.lean",
                 "--main-dir", tmp, "Main"], cwd=ROOT, text=True)
            rows = [json.loads(line) for line in output.splitlines()]
            terms = [r for r in rows if r["module"] == "Main" and "term_use" in r]
            own = [r for r in rows if r["module"] == "Main" and "term_use" not in r]
            self.assertTrue(own)
            self.assertFalse(any("proofOnly" in r["caller"] for r in own + terms))
            self.assertFalse(any("constructorOnly" in r["caller"] for r in own))
            # building a Logos term, or matching on one, is a use of Logos terms
            self.assertTrue(any("constructorOnly" in r["caller"] for r in terms))
            self.assertTrue(any("typeOnly" in r["caller"] for r in terms))
            self.assertTrue(any("ruleOnly" in r["caller"] and r["term_use"] == "identifier"
                                for r in terms))
            reached = [path[0] for path in runtime.analyze(rows, set(), "solver")["main_term_paths"]]
            self.assertTrue(any("constructorOnly" in name for name in reached))
            self.assertTrue(any("typeOnly" in name for name in reached))
            self.assertFalse(any("ruleOnly" in name for name in reached))
            self.assertTrue(any("implicitDecision" in r["caller"] for r in terms))
            self.assertTrue(any(r["callee"] == "__eo_to_smt" for r in own))
            self.assertTrue(any("higher" in r["caller"] and r["callee"] == "Smtm.__smtx_typeof" for r in own))
            self.assertTrue(any("implicitDecision" in r["caller"] for r in own))
            self.assertTrue(all(0 <= r["line"] <= len(source.read_text().splitlines()) for r in own))


if __name__ == "__main__":
    unittest.main()
