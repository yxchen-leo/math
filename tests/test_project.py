"""Offline regression tests for the collection and the draft workflow."""
import contextlib
import io
import json
from pathlib import Path
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
import audit
import catalogue
from new import create
from plan import plan


class CollectionTests(unittest.TestCase):
    def test_repository(self):
        with contextlib.redirect_stdout(io.StringIO()):
            audit.check()

    def test_local_record_and_draft(self):
        with tempfile.TemporaryDirectory() as d:
            r=Path(d)
            fields={"title":"On finite sums", "question":"Example", "summary":"Conditional bound", "area":"Analysis",
                    "author":["Example Author"], "root":r}
            path=create("finite-sums", **fields)
            self.assertEqual(catalogue.records(r), [])
            with self.assertRaises(FileExistsError):
                create("finite-sums", **fields)
            with self.assertRaises(ValueError):
                create("../escape", **fields)
            target=r/"preprints"/"finite-sums"
            target.mkdir(parents=True)
            (target/"result.json").write_bytes((path/"result.json").read_bytes())
            rows=catalogue.records(r)
            self.assertEqual(rows[0]["scope"],"progress")
            generated=catalogue.output(r)
            self.assertIn("finite-sums",generated["CONTENTS.md"])
            self.assertEqual(json.loads(generated["lean/formalization.yaml"])["status"]["main_results"],[])

    def test_empty_and_malformed_meta(self):
        with tempfile.TemporaryDirectory() as d:
            root=Path(d)
            f=root/"formalization.yaml"
            f.write_text("version: v0.4\nversion: v0.4\n", encoding="utf8")
            with self.assertRaises(ValueError):
                audit.load_meta(f)
            with self.assertRaises(ValueError):
                audit.safe(root,"../formalization.yaml")

    def test_module_checks(self):
        with tempfile.TemporaryDirectory() as d:
            root=Path(d)
            f=root/"lean"/"Math.lean"
            f.parent.mkdir()
            for text in ("import Mathlib", "module\nimport ComparatorChallenges.Demo",
                         "module\npublic import Mathlib\ntheorem sample : True := by sorry",
                         "module\n"+"-- next\n"*10_000):
                f.write_text(text,encoding="utf8")
                with self.assertRaises(ValueError):
                    audit.sources(root,[f])
            f.write_text("module\npublic import Mathlib\n",encoding="utf8")
            graph,_,_=audit.sources(root,[f])
            self.assertEqual(graph,{"Math":["Mathlib"]})
            with self.assertRaises(ValueError):
                audit.reach({"Math":["Math.Tools"],"Math.Tools":["Math"]},"Math")

    def test_exact_dependencies(self):
        with tempfile.TemporaryDirectory() as d:
            root = Path(d)
            f = root / "lean" / "Math.lean"
            f.parent.mkdir()
            f.write_text("module\npublic meta import Mathlib\nimport all Mathlib.Data.Real.Basic\n",
                         encoding="utf8")
            graph, _, _ = audit.sources(root, [f])
            self.assertEqual(graph["Math"], ["Mathlib", "Mathlib.Data.Real.Basic"])

    def test_qualified_names(self):
        from check_imports import groups
        declarations = set(groups()["Math"])
        for expected in ("OMA.S_mo_176987.solution", "OMA.S_mo_441947.solution",
                         "OMA.S_oeis_a076823.solution", "OMA.S_mo_484017.disproof", "OMA.disproof"):
            self.assertIn(expected, declarations)
        self.assertNotIn("OMA.solution", declarations)

    def test_comparison_identities(self):
        entries = [row for row in catalogue.records() if row.get("lean") and row["status"]!="withdrawn"]
        keys = [Path(row["lean"]["config"]).stem for row in entries]
        urls = [plan(key, "example/math")["identity_lookup"] for key in keys]
        self.assertEqual(len(urls),len(set(urls)))
        for key in keys:
            info=plan(key)
            self.assertNotIn("existing_id",info)
            self.assertNotIn("authorization_relationship",info)
            self.assertEqual(info["project_path"],"lean")
            self.assertTrue(info["formalization_metadata_path"].endswith("/formalization.yaml"))
        with self.assertRaises(ValueError):
            plan("../unknown")
        with self.assertRaises(ValueError):
            plan(keys[0],"https://example.test/math")

    def test_separate_proof_layers(self):
        graph, _, _ = audit.sources(ROOT, audit.project_files(ROOT))
        stable=audit.reach(graph,"Math")
        progress=audit.reach(graph,"Math.Progress")
        self.assertIn("Math.Library.Analysis.RectMean",stable)
        self.assertIn("Math.Library.NumberTheory.SignedDigits",progress)
        self.assertNotIn("Math.Progress",stable)
        self.assertFalse(any(x.startswith("ComparatorChallenges.") for x in stable | progress))

    def test_isolated_progress_and_axiom_parser(self):
        import check_imports
        groups = check_imports.groups()
        shared = set(groups["Math"]) & set(groups["Math.Progress"])
        self.assertTrue({"CycleComparison.pick_card", "CycleComparison.product_digits"} <= shared)
        self.assertEqual(len(groups["Math"]), len(set(groups["Math"])))
        self.assertIn("A279609FromRobin.monotone", groups["Math.Progress"])
        output = "'Demo.t' depends on axioms: [propext, Quot.sound]\n'Demo.s' does not depend on any axioms\n"
        verified = check_imports.verify_reports(["Demo.t", "Demo.s"], output)
        self.assertEqual(verified["Demo.s"], [])
        primed = check_imports.verify_reports(["Demo.t'"], output.replace("Demo.t", "Demo.t'"))
        self.assertEqual(primed["Demo.t'"], ["Quot.sound", "propext"])
        for text in ("", output * 2, output.replace("propext", "sorryAx")):
            with self.assertRaises(ValueError):
                check_imports.verify_reports(["Demo.t"], text)

    def test_future_registration_is_local_to_this_collection(self):
        with tempfile.TemporaryDirectory() as d:
            r = Path(d)
            path = create("example", "Example", "Analysis", "Example question", "Example result",
                          author=["Example Author"], root=r)
            row = catalogue.read_json(path/"result.json")
            row["lean"] = {"project":"lean", "config":"lean/ComparatorChallenges/Example.json",
                           "metadata":"lean/Palomar/Example/formalization.yaml"}
            row["registration"] = {"id":"PALOMAR-2000-01-01-000001", "commit":"a"*40,
                                   "version":1, "targets":["Example.one"], "repository":"example/math",
                                   "project":"lean", "config":row["lean"]["config"]}
            audit.validate_registration(row["registration"])
            for mutation in (dict(version=True), dict(commit="main"), dict(targets=["A", "A"])):
                with self.assertRaises(ValueError):
                    audit.validate_registration(row["registration"] | mutation)
            target = r/"preprints"/"example"
            target.mkdir(parents=True)
            (target/"result.json").write_text(json.dumps(row), encoding="utf8")
            cfg = r/row["lean"]["config"]
            cfg.parent.mkdir(parents=True)
            spec = {"theorem_names":["Example.one"], "challenge_module":"ComparatorChallenges.Example",
                    "solution_module":"Math.Analysis.Example.Main"}
            cfg.write_text(json.dumps(spec), encoding="utf8")
            page = catalogue.output(r)["preprints/example/README.md"]
            self.assertIn("## Collection registration",page)
            self.assertNotIn("## Standalone registration",page)
            info = plan("Example",root=r)
            self.assertEqual(info["collection_record"]["repository"], "example/math")
            self.assertNotIn("existing_id",info)

    def test_browser_escapes_content_and_excludes_drafts(self):
        import explore
        with tempfile.TemporaryDirectory() as d:
            r = Path(d)
            path = create("finite-example", "Example", "Algebra", "Question", "</script><b>example</b>",
                          author=["Example Author"], root=r)
            self.assertEqual(explore.entries(r), [])
            self.assertEqual(catalogue.read_json(path/"result.json")["authors"], ["Example Author"])
            new_path = create("no-author", "Example", "Analysis", "Question", "Estimate", root=r)
            self.assertEqual(catalogue.read_json(new_path/"result.json")["authors"], [])
            ref = r/"preprints"/"finite-example"
            ref.mkdir(parents=True)
            (ref/"result.json").write_bytes((path/"result.json").read_bytes())
            (r/"tools").mkdir()
            (r/"tools/browser.html.in").write_text("__CATALOGUE__", encoding="utf8")
            data = explore.render(r).read_text(encoding="utf8")
            self.assertNotIn("</script>", data)
            self.assertEqual(json.loads(data)[0]["summary"], "</script><b>example</b>")


if __name__=="__main__":
    unittest.main()
