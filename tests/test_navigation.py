"""Checks for reading topics, import boundaries and source anchors."""
import json
from pathlib import Path
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
import audit
import catalogue
import explore
import navigation
from check_imports import groups


class NavigationTests(unittest.TestCase):
    def test_topic_membership_and_fallback(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            rows = [dict(slug=s, short_title=s.upper()) for s in ("a", "b", "c")]
            topic = dict(title="Topic", question="Question", records=["a", "b"])
            source = root / "topics.json"
            source.write_text(json.dumps({"one": topic}), encoding="utf8")
            topics, lookup = navigation.topics(root, rows)
            self.assertEqual(lookup, {"a":"one", "b":"one", "c":"c"})
            self.assertEqual(topics["c"]["title"], "C")
            for bad in ({"../wrong": topic}, {"one": topic, "two": topic},
                        {"one": topic | {"records":["missing"]}},
                        {"one": topic | {"highlights":{"Foreign.name":"Claim"}}}):
                source.write_text(json.dumps(bad), encoding="utf8")
                with self.assertRaises(ValueError):
                    navigation.topics(root, rows)

    def test_exact_qualified_lines_and_fresh_generation(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            path = "lean/Example.lean"
            file = root / path
            file.parent.mkdir()
            content = ("module\n/- namespace Bogus\n/- ignored -/\n-/\n"
                       "namespace A\nlemma same : True := trivial\nend A\n"
                       "-- theorem B.same : True\nnamespace B\ntheorem same : True := trivial\nend B\n")
            file.write_text(content, encoding="utf8")
            sources = navigation.SourceIndex(root)
            self.assertEqual(sources.anchor(path, "A.same"), path + "#L6")
            self.assertEqual(sources.anchor(path, "B.same"), path + "#L10")
            with self.assertRaises(ValueError):
                sources.anchor(path, "Unknown.same")
            file.write_text("\n"+content+"lemma B.same : True := trivial\n", encoding="utf8")
            fresh = navigation.SourceIndex(root)
            self.assertEqual(fresh.anchor(path, "A.same"), path + "#L7")
            with self.assertRaises(ValueError):
                fresh.anchor(path, "B.same")

    def test_layer_violations(self):
        lib, shared, step = "Math.Library.A.T", "Math.Support.A.T", "Math.Progress.A.T"
        sol, vendor = "Math.A.T.Main", "Math.External.T"
        graph = {"Math":["Math.Library","Math.Results"], "Math.Library":[lib], lib:["Mathlib"],
                 "Math.Results":["Math.A"], "Math.A":[sol], sol:[shared, vendor], vendor:["Mathlib"],
                 "Math.Progress":[step], step:[shared], shared:[lib]}
        audit.check_layers(graph, [lib], [step], ["A"])
        for parent, child in ((lib, sol), (sol, step), (shared, sol), (vendor, lib),
                              (step, vendor), ("Math", step), ("Math.Library", shared)):
            with self.subTest(parent=parent, child=child), self.assertRaises(ValueError):
                audit.check_layers(graph | {parent:[*graph[parent], child]}, [lib], [step], ["A"])
        with self.assertRaises(ValueError):
            audit.check_layers(graph, [lib], [], ["A"])

    def test_standalone_step_without_manuscript_or_comparator(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            mod = "Math.Progress.Analysis.Example"
            path = root / navigation.module_path(mod)
            path.parent.mkdir(parents=True)
            path.write_text("module\npublic theorem Sample.one : True := trivial\n", encoding="utf8")
            step = dict(module=mod, kind="proved-step", declarations=["Sample.one"],
                        claim="One step", boundary="The rest is open")
            row = dict(slug="example", title="Sample", short_title="Sample", area="Analysis",
                       authors=["Test"], status="research", kind="Step", scope="progress",
                       summary="One step", progress=[step])
            record = root / "preprints/example/result.json"
            record.parent.mkdir(parents=True)
            record.write_text(json.dumps(row), encoding="utf8")
            pages = catalogue.output(root)
            self.assertIn("Sample.one", pages["lean/docs/example.md"])
            self.assertIn("Example.lean#L2", pages["lean/Math/Progress/README.md"])
            self.assertFalse(json.loads(pages["lean/formalization.yaml"])["status"]["main_results"])
            self.assertEqual(groups(root)[mod], ["Sample.one"])
            self.assertEqual(explore.entries(root)[0]["goals"], [])
            row.update(status="withdrawn", withdrawal="Superseded")
            record.write_text(json.dumps(row), encoding="utf8")
            pages = catalogue.output(root)
            self.assertNotIn("Sample.one", pages["lean/docs/example.md"])
            self.assertNotIn("Sample.one", pages["lean/Math/Progress/README.md"])
            self.assertNotIn(mod, groups(root))
            self.assertFalse(explore.entries(root)[0]["steps"])

    def test_public_and_staged_import_inventory(self):
        consumers = groups()
        modules = explore.public_modules()
        self.assertEqual(consumers["Math.Library"], [n for m in modules for n, _, _ in m["declarations"]])
        self.assertIn("RectMean.Has.add", consumers["Math.Library.Analysis.RectMean"])
        self.assertIn("CycleComparison.exists_digits", consumers["Math.Library"])
        self.assertIn("CycleComparison.exists_digits", consumers["Math.Results"])
        robin = consumers["Math.Progress.NumberTheory.OEISA279609.RobinReduction"]
        self.assertEqual(len(robin),len(set(robin)))
        self.assertIn("A279609Replay.h1",robin)
        self.assertIn("A279609FromRobin.monotone",robin)

    def test_topic_browser_and_configuration_agree(self):
        rows = explore.entries()
        aggregate = catalogue.read_json(ROOT / "lean/formalization.yaml")["status"]["main_results"]
        config = {m["declaration"]: m["comparator_config"] for m in aggregate}
        self.assertEqual(set(config), {g for r in rows for g in r["goals"]})
        for row in rows:
            self.assertEqual(row["goals"], list(row["targets"]))
            for name, pair in row["targets"].items():
                self.assertEqual("lean/" + config[name], row["config"])
                self.assertTrue(pair["claim"].startswith(row["challenge"] + "#L"))
                self.assertIn("#L",pair["proof"])
                self.assertIn(name.rsplit(".",1)[-1],pair["statement"])
                self.assertNotIn("sorry",pair["statement"])
        by_slug = {r["slug"]:r for r in rows}
        oeis = by_slug["oeis-a279609-rh"]
        self.assertTrue(oeis["goals"])
        self.assertEqual({s["kind"] for s in oeis["steps"]}, {"proved-step","conditional"})
        self.assertFalse(by_slug["pollock-octahedral-conjecture"]["targets"])
        self.assertEqual(by_slug["circulant-entropy"]["topic"],by_slug["smooth-renyi-grouping"]["topic"])
