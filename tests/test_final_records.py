"""The final type comparisons and the original comparator are different lists."""
import json
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
from check_sources import verify_final
from explore import final_record


class FinalRecordTests(unittest.TestCase):
    def setUp(self):
        self.record = dict(specification="Spec.lean", proof="Done.lean",
                           manifest="manifest.json", log="final.log",
                           theorems=["Done.one", "Done.two"])
        self.files = {
            "Spec.lean": b"namespace Done\ndef one : Prop := A\ndef two : Prop := B\n",
            "Done.lean": b"namespace Done\ntheorem one : A := a\ntheorem two : B := b\n",
            "manifest.json": json.dumps(dict(formal_inputs=[], proof={
                "final_type_matches": ["Done.one", "Done.two"]})).encode(),
            "final.log": b"MATCH Done.one\nMATCH Done.two\n",
        }

    def test_browser_keeps_the_original_and_final_lists_separate(self):
        base = "https://github.com/a/b/blob/" + "a" * 40 + "/"
        src = {"theorems": ["Before.conditional"]}
        self.assertIsNone(final_record(src, base))
        data = final_record(dict(src, final_check=self.record), base)
        self.assertEqual(data["names"], ["Done.one", "Done.two"])
        self.assertEqual(src["theorems"], ["Before.conditional"])
        self.assertEqual(set(data["files"].values()), {base + f for f in self.files})

    def test_independent_checks(self):
        self.assertEqual(verify_final(self.record, self.files), 2)

    def test_reject_missing_or_conditional_records(self):
        for name, value in (
            ("Spec.lean", self.files["Spec.lean"].replace(b"def two", b"def alt")),
            ("Done.lean", self.files["Done.lean"].replace(b"theorem one", b"lemma other")),
            ("manifest.json", self.files["manifest.json"].replace(b"[]", b'["input"]')),
            ("final.log", b"MATCH Done.two\nMATCH Done.one\n"),
            ("final.log", b"MATCH Done.one\n"),
        ):
            with self.subTest(name=name), self.assertRaises(ValueError):
                verify_final(self.record, {**self.files, name: value})

    def test_reject_duplicated_result(self):
        with self.assertRaises(ValueError):
            verify_final(dict(self.record, theorems=["Done.one"] * 2), self.files)
