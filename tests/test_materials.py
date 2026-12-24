"""Small offline fixtures for the paper, note and source inventories."""
from __future__ import annotations

import contextlib
import hashlib
import io
import json
from pathlib import Path
import sys
import tempfile
import unittest
from zipfile import ZipFile, ZipInfo

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
import audit
from materials import archive_files, check_source, verify_materials


def digest(data):
    return hashlib.sha256(data).hexdigest()


class SupplementTests(unittest.TestCase):
    def setUp(self):
        work = tempfile.TemporaryDirectory()
        self.addCleanup(work.cleanup)
        self.root = Path(work.name)
        self.sub = self.root / "preprints" / "example"
        self.sub.mkdir(parents=True)
        self.zip = self.sub / "lean-sources.zip"
        self.src = {
            "repository": "demo/example", "revision": "a" * 40,
            "release": "v1.0.0", "release_revision": "b" * 40,
            "paper_url": "https://github.com/demo/example/blob/" + "a" * 40 + "/p.pdf",
            "paper": "p.pdf", "paper_sha256": digest(b"paper")
        }

    def test_pinned_source_and_release_are_distinct(self):
        check_source(self.src, "example")
        for field, value in (("revision", "main"), ("paper_url", "https://example.org/"),
                             ("release_revision", "main"), ("comparison_revision", "v1"),
                             ("paper_sha256", ""), ("repository", "demo/example/other")):
            with self.subTest(field=field), self.assertRaises(ValueError):
                check_source(dict(self.src, **{field: value}), "example")
        del self.src["release_revision"]
        with self.assertRaises(ValueError):
            check_source(self.src, "example")

    def test_complete_archive_and_correct_member_digests(self):
        with ZipFile(self.zip, "w") as z:
            z.writestr("A/Proof.lean", b"module\n")
        expected = {"A/Proof.lean": digest(b"module\n")}
        archive_files(self.zip, expected)
        for wrong in ({}, {"A/Proof.lean": digest(b"")}, {**expected, "extra": digest(b"")}):
            with self.subTest(expected=wrong), self.assertRaises(ValueError):
                archive_files(self.zip, wrong)

    def test_unportable_paths_are_rejected_before_extraction(self):
        for name in ("../x", "a/../../x", "./x", "/x", "a//x", r"a\b", "D:/x"):
            with self.subTest(name=name):
                with ZipFile(self.zip, "w") as z:
                    z.writestr(name, b"x")
                with self.assertRaises(ValueError):
                    archive_files(self.zip, {name: digest(b"x")})

    def test_duplicate_paths_on_case_insensitive_filesystems(self):
        names = ["A/Proof.lean", "a/proof.lean"]
        with ZipFile(self.zip, "w") as z:
            for name in names:
                z.writestr(name, b"file")
        with self.assertRaises(ValueError):
            archive_files(self.zip, {k: digest(b"file") for k in names})

    def test_archive_cannot_contain_a_symlink(self):
        member = ZipInfo("link")
        member.create_system = 3
        member.external_attr = 0o120777 << 16
        with ZipFile(self.zip, "w") as z:
            z.writestr(member, b"file")
        with self.assertRaises(ValueError):
            archive_files(self.zip, {"link": digest(b"file")})

    def test_scripts_outside_library_need_a_real_module_header(self):
        script = self.root / "scripts" / "Run.lean"
        script.parent.mkdir()
        for prefix in ("-- module\n", "/- module -/\n", "/- a /- module -/ comment -/\n"):
            script.write_text(prefix + "import Std\n", encoding="utf8")
            with self.assertRaisesRegex(ValueError, "Missing module header"):
                audit.sources(self.root, [script])
        script.write_text("/- header -/\nmodule\nimport Std\n", encoding="utf8")
        graph, _, _ = audit.sources(self.root, [script])
        self.assertEqual(graph, {})

    def make_fixture(self):
        def put(path, content):
            data = json.dumps(content).encode() if isinstance(content, dict) else content
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(data)
            return digest(data)

        d = self.root / "docs"
        put(d / "manuscripts.json", {})
        note = b"# Worked example\n"
        filename = "figures/01.png"
        data = {
            "index": put(self.sub / "notes.md", b"index"),
            "notes": [dict(file="01.md", bytes=len(note),
                           sha256=put(self.sub / "notes/01.md", note))],
            "images": {filename: put(self.sub / "notes" / filename, b"\x89PNG\r\n\x1a\n")}
        }
        put(d / "materials.json", {
            "example": dict(notes=1, lean=0, computation=0,
                            sha256=put(self.sub / "materials.json", data))})
        rights = {n: put(self.sub / "rights" / n, n.encode()) for n in ("NOTICE.txt", "LICENSE.txt")}
        return [dict(slug="example", source=dict(materials="preprints/example/materials.json",
                    rights="preprints/example/rights", rights_sha256=rights))]

    def verify(self, rows):
        files = [p for p in self.root.rglob("*") if p.is_file()]
        with contextlib.redirect_stdout(io.StringIO()):
            verify_materials(self.root, files, rows, audit.safe)

    def test_integrity_of_text_figure_and_attribution(self):
        rows = self.make_fixture()
        self.verify(rows)
        for name in ("notes/01.md", "notes/figures/01.png", "rights/NOTICE.txt", "rights/LICENSE.txt"):
            file = self.sub / name
            original = file.read_bytes()
            file.write_bytes(original + b"\n")
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, "changed attachment"):
                self.verify(rows)
            file.write_bytes(original)

    def test_unlisted_attachments(self):
        rows = self.make_fixture()
        for name in ("notes/02.md", "paper.pdf", "lean-sources.zip", "computation/other.py"):
            file = self.sub / name
            file.parent.mkdir(exist_ok=True)
            file.write_bytes(b"extra")
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, "Unlisted attachments"):
                self.verify(rows)
            file.unlink()

    def test_link_to_missing_or_case_mismatched_file(self):
        note = self.sub / "note.md"
        figure = self.sub / "fig.png"
        figure.write_bytes(b"figure")
        for label in ("Fig.png", "missing.png", "%2e%2e/fig.png", "//example.org/path"):
            note.write_text("![test](" + label + ")", encoding="utf8")
            with self.subTest(label=label), self.assertRaises(ValueError):
                audit.links(self.root, [note, figure])
        note.write_text("![test](fig.png)", encoding="utf8")
        audit.links(self.root, [note, figure])


if __name__ == "__main__":
    unittest.main()