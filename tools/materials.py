"""Verify the reading copies, attachment sets and archived sources offline."""
from __future__ import annotations

import hashlib
import re
import unicodedata
from pathlib import PurePosixPath
from zipfile import ZipFile, BadZipFile

from navigation import read_json, SLUG

DIGEST = re.compile("[a-f0-9]{64}")
PIN = re.compile("[a-f0-9]{40}")


def check(ok, message):
    if not ok:
        raise ValueError(message)


def file_hash(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def archive_files(path, expected):
    """Check without extracting. Reject duplicate or unsafe member names."""
    try:
        with ZipFile(path) as archive:
            seen, normalized = set(), set()
            for info in archive.infolist():
                name = info.filename
                pieces = name.split("/")
                check(name and not set(pieces).intersection({"", ".", ".."})
                      and "\\" not in name and ":" not in name and "\0" not in name
                      and not PurePosixPath(name).is_absolute(), f"Unsafe name in {path}: {name}")
                key = unicodedata.normalize("NFC", name).casefold()
                check(key not in normalized, f"Duplicate member in {path}: {name}")
                normalized.add(key)
                check(info.external_attr >> 28 in {0, 8} and not info.is_dir(),
                      f"Expected an ordinary file at {name}")
                check(name not in seen and name in expected, f"Unexpected member in {path}: {name}")
                seen.add(name)
                with archive.open(info) as stream:
                    digest = hashlib.file_digest(stream, "sha256").hexdigest()
                check(digest == expected[name], f"Bad member digest in {path}: {name}")
            check(seen == set(expected), f"Missing members in {path}")
    except BadZipFile as exc:
        raise ValueError(f"Bad archive {path}") from exc


def check_source(src, slug):
    if not src.get("repository"):
        return
    check(re.fullmatch(r"[\w.-]+/[\w.-]+", src["repository"]), f"Invalid repository in {slug}")
    base = "https://github.com/" + src["repository"] + "/blob/"
    check(PIN.fullmatch(src["revision"]), f"Unpinned source in {slug}")
    check(("release" in src) == ("release_revision" in src), f"Incomplete release in {slug}")
    if "release" in src:
        check(re.fullmatch(r"[A-Za-z0-9][-A-Za-z0-9_.]*", src["release"]) and
              PIN.fullmatch(src["release_revision"]), f"Invalid release pin in {slug}")
    if "comparison_revision" in src:
        check(PIN.fullmatch(src["comparison_revision"]), f"Invalid comparison pin in {slug}")
    check(src["paper_url"] == base + src["revision"] + "/" + src["paper"],
          f"Mismatched source URL in {slug}")
    check(DIGEST.fullmatch(src["paper_sha256"]), f"Invalid manuscript digest in {slug}")


def verify_materials(root, files, rows, safe):
    manuscripts = read_json(root / "docs/manuscripts.json")
    material = read_json(root / "docs/materials.json")
    inventory = {f.relative_to(root).as_posix() for f in files}
    expected, slugs = set(), {r["slug"] for r in rows}
    totals = dict(manuscripts=0, pages=0, notes=0, archives=0, lean_files=0, computation_files=0)
    check(set(manuscripts) <= slugs and set(material) <= slugs, "Dangling reading index")
    for row in rows:
        slug = row["slug"]
        folder = "preprints/" + slug + "/"
        src = row.get("source", {})
        check_source(src, slug)
        check(set(row.get("related", [])) <= slugs - {slug}, f"Bad cross-reference in {slug}")
        for study in row.get("references", {}).get("branches", []):
            check(PIN.fullmatch(study["revision"]) and
                  re.fullmatch(r"[\w.-]+/[\w.-]+", study["repository"]), f"Bad study source in {slug}")

        def verify(name, digest):
            rel = folder + name
            check(rel not in expected, f"Overlapping inventories for {rel}")
            file = safe(root, rel)
            check(rel in inventory and file_hash(file) == digest, f"Missing or changed attachment at {rel}")
            expected.add(rel)
            return file

        if slug in manuscripts:
            m = manuscripts[slug]
            check(m["entry"] in m["files"] and m["files"]["paper.pdf"] == src["paper_sha256"]
                  and src["local_source"] == folder + m["entry"] and src["local_paper"] == folder + "paper.pdf"
                  and type(m["pages"]) is int and m["pages"] == src["pages"] > 0
                  and m["check"] in {"recompiled", "snapshot"}, f"Wrong manuscript in {slug}")
            if "after" in m:
                check(m["after"] in m["files"], f"Missing postprocessor for {slug}")
            for n, digest in m["files"].items():
                verify(n, digest)
            totals["manuscripts"] += 1
            totals["pages"] += m["pages"]
        else:
            check(not src.get("pages"), f"Missing manuscript record for {slug}")
        if src.get("rights"):
            check(src["rights"] == folder + "rights", f"Invalid rights directory in {slug}")
            digests = src.get("rights_sha256", {})
            check(set(digests) == {"LICENSE.txt", "NOTICE.txt"}, f"Incomplete rights in {slug}")
            for name, digest in digests.items():
                verify("rights/" + name, digest)
        if slug not in material:
            check(not src.get("materials"), f"Missing materials for {slug}")
            continue
        m = material[slug]
        check(src.get("materials") == folder + "materials.json", f"Wrong material index in {slug}")
        data = read_json(verify("materials.json", m["sha256"]))
        check(len(data["notes"]) == m["notes"], f"Note count mismatch for {slug}")
        if m["notes"]:
            verify("notes.md", data["index"])
        for entry in data["notes"]:
            name = entry["file"]
            check(re.fullmatch(r"[0-9]+\.md", name), f"Unexpected note name in {slug}")
            path = verify("notes/" + name, entry["sha256"])
            check(path.stat().st_size == entry["bytes"], f"Note length mismatch at {path}")
        for name, digest in data.get("images", {}).items():
            check(re.fullmatch(r"figures/[0-9]+\.png", name), f"Invalid figure name in {slug}")
            path = verify("notes/" + name, digest)
            check(path.read_bytes().startswith(b"\x89PNG\r\n\x1a\n"), f"Invalid PNG in {slug}")
        totals["notes"] += m["notes"]
        lean, comp = data.get("lean"), data.get("computation")
        check(bool(lean) == bool(m["lean"]) and bool(comp) == bool(m["computation"]),
              f"Supplement flags mismatch in {slug}")
        if lean or comp:
            verify("sources.md", data["guide"])
        if lean:
            path = verify("lean-sources.zip", lean["sha256"])
            archive_files(path, lean["files"])
            size = sum(n.endswith(".lean") for n in lean["files"])
            check(m["lean"] == lean["lean"] == size and path.stat().st_size == lean["bytes"]
                  and "INDEX.txt" in lean["files"], f"Source archive mismatch for {slug}")
            totals["archives"] += 1
            totals["lean_files"] += size
        if comp:
            check(m["computation"] == len(comp["files"]), f"Computation count mismatch for {slug}")
            for name, digest in comp["files"].items():
                verify("computation/" + name, digest)
            if comp.get("packed"):
                archive_files(root / folder / "computation/verification-data.zip", comp["packed"])
            totals["computation_files"] += m["computation"]
    registered = {f for f in inventory if re.match(
        r"^preprints/[^/]+/(?:tex/|renderer/|notes/|rights/|paper\.pdf$|computation/|lean-sources\.zip$|materials\.json$)", f)}
    check(registered <= expected, "Unlisted attachments: " + str(sorted(registered - expected)[:5]))
    print("Reading material verified: " + ", ".join(f"{n} {k}" for k, n in totals.items()) + ".")
