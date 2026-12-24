"""Rebuild selected manuscripts in temporary directories and compare their pages.

Run only in a trusted checkout. Some manuscripts use Python renderers.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import logging
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

from pypdf import PdfReader

ROOT = Path(__file__).resolve().parents[1]
MANIFEST = ROOT / "docs/manuscripts.json"
RENDERERS = {"make.py": "A307804.pdf", "longbook137.py": "Erdos137.pdf"}


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def command(args, cwd):
    env = dict(os.environ, MPLBACKEND="Agg", MPLCONFIGDIR=str(cwd / "mpl"),
               PYTHONUTF8="1", PYTHONDONTWRITEBYTECODE="1")
    env.setdefault("SOURCE_DATE_EPOCH", "1798070400")
    result = subprocess.run(args, cwd=cwd, env=env, stdin=subprocess.DEVNULL,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=300)
    if result.returncode:
        raise ValueError(f"{Path(str(args[0])).name} failed\n"
                         + result.stdout.decode("utf8", "replace")[-1100:])


def normalized(path):
    return [re.sub(r"\s+", "", page.extract_text()) for page in PdfReader(path).pages]


def pixels(path, directory, width):
    directory.mkdir()
    command(["pdftoppm", "-gray", "-scale-to", str(width), str(path), "page"], directory)
    pages = sorted(directory.glob("page-*.pgm"), key=lambda p: int(p.stem.split("-")[-1]))
    return [sha(page) for page in pages]


def verify_pages(original, result, base, record):
    pages = record["pages"]
    if sha(original) == sha(result):
        if len(PdfReader(result).pages) != pages:
            raise ValueError("Page count disagrees with the manuscript index")
        return "identical"
    width = 992 if record.get("layout") == "reading-copy" else 600
    for label, left, right in [
        ("text", normalized(original), normalized(result)),
        ("render", pixels(original, base / "saved", width), pixels(result, base / "rebuilt", width))
    ]:
        if len(left) != pages or len(right) != pages:
            raise ValueError(f"Unexpected page count during {label} comparison")
        diff = [i for i, (a, b) in enumerate(zip(left, right), 1) if a != b]
        if diff:
            raise ValueError(f"Different {label} on pages {diff}. Check fonts and tool versions.")
    return "matching-text-and-render"


def verify(slug, record, cached):
    source = ROOT / "preprints" / slug
    if source.parent.resolve() != (ROOT / "preprints").resolve() or source.is_symlink() or source.name != slug:
        raise ValueError("Invalid manuscript path")
    for name, expected in record["files"].items():
        path = source / name
        if not path.resolve().is_relative_to(source.resolve()) or sha(path) != expected:
            raise ValueError(f"Source mismatch at {name}")
    if record["check"] == "snapshot":
        return "snapshot-only"
    entry = Path(record["entry"])
    if entry.parent.as_posix() not in ("tex", "renderer") or entry.as_posix() not in record["files"]:
        raise ValueError("Missing build entry")
    with TemporaryDirectory(prefix="math-paper-") as tmp:
        base = Path(tmp).resolve()
        work = base / "work"
        work.mkdir()
        for name in record["files"]:
            rel = Path(name)
            if rel.is_relative_to(entry.parent):
                dest = work / rel.relative_to(entry.parent)
                if not dest.resolve().is_relative_to(work):
                    raise ValueError("Invalid manuscript input path")
                dest.parent.mkdir(exist_ok=True, parents=True)
                shutil.copyfile(source / rel, dest)

        def run_python(script):
            command([sys.executable, "-B", "-X", "utf8", script], work)

        if entry.suffix == ".tex":
            for generator in ("grid.py", "spectrum_figure.py"):
                if (work / generator).is_file():
                    run_python(generator)
            extra = ["--only-cached"] if cached else []
            command(["tectonic", "--untrusted", *extra, entry.name], work)
            result = work / entry.with_suffix(".pdf").name
            if record.get("after"):
                if record["after"] != "tex/bookmarks.py":
                    raise ValueError("Unrecognized postprocessor")
                run_python("bookmarks.py")
                result = work / "build" / result.name
        else:
            if entry.name == "longbook137.py":
                run_python("font.py")
            target = RENDERERS[entry.name]
            run_python(entry.name)
            result = work / target
        return verify_pages(source / "paper.pdf", result, base, record)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("slugs", nargs="*", help="names under preprints/")
    cli.add_argument("--all", action="store_true", help="check every edition, skipping snapshot builds")
    cli.add_argument("--only-cached", action="store_true", help="use the existing Tectonic cache offline")
    args = cli.parse_args()
    data = json.loads(MANIFEST.read_text(encoding="utf8"))
    if args.all == bool(args.slugs):
        cli.error("choose one or more slugs or --all")
    names = sorted(data) if args.all else list(dict.fromkeys(args.slugs))
    if any(n not in data for n in names):
        cli.error("unknown manuscript slug")
    failures, pages, count = [], 0, 0
    logging.getLogger("pypdf").setLevel(logging.ERROR)
    for name in names:
        try:
            tag = verify(name, data[name], args.only_cached)
            if tag != "snapshot-only":
                pages += data[name]["pages"]
                count += 1
            print(name, tag, data[name]["pages"], flush=True)
        except (OSError, ValueError, subprocess.TimeoutExpired) as error:
            failures.append(name)
            print(name, "failed", error, file=sys.stderr, flush=True)
    print(f"Rebuilt {count} manuscripts, {pages} pages. Failures {len(failures)}.")
    return int(bool(failures))


if __name__ == "__main__":
    sys.exit(main())
