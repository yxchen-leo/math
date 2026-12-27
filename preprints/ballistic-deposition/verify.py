"""Check the archived runs and posted texts offline. Run verify_all.py for the arithmetic."""
from hashlib import sha256
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parent
DOCS = ROOT.parents[1] / "docs"
CODE = ROOT / "computation/verification"
RECORDS = ROOT / "computation/records"


def check(condition, message):
    if not condition:
        raise ValueError(message)


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def read(path):
    return json.loads(path.read_bytes())


def check_files():
    index = read(DOCS / "materials.json")[ROOT.name]
    manifest = ROOT / "materials.json"
    check(digest(manifest) == index["sha256"], "Material manifest changed")
    materials = read(manifest)
    for name, value in materials["support"].items():
        check(digest(ROOT / name) == value, name)
    paper = read(DOCS / "manuscripts.json")[ROOT.name]
    for name, value in paper["files"].items():
        check(digest(ROOT / name) == value, name)
    layout = read(ROOT / "provenance/layout.json")
    check(layout["sha256"] == paper["files"]["paper.pdf"], "PDF digest")
    check(layout["pages"] == len(layout["page_info"]) == paper["pages"], "Page count")
    check(all(min(p["margins"]) >= 72 for p in layout["page_info"]), "Page margins")
    print("Manuscript and supporting file digests match the recorded edition.")


def check_runs():
    files = {p.name: digest(p) for p in CODE.iterdir() if p.suffix in {".py", ".c", ".h"}}
    individual = read(RECORDS / "checked.json")
    groups = individual["verification"]["groups"]
    check(individual["verification"]["result"] == "PASS", "Individual checks")
    check(len(set(groups)) == len(groups) == 9 and len(files) == 23, "Unexpected coverage")
    used = set()
    for group in groups:
        record = individual[group]
        check(record["result"] == "PASS", group)
        for name, expected in record["sources"].items():
            check(files[name] == expected, f"{group} input changed at {name}")
            used.add(name)
    check(used == set(files), "Unaccounted program or header")
    logs = []
    for run in ("reproduction", "math-run"):
        record = read(RECORDS / (run + ".json"))
        log = RECORDS / (run + ".txt")
        check(record["result"] == "PASS" and record["sources"] == files, run + " inputs")
        check(digest(log) == record["sha256"], run + " log")
        text = log.read_text(encoding="utf8")
        passed = re.findall(r"^Passed (\w+)$", text, re.M)
        check(sorted(passed) == sorted(groups), run + " groups")
        logs.append(re.sub(r" time[= ]\d+$", "", text, flags=re.M))
    check(logs[0] == logs[1], "The saved outputs differ beyond elapsed times")
    print("Both saved runs match for all nine groups, apart from timing fields.")


def check_posts():
    receipt = read(ROOT / "provenance/LTS.json")
    proof = ROOT / "provenance/board-proof.txt"
    check(digest(proof) == receipt["proof_sha256"], "Board text")
    parts = re.split(r"\n\n(?=DONE:)", proof.read_text(encoding="utf8").strip())
    posts = receipt["posts"]
    check(len(parts) == 11 and len(posts) == 12, "Expected an outline and eleven posts")
    for i, part in enumerate(parts, 1):
        check(posts[i]["index"] == i and posts[i]["sha256"] == sha256(part.encode()).hexdigest(),
              f"Board text mismatch in part {i}")
    print("All eleven proof texts match the saved posting record.")


if __name__ == "__main__":
    check_files()
    check_runs()
    check_posts()
