"""Check the documented public imports, including the opt-in progress layer."""
from __future__ import annotations

import argparse
from pathlib import Path
import re
import subprocess
import tempfile

from audit import BASIC, load_meta
from catalogue import ROOT, records
from navigation import library


def groups(root=ROOT):
    stable, targets, steps = [], [], []
    leaves = {mod: list(item["declarations"]) for mod, item in library(root).items()}
    public = [name for names in leaves.values() for name in names]
    for row in records(root):
        if row["status"] == "withdrawn":
            continue
        if row.get("lean"):
            metadata = load_meta(root / row["lean"]["metadata"])
            targets.extend(t["declaration"] for t in metadata["status"]["main_results"])
            stable.extend(st["lean"] for st in metadata["alignment"]["statements"]
                          if st["status"] == "proved")
        for step in row.get("progress", []):
            steps.extend(step["declarations"])
            leaves.setdefault(step["module"], []).extend(step["declarations"])
    return {"Math": list(dict.fromkeys(stable)), "Math.Library": public,
            "Math.Results": targets, "Math.Progress": list(dict.fromkeys(steps)), **leaves}


def verify_reports(names, output):
    reports = {}
    for match in re.finditer(r"^'([^\r\n]+)' (?:does not depend on any axioms|"
                             r"depends on axioms: \[([^\]]*)\])[ \t\r]*$", output, re.M):
        reports.setdefault(match[1], []).append(match[2] or "")
    results = {}
    for name in names:
        if len(reports.get(name, [])) != 1:
            raise ValueError(f"Expected one axiom report for {name}")
        deps = {s.strip() for s in reports[name][0].split(",") if s.strip()}
        if deps - BASIC:
            raise ValueError(f"Unpermitted axioms of {name}: {sorted(deps - BASIC)}")
        results[name] = sorted(deps)
    return results


def check(module, names):
    # Distinct consumers ensure that importing only one entry point suffices.
    project = ROOT / "lean"
    scratch = project / ".lake" / "build"
    scratch.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=scratch) as tmp:
        src = Path(tmp) / "Consumer.lean"
        commands = "".join(f"#print axioms {name}\n" for name in names)
        src.write_text(f"module\nimport {module}\n\n" + commands, encoding="utf-8", newline="\n")
        p = subprocess.run(["lake", "env", "lean", "-j1", "-DwarningAsError=true",
                            "-DElab.async=false", str(src)], cwd=project,
                           stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                           text=True, encoding="utf-8", errors="replace")
        if p.returncode:
            raise RuntimeError("\n".join(line for line in p.stdout.splitlines()
                                         if "depends on axioms" not in line)[-5000:])
        results = verify_reports(names, p.stdout)
    for name, deps in results.items():
        print(f"{name}  [{', '.join(deps)}]")
    print(f"PASS import {module} ({len(names)} declarations)", flush=True)


if __name__ == "__main__":
    consumers = groups()
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--only", choices=list(consumers))
    args = parser.parse_args()
    for module, names in consumers.items():
        if not args.only or args.only == module:
            check(module, names)
