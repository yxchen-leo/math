"""Local Lake.Check replay for trusted Math sources. Needs PyYAML.
Run from the repository root, for example python tools/replay.py PlanarCosineSums.
This local check does not replace Palomar's isolated preflight or review.
"""
from __future__ import annotations

import argparse
import os
import re
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from audit import load_meta
from catalogue import ROOT, read_json, records

PROJECT = ROOT / "lean"
STANDARD = ("propext", "Quot.sound", "Classical.choice")
BUILTINS = """Quot Quot.mk Quot.lift Quot.ind Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd
Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight
String.ofList Char.ofNat List eagerReduce Nat String String.mk Char optParam autoParam
semiOutParam outParam""".split()


def checked(cmd, path, env=None, expect=None):
    run = subprocess.run(cmd, cwd=path, env=env, text=True, encoding="utf-8",
                         errors="replace", stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if run.returncode or (expect and expect not in run.stdout):
        raise RuntimeError(f"{Path(cmd[0]).name} failed\n{run.stdout[-4500:]}")
    return run.stdout.strip()


def selected(names):
    lookup = {Path(r["lean"]["config"]).stem: r["lean"] for r in records()
              if r.get("lean") and r["status"] != "withdrawn"}
    for name in names or sorted(lookup):
        if name not in lookup:
            raise ValueError(f"Unknown proof key {name}. Available keys: {sorted(lookup)}")
        info = lookup[name]
        spec = read_json(ROOT / info["config"])
        if spec.get("definition_names") or set(spec["permitted_axioms"]) != set(STANDARD):
            raise ValueError("Use native lake comparator for definition targets or a narrower axiom list")
        doc = load_meta(ROOT / info["metadata"])
        extra = [r["lean"] for r in doc["alignment"]["statements"]
                 if r.get("status") == "proved" and r["lean"] not in spec["theorem_names"]]
        if info.get("support_module"):
            # The auxiliary import contains the solution, plus separate calculations.
            # Keep the independent challenge and the canonical comparator pair intact.
            spec = dict(spec, support_module=info["support_module"])
        yield name, spec, extra


def replay(batches, second_kernel=False):
    prefix = Path(checked(["lean", "--print-prefix"], PROJECT)).resolve()
    def exe(name):
        return prefix / "bin" / (name + (".exe" if os.name == "nt" else ""))
    version = checked([exe("lean"), "--version"], PROJECT)
    if "version 4.35.0," not in version:
        raise RuntimeError("CheckExports.lean and its primitive list target Lean 4.35.0")
    print(version, flush=True)
    if not os.environ.get("LEAN_PATH"):
        raise RuntimeError("Missing Lean search path. Use lake env.")
    with tempfile.TemporaryDirectory(prefix="math-replay-") as tmp:
        work = Path(tmp)
        env = dict(os.environ, LEAN_PATH=str(prefix / "lib" / "lean"))
        shutil.copyfile(ROOT / "tools/CheckExports.lean", work / "CheckExports.lean")
        checker = work / ("CheckExports.exe" if os.name == "nt" else "CheckExports")
        checked([exe("lean"), "-j1", "-c", "CheckExports.c", "CheckExports.lean"], work, env)
        checked([exe("leanc"), "-O2", "-o", checker, "CheckExports.c", "-lLake", "-lLeanExport"],
                work, env)
        for key, spec, more in batches:
            targets = spec["theorem_names"]
            print(f"Checking {key} ({len(targets)} targets, {len(more)} supporting declarations)", flush=True)
            with tempfile.TemporaryDirectory(dir=work) as pair:
                paths = []
                for field, extra in (("challenge_module", []), ("solution_module", more)):
                    file = Path(pair) / (field+".export")
                    paths.append(file)
                    with file.open("xb") as stream:
                        module = spec.get("support_module", spec[field]) if field == "solution_module" else spec[field]
                        proc = subprocess.run([exe("leanexport"), module, "--", *BUILTINS,
                                               *targets, *STANDARD, *extra], cwd=PROJECT,
                                              stdout=stream, stderr=subprocess.PIPE)
                    if proc.returncode or proc.stderr or not file.stat().st_size:
                        raise RuntimeError(module + " export failed: " + proc.stderr.decode("utf8","replace")[-2400:])
                msg = f"Lake.Check matched {len(targets)} statements and checked {len(targets)+len(more)} theorem dependencies."
                print(checked([checker, *paths, ",".join(more), *targets], work, env, msg), flush=True)
                print(checked([exe("leanchecker"), "--from-export", paths[1]], work,
                              env, "Lean default kernel accepts the solution"), flush=True)
                if second_kernel:
                    print(f"Running con-ron on {key}", flush=True)
                    verdict = checked([exe("con-ron"), "--jobs=2", "--verified", paths[1]],
                                      work, env)
                    if not re.search(r"(?m)^con-ron: accepted [1-9][0-9]* declarations? \(--verified\)\s*$",
                                     verdict):
                        raise RuntimeError(f"Unexpected con-ron response: {verdict[-800:]}")
                    print(verdict, flush=True)
                print(f"PASS {key}", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("keys", nargs="*")
    parser.add_argument("--second-kernel", action="store_true",
                        help="Also verify the solution export with the bundled con-ron checker")
    parser.add_argument("--inside-lake", action="store_true", help=argparse.SUPPRESS)
    args = parser.parse_args()
    batches = list(selected(args.keys))
    if not batches:
        raise ValueError("No proofs selected")
    if args.inside_lake:
        replay(batches, args.second_kernel)
        return
    modules = [mod for _, spec, _ in batches for mod in
               (spec["challenge_module"], spec.get("support_module", spec["solution_module"]))]
    subprocess.run(["lake", "build", *modules], cwd=PROJECT, check=True)
    subprocess.run(["lake", "env", sys.executable, "-B", str(Path(__file__).resolve()),
                    "--inside-lake", *(["--second-kernel"] if args.second_kernel else []), *args.keys], cwd=PROJECT, check=True)


if __name__ == "__main__":
    main()
