"""Check the paper and Lean pins in existing sibling clones. No checkout or fetch."""
from __future__ import annotations

import argparse
import hashlib
import io
import json
import os
from pathlib import Path
import re
import subprocess

from catalogue import ROOT, read_json, records


def blobs(folder, revision, paths):
    if not re.fullmatch(r"[0-9a-f]{40}", revision):
        raise ValueError("Use a full Git commit")
    query = []
    for path in dict.fromkeys(paths):
        if not re.fullmatch(r"[A-Za-z0-9_.+/-]+", path) or any(
                k in ("", ".", "..") for k in path.split("/")):
            raise ValueError(f"Invalid source path {path}")
        query.append(path)
    payload = "".join(f"{revision}:{path}\n" for path in query)
    # Read Git blobs exactly, independent of local line endings and uncommitted work.
    env = dict(os.environ, GIT_NO_LAZY_FETCH="1", GIT_TERMINAL_PROMPT="0")
    data = io.BytesIO(subprocess.check_output(
        ["git", "--no-replace-objects", "--no-optional-locks", "cat-file", "--batch"],
        cwd=folder, input=payload.encode("ascii"), env=env))
    result = {}
    for path in query:
        info = data.readline().split()
        if len(info) != 3 or info[1] != b"blob":
            raise ValueError(f"Missing original file {folder.name} at {revision}, {path}")
        size = int(info[2])
        result[path] = data.read(size)
        if len(result[path]) != size or data.read(1) != b"\n":
            raise ValueError("Incomplete Git blob")
    return result



def verify_final(item, files):
    """Cross-check a separate project's final results against its pinned records."""
    names = item["theorems"]
    if not names or len(names) != len(set(names)):
        raise ValueError("Final results must be nonempty and distinct")
    manifest = json.loads(files[item["manifest"]])
    if manifest["formal_inputs"] != [] or manifest["proof"]["final_type_matches"] != names:
        raise ValueError("Final results differ from the declared input-free results")
    log = files[item["log"]].decode("utf8").splitlines()
    if [s.removeprefix("MATCH ") for s in log if s.startswith("MATCH ")] != names:
        raise ValueError("Mismatched final type comparisons")
    for key, keyword in (("specification", "def"), ("proof", "theorem")):
        text = files[item[key]].decode("utf8")
        # These two standalone modules each use one namespace and one declaration per name.
        spaces = re.findall(r"(?m)^namespace ([\w.]+)\s*$", text)
        decls = re.findall(rf"(?m)^{keyword} (\w+)\b", text)
        if len(spaces) != 1 or [spaces[0] + "." + name for name in decls] != names:
            raise ValueError("Unmatched declaration list in " + item[key])
    return len(names)


def verify(directory):
    directory = directory.resolve()
    sources = read_json(ROOT / "notices/sources.json")
    checked, count, total = set(), 0, 0
    separate = 0
    for row in records():
        src = row.get("source", {})
        if not src.get("repository"):
            continue
        repo = src["repository"]
        name = repo.split("/")[-1]
        folder = (directory / name).resolve()
        if folder.parent != directory or not (folder / ".git").exists():
            raise ValueError(f"Expected a local clone of {repo} in {directory}")
        if src.get("comparison_revision"):
            prior = blobs(folder, src["comparison_revision"], [src["paper"]])[src["paper"]]
            if hashlib.sha256(prior).hexdigest() != src["paper_sha256"]:
                raise ValueError(f"Manuscript changed since the comparison for {repo}")
        if src.get("rights"):
            for key in ("LICENSE", "NOTICE"):
                file = ROOT / src["rights"] / (key + ".txt")
                filename = src.get("notice_file", "NOTICE") if key == "NOTICE" else "LICENSE"
                if filename not in {"LICENSE", "NOTICE", "NOTICE.md"}:
                    raise ValueError("Unrecognized license or notice path")
                original = blobs(folder, src["revision"], [filename])[filename]
                if file.read_bytes() != original:
                    raise ValueError(f"Changed attribution for {repo} in {key}")
        entry = sources.get(name, {})
        if entry and (entry["repository"],entry["revision"]) != (repo,src["revision"]):
            raise ValueError(f"Inconsistent notice for {repo}")
        if not src.get("lean"):
            if entry:
                raise ValueError(f"Missing project information for imported sources from {repo}")
            paper=blobs(folder,src["revision"],[src["paper"]])[src["paper"]]
            if hashlib.sha256(paper).hexdigest() != src["paper_sha256"]:
                raise ValueError(f"Unexpected paper digest in {repo}")
            print(f"PASS {repo}  {src['revision'][:12]}  manuscript only")
            continue
        proof = src["lean"]
        imports = entry.get("modules", [])
        files = blobs(folder,src["revision"],[src["paper"],proof["config"],proof["challenge"],
                      proof["solution"],proof["metadata"],proof["project"]+"/lean-toolchain",
                      proof["project"]+"/lake-manifest.json",*[m["origin"] for m in imports]])
        def require(ok, what):
            if not ok:
                raise ValueError(f"{repo} disagrees with the collection on {what}")
        def digest(key):
            return hashlib.sha256(files[key]).hexdigest()
        require(digest(src["paper"]) == src["paper_sha256"], "paper SHA-256")
        require(digest(proof["config"]) == proof["config_sha256"], "configuration SHA-256")
        config = json.loads(files[proof["config"]])
        require(config["theorem_names"] == src["theorems"], "named targets")
        if src.get("final_check"):
            item = src["final_check"]
            paths = [item[k] for k in ("specification", "proof", "log", "manifest")]
            separate += verify_final(item, blobs(folder, src["revision"], paths))
            print(f"PASS {repo}  {len(item['theorems'])} additional standalone type matches")
        for key in ("solution","challenge"):
            filename = config[key+"_module"].replace(".", "/")+".lean"
            require(proof[key] == proof["project"]+"/"+filename, key)
        version = files[proof["project"]+"/lean-toolchain"].decode().strip()
        require(version == "leanprover/lean4:"+src["toolchain"], "Lean toolchain")
        for item in imports:
            require(digest(item["origin"]) == item["sha256"], item["origin"])
        if entry:
            checked.add(name)
        total += len(imports)
        count += len(src["theorems"])
        print(f"PASS {repo}  {src['revision'][:12]}  {len(src['theorems'])} targets  {len(imports)} source mappings")
    if checked != set(sources):
        raise ValueError(f"Unmatched sources: {set(sources) - checked}")
    if separate:
        print(f"Verified records for {separate} final type comparisons outside the shared project.")
    print(f"Verified {count} historical targets and {total} source mappings against pinned Git objects.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path, help="Directory containing the original local clones")
    verify(parser.parse_args().directory)
