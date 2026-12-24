"""Check local release data, Lean boundaries and comparison paths."""
from __future__ import annotations

from pathlib import Path
from urllib.parse import urlsplit, unquote
import hashlib
import posixpath
import re
import subprocess
import sys
import tomllib
import yaml

from catalogue import ROOT, module_path, read_json, records, sync
from navigation import MODULE, library
from materials import verify_materials

BASIC = {"propext", "Classical.choice", "Quot.sound"}
SHA = re.compile(r"[0-9a-f]{40}")
REGISTRY = re.compile(r"PALOMAR-\d{4}-\d\d-\d\d-\d{6}")


class UniqueLoader(yaml.SafeLoader):
    def construct_mapping(self, node, deep=False):
        keys = [self.construct_object(k) for k, _ in node.value]
        if len(set(keys)) != len(keys) or "<<" in keys:
            raise ValueError("Duplicate or merged YAML keys")
        return super().construct_mapping(node, deep=deep)


def need(test, message):
    if not test:
        raise ValueError(message)


def safe(root, name):
    need(isinstance(name, str) and not any(c in name for c in "\\:?#"), f"Invalid path {name}")
    path = root
    for part in name.split("/"):
        need(part not in ("", ".", ".."), f"Invalid path component in {name}")
        path /= part
        need(not path.is_symlink(), f"Symlinks are excluded from this collection: {name}")
    need(path.resolve().is_relative_to(root.resolve()) and path.is_file(), f"Missing file {name}")
    return path


def project_files(root):
    if (root/".git").exists():
        data = subprocess.check_output(["git","ls-files","-z","--cached","--others","--exclude-standard"],cwd=root)
        return [safe(root,n) for n in data.decode("utf8").split("\0") if n]
    return [f for f in root.rglob("*") if f.is_file() and
            not set(f.relative_to(root).parts).intersection({".lake",".git",".venv",".local","__pycache__"})]


def load_meta(file):
    need(file.name=="formalization.yaml" and file.stat().st_size<=256*1024, f"Invalid metadata {file}")
    obj = yaml.load(file.read_text(encoding="utf8"),Loader=UniqueLoader)
    need(obj["version"]=="v0.4" and obj["project"]["license"]=="Apache-2.0", f"Schema or license mismatch {file}")
    return obj


def module_source(text):
    # Lean nested comments are ignored here. The official parser remains authoritative.
    text = re.sub(r"--[^\n]*", "", text)
    while True:
        result = re.sub(r"/-(?:(?!/-|-/).)*-/", "", text, flags=re.S)
        if result == text:
            return result
        text = result


def sources(root, files):
    graph, raw, out = {}, {}, {}
    for file in files:
        if file.suffix != ".lean":
            continue
        name = file.relative_to(root).as_posix()
        text = file.read_text(encoding="utf8")
        code = module_source(text)
        need(len(text.splitlines())<=10000, f"Over 10000 lines in {name}")
        if file.name=="lakefile.lean":
            continue
        need(re.match(r"\s*module(?:\s|$)", code), f"Missing module header in {name}")
        if not name.startswith("lean/"):
            continue
        mod = name[5:-5].replace("/",".")
        need(MODULE.fullmatch(mod), f"Invalid module name {mod}")
        imports = re.findall(r"(?m)^[ \t]*(?:(?:public|private|meta)[ \t]+)*import[ \t]+(?:all[ \t]+)?([A-Za-z0-9_'.]+)",code)
        if not mod.startswith("ComparatorChallenges."):
            need(not re.search(r"\b(sorry|sorryAx|admit|axiom|native_decide|ofReduceBool|ofReduceNat)\b",code),
                 f"Unexpected axiom or placeholder in {mod}")
            need(all(not x.startswith("ComparatorChallenges.") for x in imports), f"Challenge import in {mod}")
        # A dependency can occur in both ordinary and meta imports.
        graph[mod] = list(dict.fromkeys(imports))
        raw[mod] = text
        out[mod] = code
    for mod, imports in graph.items():
        for target in imports:
            if target.split(".")[0] in {"Math", "ComparatorChallenges"}:
                need(target in graph,f"{mod} imports missing module {target}")
    return graph, raw, out


def reach(graph, start):
    seen, stack = set(), set()
    def walk(name):
        if name in seen or name not in graph:
            return
        need(name not in stack, f"Import cycle through {name}")
        stack.add(name)
        for child in graph[name]:
            walk(child)
        stack.remove(name)
        seen.add(name)
    need(start in graph, f"Missing entry point {start}")
    walk(start)
    return seen


def check_layers(graph, public, stages, areas):
    """Check the public entry points and the actual dependencies of their modules."""
    expected = {"Math": {"Math.Library", "Math.Results"}, "Math.Library": set(public),
                "Math.Progress": set(stages), "Math.Results": {"Math." + a for a in areas}}
    for parent, wanted in expected.items():
        need(parent in graph, f"Missing entry point {parent}")
        found = {x for x in graph[parent] if x in graph}
        need(found == wanted, f"Incorrect imports in {parent}: {sorted(found ^ wanted)}")
    allowed = {
        "Math.Library.": ("Math.Library.",),
        "Math.Support.": ("Math.Library.", "Math.Support."),
        "Math.Progress.": ("Math.Library.", "Math.Support.", "Math.Progress."),
        "Math.External.": ("Math.External.",),
    }
    for module, dependencies in graph.items():
        for prefix, permitted in allowed.items():
            if module.startswith(prefix):
                for child in dependencies:
                    if child in graph:
                        need(child.startswith(permitted), f"Invalid layer dependency {module} -> {child}")
    stable = reach(graph, "Math")
    progress = reach(graph, "Math.Progress")
    need(not any(x.startswith(("Math.Progress", "ComparatorChallenges.")) for x in stable),
         "Progress or challenge imported into stable results")
    need(set(graph) == stable | progress | {k for k in graph if k.startswith("ComparatorChallenges.")},
         "A Lean module is unreachable from the published entry points")


def check_pair(root, row, graph, raw, results):
    desc = row["lean"]
    project = desc["project"]
    config, metadata = (safe(root,desc[k]) for k in ("config","metadata"))
    need(project=="lean" and desc["config"].startswith("lean/") and config.suffix==".json", "Invalid project path")
    need(config.stat().st_size<=1024**2, f"Configuration too large {config}")
    co, meta = read_json(config), load_meta(metadata)
    required = {"challenge_module","solution_module","theorem_names","permitted_axioms"}
    need(required <= set(co) <= required | {"definition_names","enable_nanoda"},f"Invalid keys in {config}")
    targets, axioms = co["theorem_names"], co["permitted_axioms"]
    need(targets and all(isinstance(n,str) and n for n in targets) and len(set(targets))==len(targets),f"Invalid targets in {config}")
    need(set(axioms)<=BASIC, f"Extra axioms in {config}")
    ch, sol = co["challenge_module"], co["solution_module"]
    subject = "Math." + row["area"]
    need(ch.startswith("ComparatorChallenges.") and ch in graph and sol in results
         and sol.startswith(subject + ".") and sol in reach(graph, subject),
         f"Missing or mixed interface in {config}")
    need(graph[ch] and all(n == "Mathlib" or n.startswith("Mathlib.") for n in graph[ch]),
         f"Keep the independent challenge limited to Mathlib in {ch}")
    need(len(raw[ch].splitlines())<=1000 and len(raw[ch].encode())<=100*1024,f"Oversized challenge {ch}")
    need(not any(s.startswith("ComparatorChallenges.") for s in reach(graph,sol)), f"{sol} imports an independent statement")
    alignment = meta["alignment"]
    need((alignment["challenge"],alignment["solution"],alignment["comparator"])==
         (module_path(ch),module_path(sol),desc["config"]),f"Incorrect paths in {metadata}")
    main = meta["status"]["main_results"]
    need([a["declaration"] for a in main]==targets,f"Target list differs from metadata in {config}")
    solution_files = {module_path(n) for n in reach(graph, sol)}
    need(all(x["file"] in solution_files and x.get("sorry_count")==0 for x in main),
         f"Solution scope mismatch {sol}")
    support = desc.get("support_module", sol)
    need(support in reach(graph, subject) and sol in reach(graph, support), f"Support does not import {sol}")
    support_files = {module_path(n) for n in reach(graph, support)}
    claims = [x for x in alignment["statements"] if x["status"]=="proved"]
    proved = [x["lean"] for x in claims]
    need(len(set(proved))==len(proved) and set(targets)<=set(proved), f"Inconsistent list in {metadata}")
    locations = {x["lean"]: x["module"] for x in claims}
    need(all(locations[x["declaration"]] == x["file"] for x in main), f"Inconsistent locations in {metadata}")
    source_text = {}
    for x in claims:
        need(x["module"] in support_files, f"Orphaned declaration {x['lean']} in {metadata}")
        if x["module"] not in source_text:
            path = safe(root, x["module"])
            source_text[x["module"]] = (path, path.read_text(encoding="utf8"))
        location, content = source_text[x["module"]]
        need(location.suffix==".lean", f"Expected a Lean source {location}")
        leaf = x["lean"].split(".")[-1]
        need(re.search(r"\b(?:lemma|theorem|def|abbrev)\s+(?:[\w.]+\.)?"+re.escape(leaf)+r"(?=[\s:({\[]|$)",
                       content),f"Missing declaration {x['lean']} in {location.name}")
    return {x["lean"]: x["module"] for x in claims}, targets


BLOCK = re.compile(r"(?ms)^[ \t]*(\x60{3,}|~{3,})[^\n]*\n.*?^[ \t]*\1[ \t]*$|^[ \t]*\$\$[ \t]*\n.*?^[ \t]*\$\$[ \t]*$")
LINK = re.compile(r"\]\((<?(?:[^()<> \n]|\([^()\n]*\))+>?)\)")


def links(root, files):
    paths = {f.relative_to(root).as_posix() for f in files}
    dirs = {p.relative_to(root).as_posix() for f in files for p in f.parents
            if p.is_relative_to(root)}
    for file in files:
        if file.suffix != ".md":
            continue
        text = BLOCK.sub("", file.read_text(encoding="utf8"))
        for path in LINK.findall(text):
            url = urlsplit(path.strip("<>"))
            if url.scheme:
                need(url.scheme in {"http", "https", "mailto"}, f"Invalid URL scheme in {file}")
                continue
            if not url.path:
                continue
            raw = unquote(url.path)
            p = posixpath.normpath(posixpath.join(file.parent.relative_to(root).as_posix(), raw))
            need(not url.netloc and "\\" not in raw and (p in paths or p in dirs),
                 f"Broken relative link in {file.relative_to(root)}: {path}")


def validate_registration(reg):
    need(REGISTRY.fullmatch(reg["id"]) and SHA.fullmatch(reg["commit"])
         and type(reg["version"]) is int and reg["version"] >= 1, "Bad registry pointer")
    names = reg.get("targets")
    need(isinstance(names, list) and names and all(isinstance(n, str) and n.strip() for n in names)
         and len(names) == len(set(names)), "Invalid registered target list")


def check(root=ROOT):
    files = project_files(root)
    need(sum(f.stat().st_size for f in files)<=500*1024**2,"Source exceeds 500 MiB")
    licenses=[f for f in root.iterdir() if f.is_file() and re.fullmatch(
        r"(license|licence|copying|unlicense|ofl)(\.(md|markdown|txt))?",f.name,re.I)]
    need(len(licenses)==1 and "Apache License" in licenses[0].read_text(encoding="utf8"),"Expected one root Apache-2.0 license")
    manifest=read_json(root/"lean/lake-manifest.json")
    spec=tomllib.loads((root/"lean/lakefile.toml").read_text(encoding="utf8"))
    need(manifest["name"]==spec["name"] and not (root/"lean/lakefile.lean").exists(),"Duplicate or mismatched Lake project")
    pins={x["name"]:x.get("rev","") for x in manifest["packages"]}
    need(all(SHA.fullmatch(x) for x in pins.values()),"Unpinned dependency")
    need(all(pins[x["name"]]==x["rev"] for x in spec["require"]),"Dependency lock mismatch")
    need((root/"lean/lean-toolchain").read_text().strip()=="leanprover/lean4:v4.35.0","Update the local checker before changing Lean")
    graph, raw, _=sources(root,files)
    results=reach(graph,"Math.Results")
    steps=reach(graph,"Math.Progress")
    public = library(root)
    areas, step_names, target_configs = set(), set(), {}
    configs, stages, goals, mapped = set(), set(), [], {}
    data = records(root)
    verify_materials(root, files, data, safe)
    for row in data:
        src=row.get("source",{})
        if src.get("lean"):
            original = src["lean"]
            need(src.get("repository") and src.get("theorems") and
                 len(set(src["theorems"])) == len(src["theorems"]), "Invalid original proof record")
            need(re.fullmatch("[0-9a-f]{64}", original["config_sha256"]), "Missing comparator hash")
            for field in ["project", "challenge", "solution", "config", "metadata"]:
                value = original[field]
                need(re.fullmatch("[A-Za-z0-9./_+-]+", value)
                     and all(k not in ("", ".", "..") for k in value.split("/")), "Invalid original source path")
        if src.get("local_paper"):
            safe(root,src["local_paper"])
        if src.get("registration"):
            need(src.get("repository"), "An original registration needs its source repository")
            validate_registration(src["registration"])
        if row.get("registration"):
            reg = row["registration"]
            validate_registration(reg)
            need(re.fullmatch(r"[A-Za-z0-9-]+/[A-Za-z0-9._-]+", reg["repository"]), "Invalid repository")
            if row["status"] != "withdrawn":
                need(row.get("lean") and all(reg[k] == row["lean"][k] for k in ("project", "config")),
                     "Registered project or configuration path changed")
            if src.get("registration"):
                need(reg["id"] != src["registration"]["id"], "Reused standalone ID for a different repository")
        if row["status"]=="withdrawn":
            need(row.get("withdrawal"),"Withdrawn papers need a reason and historical link")
            continue
        if "lean" in row:
            declarations, names=check_pair(root,row,graph,raw,results)
            areas.add(row["area"])
            cfg=row["lean"]["config"]
            need(cfg not in configs, f"Configuration reused by two records: {cfg}")
            configs.add(cfg)
            collisions = {n for n, path in declarations.items() if n in mapped and mapped[n] != path}
            need(not collisions, f"Repeated declaration across projects: {sorted(collisions)}")
            mapped.update(declarations)
            goals.extend(names)
            target_configs.update({n:cfg.removeprefix("lean/") for n in names})
        for step in row.get("progress",[]):
            mod=step["module"]
            need(mod.startswith("Math.Progress." + row["area"] + ".") and mod in steps,
                 f"Unlisted or misplaced step {mod}")
            implementation = step.get("implementation",mod)
            need(implementation in reach(graph,mod), f"{mod} does not import {implementation}")
            need(len(step["declarations"]) == len(set(step["declarations"])) and
                 all(MODULE.fullmatch(n) for n in step["declarations"]), f"Invalid or repeated declaration in {mod}")
            need(step_names.isdisjoint(step["declarations"]), f"Repeated progress declaration in {mod}")
            step_names.update(step["declarations"])
            need(step["kind"] in ("proved-step","conditional") and step.get("declarations") and step.get("claim") and step.get("boundary"), f"Missing scope {mod}")
            stages.add(mod)
    check_layers(graph, public, stages, areas)
    all_configs={p.relative_to(root).as_posix() for p in files if p.parent==root/"lean/ComparatorChallenges" and p.suffix==".json"}
    need(configs==all_configs, f"Missing comparison record: {all_configs ^ configs}")
    need(len(goals)==len(set(goals)), "Duplicate comparison target")
    index=load_meta(root/"lean/formalization.yaml")
    need([r["declaration"] for r in index["status"]["main_results"]]==goals,"Central catalogue out of sync")
    need(all("lean/" + x["file"] == mapped[x["declaration"]] for x in index["status"]["main_results"]),
         "The central catalogue must link to the files defining the theorems")
    need(all(x.get("comparator_config") == target_configs[x["declaration"]]
             for x in index["status"]["main_results"]), "Incorrect central comparator link")
    seen_paths = set()
    for source in read_json(root/"notices/sources.json").values():
        need(SHA.fullmatch(source["revision"]), "Unpinned imported source")
        for mod in source["modules"]:
            current=safe(root,mod["destination"])
            need(current not in seen_paths, f"Multiple source owners for {current}")
            seen_paths.add(current)
            need(current.suffix == ".lean" and current.is_relative_to(root / "lean"), "Invalid source mapping")
            need(hashlib.sha256(current.read_bytes()).hexdigest()==mod["adapted_sha256"],
                 f"Update the provenance record for the intentional change to {current.name}")
    links(root,files)
    sync(True,root)
    print(f"Static checks passed for {len(graph)} Lean modules, {len(configs)} configurations, "
          f"{len(goals)} comparison targets, {len(mapped)} mapped declarations, "
          f"{len(public)} library modules, {len(stages)} progress modules ({len(step_names)} declarations).")


if __name__=="__main__":
    try:
        check()
    except (KeyError,ValueError,OSError,yaml.YAMLError) as exc:
        sys.exit(f"Audit failed: {exc}")
