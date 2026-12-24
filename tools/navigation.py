"""Resolve topic membership and declaration links from local records and Lean sources."""
from __future__ import annotations

import json
import re

SLUG = re.compile(r"[a-z0-9]+(-[a-z0-9]+)*")
MODULE = re.compile(r"[a-zA-Z_][a-zA-Z0-9_']*(?:\.[a-zA-Z_][a-zA-Z0-9_']*)*")


def unique(pairs):
    obj = {}
    for key, value in pairs:
        if key in obj:
            raise ValueError(f"Duplicate key {key}")
        obj[key] = value
    return obj


def read_json(path):
    return json.loads(path.read_text(encoding="utf-8"), object_pairs_hook=unique)


def module_path(module):
    if not MODULE.fullmatch(module):
        raise ValueError(f"Invalid module name {module}")
    return "lean/" + module.replace(".", "/") + ".lean"


def topics(root, rows):
    """A paper has one reading topic. Unassigned records get a single-record page."""
    path = root / "topics.json"
    groups = read_json(path) if path.exists() else {}
    members = {r["slug"]: r for r in rows}
    by_slug = {}
    for key, topic in groups.items():
        if not SLUG.fullmatch(key) or not topic.get("title") or not topic.get("question"):
            raise ValueError(f"Incomplete topic {key}")
        if not isinstance(topic.get("records"), list) or not topic["records"]:
            raise ValueError(f"Empty topic {key}")
        targets = set()
        for slug in topic["records"]:
            if slug not in members or slug in by_slug:
                raise ValueError(f"Unknown or repeated record {slug} in {key}")
            by_slug[slug] = key
            row = members[slug]
            if row.get("lean") and row["status"] != "withdrawn":
                targets.update(read_json(root / row["lean"]["config"])["theorem_names"])
        for name, caption in topic.get("highlights", {}).items():
            if name not in targets or not caption.strip():
                raise ValueError(f"Invalid highlighted target {name} in {key}")
    for slug, row in members.items():
        if slug not in by_slug:
            if slug in groups:
                raise ValueError(f"Assign {slug} to a topic explicitly")
            groups[slug] = {"title": row["short_title"], "question": "", "records": [slug]}
            by_slug[slug] = slug
    return groups, by_slug


def library(root):
    path = root / "lean/Math/Library/index.json"
    entries = read_json(path) if path.exists() else {}
    seen = set()
    for module, entry in entries.items():
        names = entry.get("declarations")
        if not (MODULE.fullmatch(module) and module.startswith("Math.Library.")
                and entry.get("title") and entry.get("summary") and isinstance(names, dict) and names):
            raise ValueError(f"Invalid library entry {module}")
        for name, label in names.items():
            if name in seen or not MODULE.fullmatch(name) or not label.strip():
                raise ValueError(f"Invalid or repeated library declaration {name}")
            seen.add(name)
    return entries


def without_comments(text):
    """Preserve line numbers while removing line comments and nested Lean comments."""
    depth = 0
    for line in text.splitlines():
        code = []
        for part in re.split(r"(/-|-/|--)", line):
            if part == "/-":
                depth += 1
            elif depth:
                if part == "-/":
                    depth -= 1
            elif part == "--":
                break
            else:
                code.append(part)
        yield "".join(code)


class SourceIndex:
    """Line anchors for the namespace and declaration syntax used in this project.

    Reject missing or ambiguous anchors. Lean checks the actual exported names.
    The cache lives for just one generation pass.
    """

    def __init__(self, root):
        self.root = root
        self.cache = {}

    def file(self, path):
        if path not in self.cache:
            if not re.fullmatch(r"lean/(?:[A-Za-z0-9_']+/)*[A-Za-z0-9_']+\.lean", path):
                raise ValueError(f"Invalid Lean path {path}")
            text = (self.root / path).read_text(encoding="utf-8")
            stack, locations = [], {}
            for i, code in enumerate(without_comments(text), 1):
                start = re.match(r"\s*namespace\s+([\w.']+)", code)
                end = re.match(r"\s*end\s+([\w.']+)", code)
                if start:
                    stack.append(start[1])
                elif end and stack and end[1] == stack[-1]:
                    stack.pop()
                match = re.match(r"\s*(?:@\[[^\]]+\]\s*)?(?:(?:public|noncomputable|protected)\s+)*"
                                 r"(theorem|lemma|def|abbrev)\s+([\w.']+)", code)
                if match:
                    name = match[2]
                    full = (name.removeprefix("_root_.") if name.startswith("_root_.")
                            else ".".join([*stack, name]))
                    locations.setdefault(full, []).append((i, match[1]))
            self.cache[path] = locations, text.splitlines()
        return self.cache[path]

    def locate(self, path, name):
        matches = self.file(path)[0].get(name, [])
        if len(matches) != 1:
            raise ValueError(f"Expected one definition of {name} in {path}, found {len(matches)}")
        return matches[0]

    def anchor(self, path, name):
        line, _ = self.locate(path, name)
        return f"{path}#L{line}"

    def statement(self, challenge, name):
        """Preview only the local declaration header, without the deliberate proof hole."""
        line, _ = self.locate(challenge, name)
        lines = self.file(challenge)[1]
        block = []
        for part in lines[line - 1:]:
            if block and re.match(r"(?:theorem|lemma|def|namespace|end)\b", part):
                break
            block.append(part)
            if re.search(r"\bsorry\s*$", part):
                signature, count = re.subn(r"\s*:=\s*(?:by\s+)?sorry\s*$", "", "\n".join(block))
                if count:
                    return signature
                break
        return ""

    def targets(self, cfg, meta):
        challenge = module_path(cfg["challenge_module"])
        files = {t["declaration"]: t["file"] for t in meta["status"]["main_results"]}
        if list(files) != cfg["theorem_names"]:
            raise ValueError(f"Main declarations disagree for {challenge}")
        result = {}
        for name, path in files.items():
            result[name] = {"claim": self.anchor(challenge, name), "proof": self.anchor(path, name)}
        return result

    def step(self, step):
        module = step.get("implementation", step["module"])
        path = module_path(module)
        return {n: self.anchor(path, n) for n in step["declarations"]}
