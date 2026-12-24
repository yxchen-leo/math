"""Generate a local, self-contained document browser from the same paper records."""
import json
from pathlib import Path
from urllib.parse import urlsplit
from catalogue import ROOT, records, read_json, module_path
from navigation import SourceIndex, library, topics


def final_record(src, base):
    """Keep standalone final checks out of the shared project's target count."""
    record = src.get("final_check")
    if not record:
        return None
    keys = ("specification", "proof", "log", "manifest")
    return dict(names=record["theorems"], files={k: base + record[k] for k in keys})


def entries(root=ROOT):
    rows=[]
    papers = records(root)
    groups, membership = topics(root, papers)
    sources = SourceIndex(root)
    inventory = root / "docs/materials.json"
    materials = read_json(inventory) if inventory.exists() else {}
    for row in papers:
        key = membership[row["slug"]]
        topic = groups[key]
        src=row.get("source",{})
        r=row.get("references",{})
        reg=src.get("registration")
        item=dict(slug=row["slug"],title=row["title"],area=row["area"],question=r.get("problem",""),
                  label=row["short_title"],summary=row["summary"],zh=row.get("summary_zh",""),
                  kind=row["kind"],scope=row["scope"],status=row["status"],paper=src.get("paper_url",""),
                  version=src.get("release",""),lean=src.get("toolchain",""),commit=src.get("revision",""),
                  repository=src.get("repository",""),reg=row.get("registration") or reg,prior=reg if row.get("registration") else None,
                  local_reg=bool(row.get("registration")),steps=[],goals=[],targets={},
                  topic=key,topic_title=topic["title"],topic_question=topic["question"])
        attachments = materials.get(row["slug"], {})
        item.update(pages=src.get("pages", 0), source=src.get("local_source", ""),
                    notes=attachments.get("notes", 0), archive=attachments.get("lean", 0),
                    computation=attachments.get("computation", 0),
                    library=row.get("library", []), prs=r.get("pull_requests", []),
                    original_pr=r.get("related_pr"), credits=row.get("authors", []),
                    external=r.get("left_to_solve", ""),
                    studies=[x["revision"] for x in r.get("branches", [])])
        item["original"] = src.get("theorems", [])
        item["coverage"] = row.get("coverage", "")
        item["declarations"] = []
        if src.get("lean"):
            base = "https://github.com/"+src["repository"]+"/blob/"+src["revision"]+"/"
            item["final"] = final_record(src, base)
            item["original_claim"] = base + src["lean"]["challenge"]
            item["original_solution"] = base + src["lean"]["solution"]
        if item["paper"] and urlsplit(item["paper"]).scheme!="https":
            raise ValueError(f"Expected an HTTPS paper link for {item['slug']}")
        if "local_paper" in src:
            item["paper"]="../"+src["local_paper"]
        if row["status"]!="withdrawn":
            for st in row.get("progress",[]):
                item["steps"].append({**st,"file":module_path(st["module"]),"links":sources.step(st)})
            if row.get("lean"):
                p=row["lean"]
                c=read_json(root/p["config"])
                from audit import load_meta
                meta = load_meta(root / p["metadata"])
                item["targets"] = sources.targets(c, meta)
                for name, entry in item["targets"].items():
                    entry["label"] = topic.get("highlights", {}).get(name, "")
                    entry["statement"] = sources.statement(module_path(c["challenge_module"]), name)
                for claim in meta["alignment"]["statements"]:
                    if claim["status"] == "proved":
                        item["declarations"].append([claim["lean"], claim["module"], claim["source"]])
                item.update(module=c["solution_module"],goals=c["theorem_names"],
                            proof=module_path(c["solution_module"]),challenge=module_path(c["challenge_module"]),
                            metadata=p["metadata"],config=p["config"])
        rows.append(item)
    return rows


def public_modules(root=ROOT):
    sources = SourceIndex(root)
    rows = []
    for mod, entry in library(root).items():
        path = module_path(mod)
        rows.append(dict(module=mod, area=mod.split(".")[2], file=path, title=entry["title"],
                         summary=entry["summary"], declarations=[
                             [name, sources.anchor(path,name), note]
                             for name,note in entry["declarations"].items()]))
    return rows


def render(root=ROOT):
    template=(root/"tools"/"browser.html.in").read_text(encoding="utf8")
    text=json.dumps(entries(root),ensure_ascii=False,separators=(",",":")).replace("<",r"\u003c")
    tools=json.dumps(public_modules(root),ensure_ascii=False,separators=(",",":")).replace("<",r"\u003c")
    if template.count("__CATALOGUE__")!=1:
        raise ValueError("Missing catalogue placeholder")
    output=root/"build"/"index.html"
    output.parent.mkdir(exist_ok=True)
    output.write_text(template.replace("__LIBRARY__",tools).replace("__CATALOGUE__",text),
                      encoding="utf8",newline="\n")
    return output


if __name__=="__main__":
    print(render())
