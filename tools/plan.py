"""Print a read-only verification plan. Never authenticates, submits or registers."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess

from catalogue import ROOT, read_json, records


def git(*args):
    r=subprocess.run(["git",*args],cwd=ROOT,text=True,capture_output=True,encoding="utf8")
    return r.stdout.strip() if r.returncode==0 else ""


def plan(key, repo=None, root=ROOT):
    choices={Path(r["lean"]["config"]).stem:r for r in records(root)
             if "lean" in r and r["status"]!="withdrawn"}
    if key not in choices:
        raise ValueError("Choose an active key from "+", ".join(sorted(choices)))
    row=choices[key]
    cfg=row["lean"]
    data=read_json(root/cfg["config"])
    info={"result": row["title"],"mode":"local-plan-only",
          "project_path":cfg["project"],"comparator_config_path":cfg["config"],
          "formalization_metadata_path":cfg["metadata"],"theorem_names":data["theorem_names"]}
    if root==ROOT and git("rev-parse","--show-toplevel") and Path(git("rev-parse","--show-toplevel")).resolve()==ROOT.resolve():
        commit=git("rev-parse","--verify","HEAD")
        if re.fullmatch("[0-9a-f]{40}",commit) and not git("status","--porcelain"):
            info["local_commit"]=commit
    if repo:
        if not re.fullmatch("[A-Za-z0-9-]+/[A-Za-z0-9._-]+",repo):
            raise ValueError("Repository must be owner/name")
        raw=chr(0).join([repo.lower(),cfg["project"],cfg["config"]])
        digest=sha256(raw.encode()).hexdigest()
        info["identity_lookup"]="https://data.palomar-registry.org/registration-identities/"+digest+".json"
    prior=row.get("source",{}).get("registration")
    if prior:
        info["standalone_record"]={"repository":row["source"]["repository"],"id":prior["id"],"version":prior["version"]}
        info["caution"]="Original repository only. Confirm identity before any new submission."
    if row.get("registration"):
        registration = row["registration"]
        info["collection_record"] = {k: registration[k] for k in ("repository","id","version","commit")}
        info["caution"] = "Check the collection identity and public version list before selecting an existing ID."
    return info


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("key")
    p.add_argument("--repository",help="Calculate a public identity URL for owner/name, without requesting it.")
    args=p.parse_args()
    try:
        print(json.dumps(plan(args.key,args.repository),ensure_ascii=False,indent=2))
    except ValueError as error:
        p.error(str(error))
