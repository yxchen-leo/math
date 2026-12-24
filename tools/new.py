"""Prepare a research record in an ignored local workspace. Nothing is published."""
import argparse
import json
from pathlib import Path
import re

from catalogue import ROOT, SCOPES


def create(slug, title, area, question, summary, scope="progress", author=None, root=ROOT):
    if not re.fullmatch(r"[a-z0-9]+(-[a-z0-9]+)*", slug):
        raise ValueError("Choose a stable lower-case slug with hyphens, e.g. oeis-a123456")
    if not re.fullmatch("[A-Z][A-Za-z0-9]*", area):
        raise ValueError("Use a Lean subject such as Analysis or NumberTheory")
    if scope not in SCOPES or not all(x.strip() for x in (title, question, summary)):
        raise ValueError("Provide a title, question and a precise statement of progress")
    staging = root / ".local" / "drafts"
    if not staging.resolve().is_relative_to(root.resolve()):
        raise ValueError("Drafts must stay in the local workspace")
    target = staging / slug
    if (root / "preprints" / slug).exists() or target.exists():
        raise FileExistsError(f"{slug} already exists. Amend the existing record or choose a different slug.")
    record = dict(slug=slug, title=title, short_title=title, area=area,
                  authors=author or [], status="research", kind=SCOPES[scope],
                  scope=scope, summary=summary, references={"problem":question, "pull_requests":[]})
    target.mkdir(parents=True, exist_ok=False)
    (target / "result.json").write_text(json.dumps(record, ensure_ascii=False, indent=2)+"\n",
                                        encoding="utf-8", newline="\n")
    return target


def main():
    cmd=argparse.ArgumentParser(description=__doc__)
    cmd.add_argument("slug")
    for opt in ("title", "area", "question", "summary"):
        cmd.add_argument("--"+opt, required=True)
    cmd.add_argument("--author",action="append",help="One verified author per option. Fill in before indexing.")
    cmd.add_argument("--scope", choices=list(SCOPES), default="progress")
    arg=cmd.parse_args()
    print("Local record:", create(**vars(arg)))
    print("Review the scope and authorship before copying the record into preprints/. See docs/Workflow.md.")


if __name__=="__main__":
    main()
