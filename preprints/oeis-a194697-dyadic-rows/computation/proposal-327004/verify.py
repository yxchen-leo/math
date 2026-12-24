"""Check the proposed pair in the pinned A194697 build environment.

Default checks both hypotheses.  --only-local selects only H2 and its
single catalogue input.  No changes to the existing verifier are needed.
"""
from pathlib import Path
import sys

FOLDER = Path(__file__).resolve().parent
sys.path.insert(0, str(FOLDER.parent / "checks"))
import verify_lean as runner
import proof_inputs as source

H2 = "DyadicTopTwo.dyadic_top_two"


def proofs(local):
    result = {} if local else source.local_sources(False)
    names = ["DyadicTopTwo"]
    if not local:
        names += ["DyadicTraps", "ProposalCheck"]
    for name in names:
        text = (FOLDER / (name + ".lean")).read_text(encoding="utf8")
        source.validate(text, name)
        result[name] = text
    return result


def audit_text(raw, local):
    if local:
        return "import DyadicTopTwo\n#print axioms " + H2 + "\n", [H2]
    text, old = source.audit_source(raw, False)
    entries = [H2, "ForkCorner.all_dyadic_traps", "LocalProposal327004.both"]
    more = "".join("#print axioms " + name + "\n" for name in entries)
    return "import ProposalCheck\n" + text + "\n" + more, old + entries


if __name__ == "__main__":
    runner.local_sources = proofs
    runner.audit_source = audit_text
    runner.main()
