# Papers and research records

[Browse by subject](../CONTENTS.md) · [Lean interfaces](../lean/CATALOGUE.md) · [中文维护说明](../docs/Workflow.md)

Each directory has a stable short name and one editable `result.json`. The catalogue tool regenerates the article's `README.md`. The index `notes.md` links to individual notes. The research question, the claim actually proved and the scope of Lean verification can differ.

| Field | What it records |
| --- | --- |
| `slug`, `area`, `title`, `short_title`, `authors` | Stable path, subject, title, catalogue label and documented author credits. An empty list with `byline: "unlisted"` leaves attribution to the source. |
| `references` | Identifiers of related problems, relevant pull requests and optional problem links |
| `status` | Research, preprint, public release or withdrawal. A public release makes no claim about peer review. |
| `scope`, `kind`, `summary`, `summary_zh` | Mathematical scope, short description, precise claim and optional Chinese summary |
| `source` | Where to read the manuscript. Earlier works can also pin the original repository, release and paper digest. |
| `source.local_paper`, `source.local_source` | Repository-relative path to a PDF or a reading note, and the source entry for a typeset manuscript |
| `source.comparison_revision` | Earlier commit that supplied the same PDF for a formal comparison |
| `source.materials` | Inventory of selected notes, computation and archived Lean sources, with content digests |
| `related`, `library` | Related results and reusable library modules. These links carry no additional comparison count. |
| `source.lean`, `source.theorems` | Files and comparison targets in the original standalone checkout |
| `lean` | The local project, independent comparison configuration and per-result metadata |
| `coverage` | Which claims require paper arguments, additional hypotheses or computation |
| `lean.support_module` | Optional import containing the proof interface and additional calculations for local checks |
| `progress` | One group per claim and boundary. Several groups may use the same module. Their declarations are disjoint. |
| `progress[].implementation` | Optional defining module imported by a progress wrapper. Defaults to the entry module itself. |
| `source.registration`, `registration` | Public versions pinned to the original project or to this collection, respectively |

## Examples

The [topic list](../topics.json) links one or more record slugs to the same research question. New records default to a topic of their own. A research record can document just a proved step without a paper, original repository or comparison pair. See the [organization guide](../docs/Structure.md).

- [Integrated paper](planar-cosine-sums/result.json) has an independently compiled statement, a solution and per-result metadata.
- [Intermediate implication](oeis-a279609-rh/result.json) offers the full equivalence and a separately importable conditional reduction.
- [A selected lemma](dyadic-four-cycles/result.json) offers a standalone intermediate calculation alongside the full local comparison.
- [Computer-assisted result](pollock-octahedral-conjecture/result.json) distinguishes the paper's conclusion from the hypotheses in Lean.

Use only the fields supported by the evidence. For an original article placed here, keep a stable link to its authorized publication or use `source.local_paper` for a repository-relative file cleared for redistribution. A paper can be indexed before its Lean interface is ready. Private work stays outside the public records.

See [scope and credit](../docs/Scope.md), [editions](../docs/Editions.md) and the [attachment inventory](../docs/materials.json).
