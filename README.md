# Math

Mathematical papers, proofs and research notes collected by Chen Yanxi (陈彦熹).

[中文导读](README.zh-CN.md) · [All results](CONTENTS.md) · [Papers](docs/Manuscripts.md) · [Topics](topics/README.md) · [Notes](docs/Research.md) · [Lean](lean/CATALOGUE.md)

The collection has 180 records across 65 topics. The [paper list](docs/Manuscripts.md) links directly to 81 PDFs and their sources. The [notes](docs/Research.md) include partial results, unsuccessful approaches, corrections and comparisons with prior work. Each record states its exact scope, credits and available checks. Related drafts and extensions may address the same question.

## Start with a question

| Question | What to read |
| --- | --- |
| Given a prime that never occurs as a division result in A381466, how can we find the next one? | [Proof and enumeration of A396785](preprints/oeis-a396785-missing-primes/notes/01.md) and [executable Lean code](preprints/oeis-a396785-missing-primes/sources.md) |
| Can every finite maximal code be rearranged into a prefix code? | [A 324-word counterexample](preprints/commutative-equivalence-maximal-codes/paper.pdf) and [the 88-word obstruction](preprints/commutative-equivalence-maximal-codes/README.md) |
| Which shifts preserve coefficientwise Turán bounds? | [Original positivity theorem and optimal shifts](topics/gegenbauer-turan/README.md) |
| Is there a moment representation for growth rates on the Stern tree? | [Nonrepresentability along arithmetic progressions](preprints/stern-diatomic-growth-moments/README.md) |
| Which rational densities occur for ternary quadratic forms? | [A restriction above 2/3](preprints/ternary-quadratic-density/paper.pdf) and [related density problems](topics/quadratic-density/README.md) |
| Does monotonicity of OEIS A279609 imply RH? | [The equivalence and the first scaled decrease](preprints/oeis-a279609-rh/README.md). RH remains open. |
| When must a lattice-triangle record be divisible by six? | [Both record conjectures](preprints/record-lattice-triangles/README.md) and [their independent Lean statements](lean/docs/lattice-triangle-records.md) |
| What remains open in the sieve approach to A006512? | [The missing parity estimate](preprints/oeis-a006512-sieve-reductions/README.md) |

Fifteen papers retain independent repositories. Their records link to fixed revisions and original notices. The [pinned ballistic deposition paper](preprints/ballistic-deposition/README.md) and its [reproducible computations](preprints/ballistic-deposition/sources.md) are maintained here. New results are organized by [topic](topics/README.md) in this collection.

[Public contributions](docs/Contributions.md) identify earlier proof submissions, including work on individual subgoals. [Scope and attribution](docs/Scope.md) explains the distinction between a paper, its formalized statements and a reviewed version.

## Read offline

Use Python 3.11 or newer in the repository root.

```sh
python -m pip install -r tools/requirements.txt
python tools/explore.py
```

Open `build/index.html` to search by problem number, PR, topic or theorem. The browser uses relative links to the collection. The [Markdown index](CONTENTS.md) works directly on GitHub. For the optional PDF toolchain see [Rebuilding the papers](docs/Editions.md).

## Reuse a proof

The [Lean 4.35.0 project](lean/README.md) contains 16 integrated developments and 33 shared library modules. Its 476 comparison targets are included in 4,850 mapped declarations. Archived source packages preserve separate working versions and dependencies. They make no contribution to these counts.

```lean
import Math.Library.Analysis.RectMean
import Math.Analysis.PlanarCosineSums.Main

#check RectMean.mean
#check PlanarCosineSumsClaim.attainment
```

| Entry point | Contents |
| --- | --- |
| [`Math.Library`](lean/Math/Library/README.md) | Reusable definitions and lemmas, indexed by module |
| [`Math.Results`](lean/CATALOGUE.md) | Integrated paper results with their original hypotheses |
| [`Math.Progress`](lean/Math/Progress/README.md) | Individual steps and conditional implications |
| [`Math`](lean/Math.lean) | Library and results. Import progress modules separately. |

The [comparison files](lean/ComparatorChallenges/README.md) give independent statements for individual developments. The [aggregate metadata](lean/formalization.yaml) serves as an index. Public registrations remain attached to the repository and commit actually reviewed.

## Contribute and verify

[Add a result](docs/Workflow.md) · [Check the collection](docs/Verification.md) · [Source provenance](notices/README.md) · [History](history.md)

The project software is available under [Apache-2.0](LICENSE). Manuscripts, figures, upstream material and separately licensed works retain their own terms. See [NOTICE](NOTICE) and the notices in each record.
