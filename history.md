# History

## 2026-12-30 · Missing primes at division steps

- Added a [proof of the infinitude of A396785](preprints/oeis-a396785-missing-primes/notes/01.md). [Left to Solve PR #416684](https://github.com/lefttosolve2/open-math-agents/pull/416684) was merged with the original infinitude target.
- The [Lean 4.35.0 development](lean/Math/NumberTheory/OEISA396785/Main.lean) also computes the least member above any natural number, enumerates the whole set, determines exactly when the inverse power series converges and gives infinitely many odd semiprime addition steps. The [verification guide](preprints/oeis-a396785-missing-primes/sources.md) separates the 12 comparison targets from the upstream result and links the Lean 4.33.1 sources.
- Extracted [bounds for powers of the divisor count](lean/Math/Library/NumberTheory/DivisorPower.lean) and [weights in residue classes](lean/Math/Library/NumberTheory/PrimeClassWeights.lean) as independent imports.

## 2026-12-28 · Pinned ballistic deposition

- Collected the [paper, source files and proof notes](preprints/ballistic-deposition/README.md) with all 23 program and header files. The [reproduction guide](preprints/ballistic-deposition/sources.md) links each range of dimensions to its checks and records.
- Updated the manuscript links and commands for this directory. The [source and credit record](preprints/ballistic-deposition/credits.md) distinguishes the original publication, the proof posted on the problem board and the current edition. Fifteen other works retain independent repositories.

## 2026-12-24 · First collected edition

- Organized 177 records into 64 topics with separate [paper](docs/Manuscripts.md), [note](docs/Research.md) and [public contribution](docs/Contributions.md) indexes. Multiple records can address the same problem.
- Collected 79 PDFs with their sources. Rebuilt 78 and kept the earlier Pollock PDF as a snapshot. All 16 original repositories were available at the time.
- Added source inventories for 803 notes, 105 working Lean archives and 109 collections of computation files. These historical archives are separate from the 14 integrated proof developments.
- Added a distinction between a dated manuscript link and the source comparison revision, and between an unsigned source and a verified byline.

## 2026-12-24 · Standalone sources and proof coverage

- Synchronized the fourteen integrated developments with their source commits. The 255 earlier independent targets are retained. The [catalogue](lean/CATALOGUE.md) contains 459 targets and 4,793 mapped declarations. The [previous source pins](notices/previous.md) include the earlier names of auxiliary declarations in the powers-of-two proof.
- Added the unconditional comparison for lattice triangle records, the heap invariant for A279609, the independent-width construction for dyadic four-cycles and the parameter and monoid criteria for multiplicative traces. Each paper page records the mathematical scope and any remaining hypotheses.
- Kept the local extraction of the shared signed-digit lemmas and the Robin reduction. Registry references remain tied to their own reviewed commits. Pollock retains its separate Lean 4.33.1 build.

## 2026-12-22 · Local organization

- Grouped the 15 records under [14 research topics](CONTENTS.md). Each of the 255 comparison targets links to its statement, proof and configuration. The aggregate metadata records the configuration relative to `lean/`.
- Indexed the [shared definitions and lemmas](lean/Math/Library/README.md) and [intermediate proofs](lean/Math/Progress/README.md). Separated the three unconditional A279609 steps from the implication using the strict Robin bound.
- Added checks for the layer boundaries and the individual imports. Proof sources, dependency pins and historical registration targets are unchanged.

## 2026-12-21 · Consolidated local library

- Added 802 [supplementary declarations](docs/Supplements.md) and included them in local replay. The public snapshots keep their original lists of verification targets.

- Integrated the current Lean 4.35.0 developments for fourteen papers. The [catalogue](lean/CATALOGUE.md) lists 255 comparison targets among 4,242 mapped declarations. The Pollock project remains linked to its standalone release.
- Added the full OEIS A279609 development including the RH equivalences and the first decrease of the scaled sequence. Updated the planar cosine comparison and its registered standalone snapshot.
- Kept the two intermediate entry points small by sharing the relevant proofs with the full developments. Qualified the disproof for MO 484017 and kept the original name for MO 300445.
- Linked each target to its defining file. Recorded which proofs use additional hypotheses, external computations or paper arguments.

## 2026-12-20 · Initial local collection

- Indexed 15 previously released research projects with immutable links to the paper and source. The standalone repositories, release tags, pull requests and registrations retain their own histories.
- Brought seven Lean 4.35.0 developments with a common dependency lock into one project. The integrated proofs cover 31 independently stated comparison targets. Each project has a separate [verification interface](lean/CATALOGUE.md).
- Split out the square-mean and signed-digit tools as shared modules. Added an explicit progress layer for the four-factor expansion and the conditional Robin reduction.
- Qualified three colliding auxiliary theorem names with their original problem identifiers. The named comparison targets did not change.
- Kept the other source environments at their original commits. The paper index distinguishes an integrated development, a selected step, and a standalone source.

## Recording revisions

Use a dated entry for a new theorem, a stronger or corrected statement, a new proof, a withdrawal or a public registration. Preserve earlier source links. For a correction, state precisely which conclusions and proof inputs change. For a withdrawal, leave the record and link to the explanation.
