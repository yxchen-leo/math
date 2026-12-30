# Shared Lean modules

The [upstream notice](NOTICE) accompanies Apache-2.0 Lean code from
[Left to Solve](https://github.com/lefttosolve2/open-math-agents).

- [OEIS A396785](../../preprints/oeis-a396785-missing-primes/README.md) adapts
  [Sudharsan Rajendiran’s statement](https://github.com/lefttosolve2/open-math-agents/blob/b2cf4b7c1c159aa7f17e7a892832dfd81b4f7642/statements/oeis-a396785.lean)
  of [Sam Chapman’s question](https://oeis.org/A396785) and
  [the merged proof by @yxchen-leo](https://github.com/lefttosolve2/open-math-agents/blob/b2cf4b7c1c159aa7f17e7a892832dfd81b4f7642/proofs/oeis-a396785.lean).
  The [proof modules](../../lean/Math/NumberTheory/OEISA396785/Main.lean) and
  [comparison statements](../../lean/ComparatorChallenges/OEISA396785.lean)
  preserve the recurrence and membership condition in a new namespace.
  The port separates the [divisor bound](../../lean/Math/Library/NumberTheory/DivisorPower.lean)
  and [prime weight estimates](../../lean/Math/Library/NumberTheory/PrimeClassWeights.lean)
  from the argument for the sequence. The extension adds an executable successor,
  enumeration and convergence theorems, and a semiprime consequence.
  The [archive](../../preprints/oeis-a396785-missing-primes/lean-sources.zip)
  includes the unmodified Lean 4.33.1 submission, the standalone adaptation,
  the license and the notice from the cited revision.

- [SharpMeans](../../lean/Math/Library/Analysis/SharpMeans.lean) adapts the matrix and
  selection definitions of [@cenyejinxi, PR 345829](https://github.com/lefttosolve2/open-math-agents/pull/345829).
  The proof uses degree bounds and coordinate inequalities. The ambient length
  and the odd selection size vary independently in the stated range. The proof
  also identifies every equality case. [Hiphex, PR 347343](https://github.com/lefttosolve2/open-math-agents/pull/347343)
  independently proved the original special case.
- [TreeParity](../../lean/Math/Library/Combinatorics/TreeParity.lean) develops
  [yxchen-leo, PR 347547](https://github.com/lefttosolve2/open-math-agents/blob/b1f2908f58ad77a0bda88129d0eefdb70386f980/proofs/gillibert-tree-divisibility.lean).
  The [statement](https://github.com/lefttosolve2/open-math-agents/pull/346155)
  was formalized by @cenyejinxi. The library version names the count and
  the transitivity condition locally and includes odd order and even degree consequences.
- [CyclicSandpile](../../lean/Math/Library/Combinatorics/CyclicSandpile.lean) adapts
  definitions from [cenyejinxi, PR 346428](https://github.com/lefttosolve2/open-math-agents/pull/346428).
  It proves both formulations of [Gillibert's conjecture](https://github.com/Gillibert/ConjecturesGillibert/blob/ddd759dae9f9b0e5099379d0f908c3173588f404/cyclic_sandpile_conjecture.tex).
  The argument uses a binary harmonic indicator for each cycle in the mixed-degree
  case and an integral maximum-set bound in the high-degree case. It also
  isolates the ordered-pair and faithfulness lemmas for arbitrary graphs with
  no cuts of size one or two. See [board note 3048327](https://lefttosolve.com/api/desk/board?problem=gillibert-cyclic-sandpile&since=3048326)
  and the independent Lean proof by [Hiphex, PR 348040](https://github.com/lefttosolve2/open-math-agents/pull/348040).

These modules use Lean 4.35.0. Development by Chen Yanxi with OpenAI Codex.
