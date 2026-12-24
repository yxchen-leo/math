# Lean library

[Reusable tools](Math/Library/README.md) · [Paper interfaces](CATALOGUE.md) · [Intermediate results](Math/Progress/README.md) · [Independent claims](ComparatorChallenges/README.md) · [Verification instructions](../docs/Verification.md)

The project uses **Lean 4.35.0** and a [committed dependency lock](lake-manifest.json). Mathlib is pinned at [56a005855ea1](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679).

## Build a slice

From this directory, with elan installed, fetch the pinned dependency cache once. Build a leaf module to avoid processing the whole library.

```sh
lake exe cache get
lake build Math.Library.Analysis.RectMean
lake build Math.Analysis.PlanarCosineSums.Main
```

Use `lake build Math` for the stable library and all integrated paper results. Use `lake build Math.Progress` for the opt-in intermediate results. The independent statement files are compiled using `lake build ComparatorChallenges`.

## Import boundaries

| Module | Role |
| --- | --- |
| [Math.Library.Analysis.RectMean](Math/Library/Analysis/RectMean.lean) | Normalized spatial means on growing squares |
| [Math.Library.NumberTheory.SignedDigits](Math/Library/NumberTheory/SignedDigits.lean) | Signed binary expansions of bounded integers |
| [Math.Algebra](Math/Algebra.lean), [Math.Analysis](Math/Analysis.lean), [Math.Combinatorics](Math/Combinatorics.lean), [Math.Geometry](Math/Geometry.lean), [Math.InformationTheory](Math/InformationTheory.lean), [Math.LinearAlgebra](Math/LinearAlgebra.lean), [Math.Logic](Math/Logic.lean), [Math.NumberTheory](Math/NumberTheory.lean) | Results grouped by subject |
| [Math.Progress.Combinatorics.DyadicFourCycles](Math/Progress/Combinatorics/DyadicFourCycles.lean) | Expansion of a product into signed terms |
| [Math.Progress.NumberTheory.OEISA279609.RobinReduction](Math/Progress/NumberTheory/OEISA279609/RobinReduction.lean) | Conditional implication from the strict Robin inequality |

The paper modules depend on shared tools. The default entry point excludes the opt-in progress wrappers. The wrappers import shared proofs from `Math.Support`. The `Math.External` modules retain the attribution of the Robin, prime number theorem and OAI dependencies. A proof can be promoted into the library when its hypotheses, names and provenance are stable. All named comparison targets retain their original names. Three independent projects used the same helper name `OMA.solution`. Their helpers are now `OMA.S_oeis_a076823.solution`, `OMA.S_mo_441947.solution` and `OMA.S_mo_176987.solution`. The auxiliary disproof for MO 484017 is `OMA.S_mo_484017.disproof`, distinct from `OMA.disproof` for MO 300445. See the [source map](../notices/sources.json) for the exact changes.

## Consume the library

From another Lean 4.35.0 project in a directory next to the repository, use the following entry in its `lakefile.toml`. The relative path starts at the consuming project.

```toml
[[require]]
name = "Math"
path = "../math/lean"
```

Run `lake update Math` in the consuming project. A small use of the shared library is

```lean
import Math.Library.Analysis.RectMean

example (a : ℝ) : RectMean.Has (fun _ => a) a := RectMean.cst a

example {a b : ℝ} {f g : RectMean.Point → ℝ}
    (hf : RectMean.Has f a) (hg : RectMean.Has g b) :
    RectMean.Has (fun z => f z + g z) (a + b) := hf.add hg
```

Save the example to `Example.lean`. Run `lake build Math.Library.Analysis.RectMean` and `lake env lean Example.lean` in the consuming project. For reproducible publication, replace that local dependency with a public Git dependency pinned to a full commit, using `subDir = "lean"`. A sibling path cannot be used for an independent Palomar submission because it leaves the submitted checkout.

## Verification boundary

[formalization.yaml](formalization.yaml) is the aggregate catalogue, written using the JSON subset of YAML. Each main declaration has a defining `file` and a `comparator_config` relative to this directory. The [topic pages](../CONTENTS.md) link to both sides by line number. Each individual project has its own metadata under [Palomar](Palomar/README.md). The official submission uses the selected per-result file. Building the aggregate target never loads any independent challenge.
