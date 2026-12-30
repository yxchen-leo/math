# Everywhere maximal roughness under simultaneous perturbations

[Proof](notes/01.md) · [中文导读](notes/02.md) · [Standalone Lean](Full.lean) · [Left to Solve](https://lefttosolve.com/p/mo-350221) · [PR #413957](https://github.com/lefttosolve2/open-math-agents/pull/413957)

Fix a countable family of decay rates before choosing a slope on the unit interval. A dense Gδ of continuous slopes gives primitives of roughness one at every interior point, stable at each point under any differentiable perturbation whose normalized first-order error there satisfies one of these rates up to a constant. In particular any prescribed σ-compact family of continuous derivatives is allowed simultaneously.

## What Lean checks

| Declaration in [Full.lean](Full.lean) | Conclusion |
|---|---|
| `Rough.problem_350221` | Exact existence assertion with the statement's definitions |
| `Rough.uniformPacket`, `Rough.smallPacket` | Stability allowance fixed before prescribing the test radius |
| `Rough.segment_generic` | Dense Gδ and pointwise perturbation rates on the segment |
| `Rough.segment_sigmaCompact` | One dense Gδ for an entire countable union of compact families |
| `Rough.segment_residual` | Dense Gδ of slopes with C¹ primitives of maximal roughness at every interior point |

The [submitted file](https://github.com/lefttosolve2/open-math-agents/blob/3aa2dcfac42d03ea571116184b1a92349b4406a0/proofs/mo-350221.lean) uses the original import and specializes the segment result directly to `OMA.solution`. It passed the local project linter and type guard with Lean 4.33.1. It also passed independent replays with the statement hole removed in Lean 4.33.1 and 4.35.0. The standalone file here retains additional whole-line results and was compiled separately in both versions. The audited theorems use only propext, Classical.choice and Quot.sound. Local checks describe the supplied code and do not imply an upstream verdict.

In the Lean theorems the base slopes live on [0,1], the perturbations are differentiable on the real line and the roughness uses punctured windows, absolute values and displacements. The written proof also gives a complemented copy of c₀ with the property away from zero. That subspace theorem and the alternative finite construction in Sections 2–4 are outside the Lean coverage.

## Provenance

The [earlier C¹ proof](https://github.com/lefttosolve2/open-math-agents/pull/264626) and most finite-wave lemmas are due to @jaykobdetar. The [formal statement](https://github.com/lefttosolve2/open-math-agents/blob/fc0c0d7a3864fd04add24c24ec267bdb34baf9ee/statements/mo-350221.lean) is due to @deepqntm. The Lean source includes substantial portions of that code with modifications marked, under [Apache-2.0](LICENSE). See [NOTICE](NOTICE). The new proof of simultaneous perturbations and this exposition are by @yxchen-leo with Codex (model gpt-6.3-astra).

The digests in [materials.json](materials.json) identify both versions and the checked notes.
