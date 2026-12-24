# Earlier source pins

These links preserve the standalone source locations used before the 24 December 2026 synchronization. The source revision, the latest release and a registry record may identify different commits. See the [source map](sources.json) for current digests and the [paper index](../CONTENTS.md) for the current targets.

| Paper | Earlier source | Earlier target list | Count |
| --- | --- | --- | ---: |
| OEIS A279609 and the Riemann hypothesis | [132c00774](https://github.com/yxchen-leo/A279609-RH/tree/132c007741d8307540f194547c48b58c79d0c57b) | [Comparator](https://github.com/yxchen-leo/A279609-RH/blob/132c007741d8307540f194547c48b58c79d0c57b/lean/comparator.json) | 13 |
| Partial circulant products and entropy | [0f006f112](https://github.com/yxchen-leo/circulant-entropy/tree/0f006f11276544efce2be28333bef13f280ebcc5) | [Comparator](https://github.com/yxchen-leo/circulant-entropy/blob/0f006f11276544efce2be28333bef13f280ebcc5/lean/comparator.json) | 22 |
| Completed group rings | [cf579e4a8](https://github.com/yxchen-leo/completed-group-ring-torsion/tree/cf579e4a84c028cb15285ac6f66f562e30757a5a) | [Comparator](https://github.com/yxchen-leo/completed-group-ring-torsion/blob/cf579e4a84c028cb15285ac6f66f562e30757a5a/lean/comparator.json) | 16 |
| Bethe permanents and finite covers | [0b0878534](https://github.com/yxchen-leo/constant-margin-matrix-inequality/tree/0b0878534c36618a730a396617ab3b16559bcd0f) | [Comparator](https://github.com/yxchen-leo/constant-margin-matrix-inequality/blob/0b0878534c36618a730a396617ab3b16559bcd0f/lean/comparator.json) | 30 |
| Dyadic four-cycle obstructions | [9285d7919](https://github.com/yxchen-leo/dyadic-four-cycles/tree/9285d791983e9ab35c304d020b8d2735fb4d8f39) | [Comparator](https://github.com/yxchen-leo/dyadic-four-cycles/blob/9285d791983e9ab35c304d020b8d2735fb4d8f39/lean/comparator.json) | 15 |
| Dyadic product series | [d3596e68c](https://github.com/yxchen-leo/dyadic-series/tree/d3596e68cbb03e5270e7c70a2394f421c518ca2f) | [Comparator](https://github.com/yxchen-leo/dyadic-series/blob/d3596e68cbb03e5270e7c70a2394f421c518ca2f/lean/comparator.json) | 10 |
| Permutations avoiding 1234 and 1324 | [5c4ce5031](https://github.com/yxchen-leo/permutation-non-d-finiteness/tree/5c4ce503174684a1e0e746f480b6292f18fe021a) | [Comparator](https://github.com/yxchen-leo/permutation-non-d-finiteness/blob/5c4ce503174684a1e0e746f480b6292f18fe021a/lean/comparator.json) | 12 |
| Planar cosine sums | [0e9431de2](https://github.com/yxchen-leo/planar-cosine-sums/tree/0e9431de23ba65028102552ed44c67ac06bf0908) | [Comparator](https://github.com/yxchen-leo/planar-cosine-sums/blob/0e9431de23ba65028102552ed44c67ac06bf0908/lean/comparator.json) | 10 |
| Triangles in polynomial lobes | [dbba9ca0a](https://github.com/yxchen-leo/polynomial-lobe-triangles/tree/dbba9ca0a5221cadfc09fb9ad90fbd3f95c8f0fc) | [Comparator](https://github.com/yxchen-leo/polynomial-lobe-triangles/blob/dbba9ca0a5221cadfc09fb9ad90fbd3f95c8f0fc/lean/comparator.json) | 32 |
| Parameter-free traces | [4124208a1](https://github.com/yxchen-leo/powers-of-two-traces/tree/4124208a1538022c212820c50dfaa28692ac31c3) | [Comparator](https://github.com/yxchen-leo/powers-of-two-traces/blob/4124208a1538022c212820c50dfaa28692ac31c3/lean/comparator.json) | 8 |
| Strict records of lattice triangles | [462f4b175](https://github.com/yxchen-leo/record-lattice-triangles/tree/462f4b175e0bc95f156b643bc086ae3ee3e48388) | [Comparator](https://github.com/yxchen-leo/record-lattice-triangles/blob/462f4b175e0bc95f156b643bc086ae3ee3e48388/lean/comparator.json) | 31 |
| Finite skew Hilbert matrices | [1cf14d204](https://github.com/yxchen-leo/skew-hilbert-norm/tree/1cf14d2041bf9790fee87563e22361d09e9f6386) | [Comparator](https://github.com/yxchen-leo/skew-hilbert-norm/blob/1cf14d2041bf9790fee87563e22361d09e9f6386/lean/comparator.json) | 35 |
| Grouping smooth Rényi entropy | [e2d444bb9](https://github.com/yxchen-leo/smooth-renyi-grouping/tree/e2d444bb9bface40db266e525e4ec506580ed5ea) | [Comparator](https://github.com/yxchen-leo/smooth-renyi-grouping/blob/e2d444bb9bface40db266e525e4ec506580ed5ea/lean/comparator.json) | 9 |
| A trace inequality and its remainder | [eca506d47](https://github.com/yxchen-leo/trace-tilting-inequality/tree/eca506d47983922b3737fdad703def2083ba4dbf) | [Comparator](https://github.com/yxchen-leo/trace-tilting-inequality/blob/eca506d47983922b3737fdad703def2083ba4dbf/lean/comparator.json) | 12 |

## Parameter-free traces

The current development retains the eight original independent targets. The following auxiliary declarations belonged to the earlier proof. Their original sources remain available at the pinned revision. They are excluded from the current counts and import checks.

- [`DyadicTrace.BD.parameters`](https://github.com/yxchen-leo/powers-of-two-traces/blob/4124208a1538022c212820c50dfaa28692ac31c3/lean/ComplexParameters.lean)
- [`DyadicTrace.Combination.cleared`](https://github.com/yxchen-leo/powers-of-two-traces/blob/4124208a1538022c212820c50dfaa28692ac31c3/lean/ComplexParameters.lean)
- [`DyadicTrace.Combination.component`](https://github.com/yxchen-leo/powers-of-two-traces/blob/4124208a1538022c212820c50dfaa28692ac31c3/lean/ComplexParameters.lean)
- [`DyadicTrace.Combination.finiteSupport`](https://github.com/yxchen-leo/powers-of-two-traces/blob/4124208a1538022c212820c50dfaa28692ac31c3/lean/ComplexParameters.lean)
- [`DyadicTrace.Combination.isZero`](https://github.com/yxchen-leo/powers-of-two-traces/blob/4124208a1538022c212820c50dfaa28692ac31c3/lean/ComplexParameters.lean)
- [`DyadicTrace.Diff.isZero`](https://github.com/yxchen-leo/powers-of-two-traces/blob/4124208a1538022c212820c50dfaa28692ac31c3/lean/DyadicTrace.lean)
- [`DyadicTrace.Expr.parameters`](https://github.com/yxchen-leo/powers-of-two-traces/blob/4124208a1538022c212820c50dfaa28692ac31c3/lean/ComplexParameters.lean)
- [`DyadicTrace.normalize`](https://github.com/yxchen-leo/powers-of-two-traces/blob/4124208a1538022c212820c50dfaa28692ac31c3/lean/DyadicTrace.lean)
- [`DyadicTrace.totalEq`](https://github.com/yxchen-leo/powers-of-two-traces/blob/4124208a1538022c212820c50dfaa28692ac31c3/lean/DyadicTrace.lean)
