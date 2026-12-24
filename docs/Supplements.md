# Supplementary proofs in the collection

The six projects below developed additional proofs after their initial releases. The 24 December synchronization incorporates these results from the pinned standalone developments. Earlier local imports such as `PaperChecks` remain available. The independent targets for each paper come from the current [source snapshot](../notices/sources.json). The [previous lists](../notices/previous.md) remain available for comparison.

Use the indicated imports to access the proofs. The [replay procedure](Verification.md) checks the mapped declarations together with the paper results. Registered targets and historical release assets belong to the original repositories.

The local additions are released under this project’s [Apache-2.0 license](../LICENSE). OpenAI Codex (gpt-6.3-astra) assisted with writing and verifying them.

## Bethe permanents and finite covers

The original definitions in (1.1) are used throughout. See Margin.Tilt.product_ceiling for the sharp binomial product bound and Margin.Tilt.one_exception for the unrestricted row theorem. The support cap applies to all other rows. Margin.Cross.normalized_gap gives a quantitative loss on switching a mixed entry between two copies. Margin.Cross.equality_of_double assumes the weak bound at doubled order. The independent stability argument for the original ranges is separate. On the [MO 198423 board](https://lefttosolve.com/p/mo-198423/), yuka30240 gave the complement bound in note 2762309. The single-entry switch and conservation appeared in notes 2512019 and 2512496 by mariebks. The [general non-strict result](https://github.com/yukiiqwq245/Math/blob/da72eb5945121186f9d72424a25da563e4517c8f/Conjecture28/HKV28/Conjecture28.lean#L17-L20) is due to yukiiqwq245. Theorem Margin.Tilt.one_column gives the transposed version.

[Paper](https://github.com/yxchen-leo/constant-margin-matrix-inequality/blob/0b0878534c36618a730a396617ab3b16559bcd0f/output/pdf/ConstantMarginInequality.pdf) · [Alignment](../lean/Palomar/ConstantMargins/formalization.yaml) · [Import Math.LinearAlgebra.ConstantMargins.PaperChecks](../lean/Math/LinearAlgebra/ConstantMargins/PaperChecks.lean)

| Module | Additional declarations |
|---|---:|
| [CrossBoundary](../lean/Math/LinearAlgebra/ConstantMargins/CrossBoundary.lean) | 6 |
| [CrossDouble](../lean/Math/LinearAlgebra/ConstantMargins/CrossDouble.lean) | 6 |
| [CrossEquality](../lean/Math/LinearAlgebra/ConstantMargins/CrossEquality.lean) | 5 |
| [CrossLoss](../lean/Math/LinearAlgebra/ConstantMargins/CrossLoss.lean) | 4 |
| [CrossMass](../lean/Math/LinearAlgebra/ConstantMargins/CrossMass.lean) | 9 |
| [CrossPairs](../lean/Math/LinearAlgebra/ConstantMargins/CrossPairs.lean) | 4 |
| [CrossRange](../lean/Math/LinearAlgebra/ConstantMargins/CrossRange.lean) | 4 |
| [CrossSheets](../lean/Math/LinearAlgebra/ConstantMargins/CrossSheets.lean) | 6 |
| [TiltBlock](../lean/Math/LinearAlgebra/ConstantMargins/TiltBlock.lean) | 7 |
| [TiltComplement](../lean/Math/LinearAlgebra/ConstantMargins/TiltComplement.lean) | 2 |
| [TiltCount](../lean/Math/LinearAlgebra/ConstantMargins/TiltCount.lean) | 5 |
| [TiltKernel](../lean/Math/LinearAlgebra/ConstantMargins/TiltKernel.lean) | 6 |
| [TiltLayers](../lean/Math/LinearAlgebra/ConstantMargins/TiltLayers.lean) | 7 |
| [TiltNumerical](../lean/Math/LinearAlgebra/ConstantMargins/TiltNumerical.lean) | 3 |
| [TiltOne](../lean/Math/LinearAlgebra/ConstantMargins/TiltOne.lean) | 4 |
| [TiltPeak](../lean/Math/LinearAlgebra/ConstantMargins/TiltPeak.lean) | 8 |
| [TiltPlane](../lean/Math/LinearAlgebra/ConstantMargins/TiltPlane.lean) | 5 |
| [TiltProduct](../lean/Math/LinearAlgebra/ConstantMargins/TiltProduct.lean) | 2 |
| [TiltPure](../lean/Math/LinearAlgebra/ConstantMargins/TiltPure.lean) | 6 |
| [TiltRow](../lean/Math/LinearAlgebra/ConstantMargins/TiltRow.lean) | 3 |
| [TiltSparse](../lean/Math/LinearAlgebra/ConstantMargins/TiltSparse.lean) | 6 |
| [TiltTranspose](../lean/Math/LinearAlgebra/ConstantMargins/TiltTranspose.lean) | 4 |
| [TiltWindow](../lean/Math/LinearAlgebra/ConstantMargins/TiltWindow.lean) | 9 |

## Dyadic product series

The supplement uses the notation MO94143.Dyadic.Correction. See first_correction and sharper_error for the expansion with uniform constants 640 and 633. Theorems two_limits and table_rows give the separation and the six numerical rows. For Lemma 5.1, truncation_bounds uses the smaller uniform constants 3 × 10⁻²⁵ and 7692. The subdivision in DyCover uses the same 173 intervals of depth at most 27 as the paper, together with the witnesses in DyPoints. The existing 131-interval proof is independent. Theorems poisson_model, binomial_model and shared_sample distinguish independent counts at different positions from counts from one shared sample.

[Paper](https://github.com/yxchen-leo/dyadic-series/blob/d3596e68cbb03e5270e7c70a2394f421c518ca2f/output/pdf/DyadicSeries.pdf) · [Alignment](../lean/Palomar/DyadicSeries/formalization.yaml) · [Import Math.Analysis.DyadicSeries.PaperChecks](../lean/Math/Analysis/DyadicSeries/PaperChecks.lean)

| Module | Additional declarations |
|---|---:|
| [DyAccuracy](../lean/Math/Analysis/DyadicSeries/DyAccuracy.lean) | 5 |
| [DyBell](../lean/Math/Analysis/DyadicSeries/DyBell.lean) | 5 |
| [DyBernstein](../lean/Math/Analysis/DyadicSeries/DyBernstein.lean) | 4 |
| [DyCalc](../lean/Math/Analysis/DyadicSeries/DyCalc.lean) | 3 |
| [DyCoefficient](../lean/Math/Analysis/DyadicSeries/DyCoefficient.lean) | 11 |
| [DyComparison](../lean/Math/Analysis/DyadicSeries/DyComparison.lean) | 4 |
| [DyCover](../lean/Math/Analysis/DyadicSeries/DyCover.lean) | 4 |
| [DyCut](../lean/Math/Analysis/DyadicSeries/DyCut.lean) | 3 |
| [DyDependence](../lean/Math/Analysis/DyadicSeries/DyDependence.lean) | 2 |
| [DyEnclose](../lean/Math/Analysis/DyadicSeries/DyEnclose.lean) | 4 |
| [DyFourth](../lean/Math/Analysis/DyadicSeries/DyFourth.lean) | 6 |
| [DyHermite](../lean/Math/Analysis/DyadicSeries/DyHermite.lean) | 3 |
| [DyJet](../lean/Math/Analysis/DyadicSeries/DyJet.lean) | 7 |
| [DyLarge](../lean/Math/Analysis/DyadicSeries/DyLarge.lean) | 6 |
| [DyLaws](../lean/Math/Analysis/DyadicSeries/DyLaws.lean) | 5 |
| [DyLeaf](../lean/Math/Analysis/DyadicSeries/DyLeaf.lean) | 5 |
| [DyLimits](../lean/Math/Analysis/DyadicSeries/DyLimits.lean) | 6 |
| [DyMoment](../lean/Math/Analysis/DyadicSeries/DyMoment.lean) | 16 |
| [DyOccupancy](../lean/Math/Analysis/DyadicSeries/DyOccupancy.lean) | 6 |
| [DyPoints](../lean/Math/Analysis/DyadicSeries/DyPoints.lean) | 4 |
| [DyPrefix](../lean/Math/Analysis/DyadicSeries/DyPrefix.lean) | 4 |
| [DyProduct](../lean/Math/Analysis/DyadicSeries/DyProduct.lean) | 11 |
| [DyProfile](../lean/Math/Analysis/DyadicSeries/DyProfile.lean) | 7 |
| [DyQuartic](../lean/Math/Analysis/DyadicSeries/DyQuartic.lean) | 6 |
| [DyReplace](../lean/Math/Analysis/DyadicSeries/DyReplace.lean) | 9 |
| [DyRolle](../lean/Math/Analysis/DyadicSeries/DyRolle.lean) | 2 |
| [DyRows](../lean/Math/Analysis/DyadicSeries/DyRows.lean) | 6 |
| [DySegment](../lean/Math/Analysis/DyadicSeries/DySegment.lean) | 5 |
| [DySingle](../lean/Math/Analysis/DyadicSeries/DySingle.lean) | 5 |
| [DySmall](../lean/Math/Analysis/DyadicSeries/DySmall.lean) | 4 |
| [DyTable](../lean/Math/Analysis/DyadicSeries/DyTable.lean) | 5 |
| [DyTest](../lean/Math/Analysis/DyadicSeries/DyTest.lean) | 2 |
| [DyTruncate](../lean/Math/Analysis/DyadicSeries/DyTruncate.lean) | 5 |
| [DyValues](../lean/Math/Analysis/DyadicSeries/DyValues.lean) | 5 |

## Triangles in polynomial lobes

The proof reads the depth, bit string and outer route from the arguments of each of the 143 block theorems. Independent Lean recursion checks the outer route partition, each lower-subtree length, the test widths and the remaining bits. The counts are 3540 and 73 explicit trials, with 69 additional central leaves. See Lobe.Dual.Survey.Inventory.table_one. The original Lobe.Fixed.IntegerOpt.trial proves (10.1) directly for every feasible centered triangle. At the endpoint and above the threshold, the chord inequality traps the positive contact. A divided difference gives its velocity in the interior. The velocity cancels in the derivative of the width. The resulting logarithmic derivatives give all three sign cases for the optimal ratio, as well as the stationary point.

For real exponents the logarithmic slope places the optimal contact to the right of half height. The variance of the exponent weight and the motion of the contact give the second derivative of the log ratio. The kernel checks all 128 closed cells and proves an upper bound of −0.009526. Together with the Gaussian tails, the 298 individual trials and the neighbor comparisons, this yields a second proof of the three unique maxima. See Lobe.Fixed.Curvature.curvature and the three second comparison theorems. Each of the 15 terminal dyadic brackets also gives a ratio to 25 decimal places.

For the margins in Section 8.2, Lean reads the same 143 blocks as in the cover, checks each explicit trial and proves that the inequalities hold for the real scores. An eight by eight by eight partition verifies the lower bounds for the three pivots at every point in the central box. The exact mass sum and the counts of 25, 52 and 87 test intervals have separate proofs.

[Paper](https://github.com/yxchen-leo/polynomial-lobe-triangles/blob/dbba9ca0a5221cadfc09fb9ad90fbd3f95c8f0fc/output/pdf/LobeTriangles.pdf) · [Alignment](../lean/Palomar/LobeTriangles/formalization.yaml) · [Import Math.Geometry.LobeTriangles.PaperChecks](../lean/Math/Geometry/LobeTriangles/PaperChecks.lean)

| Module | Additional declarations |
|---|---:|
| [CellCover](../lean/Math/Geometry/LobeTriangles/CellCover.lean) | 4 |
| [CentralPivots](../lean/Math/Geometry/LobeTriangles/CentralPivots.lean) | 14 |
| [Contact](../lean/Math/Geometry/LobeTriangles/Contact.lean) | 5 |
| [ContactData](../lean/Math/Geometry/LobeTriangles/ContactData.lean) | 15 |
| [ContactDerivative](../lean/Math/Geometry/LobeTriangles/ContactDerivative.lean) | 3 |
| [ContactPoint](../lean/Math/Geometry/LobeTriangles/ContactPoint.lean) | 8 |
| [ContactRatio](../lean/Math/Geometry/LobeTriangles/ContactRatio.lean) | 5 |
| [ContactSlope](../lean/Math/Geometry/LobeTriangles/ContactSlope.lean) | 7 |
| [ContactTest](../lean/Math/Geometry/LobeTriangles/ContactTest.lean) | 6 |
| [CoverColumns](../lean/Math/Geometry/LobeTriangles/CoverColumns.lean) | 3 |
| [CoverMargins](../lean/Math/Geometry/LobeTriangles/CoverMargins.lean) | 9 |
| [CoverReader](../lean/Math/Geometry/LobeTriangles/CoverReader.lean) | 0 |
| [CoverTotals](../lean/Math/Geometry/LobeTriangles/CoverTotals.lean) | 8 |
| [CurvatureChecks](../lean/Math/Geometry/LobeTriangles/CurvatureChecks.lean) | 1 |
| [GaussianTails](../lean/Math/Geometry/LobeTriangles/GaussianTails.lean) | 7 |
| [GaussianWide](../lean/Math/Geometry/LobeTriangles/GaussianWide.lean) | 4 |
| [IntegerCounts](../lean/Math/Geometry/LobeTriangles/IntegerCounts.lean) | 5 |
| [IntegerGrid](../lean/Math/Geometry/LobeTriangles/IntegerGrid.lean) | 7 |
| [IntegerPrecision](../lean/Math/Geometry/LobeTriangles/IntegerPrecision.lean) | 15 |
| [InteriorTrials](../lean/Math/Geometry/LobeTriangles/InteriorTrials.lean) | 5 |
| [LobeBounds](../lean/Math/Geometry/LobeTriangles/LobeBounds.lean) | 4 |
| [LobeBracket](../lean/Math/Geometry/LobeTriangles/LobeBracket.lean) | 9 |
| [LobeEnvelope](../lean/Math/Geometry/LobeTriangles/LobeEnvelope.lean) | 3 |
| [LobeHessian](../lean/Math/Geometry/LobeTriangles/LobeHessian.lean) | 7 |
| [LobeMoment](../lean/Math/Geometry/LobeTriangles/LobeMoment.lean) | 9 |
| [LobeMotion](../lean/Math/Geometry/LobeTriangles/LobeMotion.lean) | 8 |
| [LobePartials](../lean/Math/Geometry/LobeTriangles/LobePartials.lean) | 8 |
| [LobeQuadratic](../lean/Math/Geometry/LobeTriangles/LobeQuadratic.lean) | 8 |
| [LobeRaw](../lean/Math/Geometry/LobeTriangles/LobeRaw.lean) | 7 |
| [LobeRoot](../lean/Math/Geometry/LobeTriangles/LobeRoot.lean) | 4 |
| [LobeSlope](../lean/Math/Geometry/LobeTriangles/LobeSlope.lean) | 8 |
| [LobeValue](../lean/Math/Geometry/LobeTriangles/LobeValue.lean) | 5 |
| [LobeVariance](../lean/Math/Geometry/LobeTriangles/LobeVariance.lean) | 6 |
| [LobeWidth](../lean/Math/Geometry/LobeTriangles/LobeWidth.lean) | 8 |
| [MarginAll](../lean/Math/Geometry/LobeTriangles/MarginAll.lean) | 1 |
| [MarginFirst](../lean/Math/Geometry/LobeTriangles/MarginFirst.lean) | 7 |
| [MarginGroups](../lean/Math/Geometry/LobeTriangles/MarginGroups.lean) | 7 |
| [MarginSecond](../lean/Math/Geometry/LobeTriangles/MarginSecond.lean) | 7 |
| [MarginThird](../lean/Math/Geometry/LobeTriangles/MarginThird.lean) | 7 |
| [MovingGraph](../lean/Math/Geometry/LobeTriangles/MovingGraph.lean) | 2 |
| [RatioEnclosure](../lean/Math/Geometry/LobeTriangles/RatioEnclosure.lean) | 5 |
| [RealExponent](../lean/Math/Geometry/LobeTriangles/RealExponent.lean) | 11 |
| [SecondComparison](../lean/Math/Geometry/LobeTriangles/SecondComparison.lean) | 7 |
| [StrictCurvature](../lean/Math/Geometry/LobeTriangles/StrictCurvature.lean) | 7 |
| [TerminalBrackets](../lean/Math/Geometry/LobeTriangles/TerminalBrackets.lean) | 3 |
| [WidthDerivative](../lean/Math/Geometry/LobeTriangles/WidthDerivative.lean) | 5 |

## Finite skew Hilbert matrices

The density proportional to p(x)^n has variance 1/(4(2n+3)). The explicit coefficient in the contour estimate diverges as the angle approaches pi. In Section 4.1, see FiniteSigns.all_minors and FiniteSigns.all_rows for the four orders. Lean checks the Gaussian integer divisions and derives the leading minors via the adjugate. A completion of the square gives positivity at the upper endpoints and a negative direction at the lower endpoints. Mathlib bounds for pi and log two suffice for the last column.

[Paper](https://github.com/yxchen-leo/skew-hilbert-norm/blob/1cf14d2041bf9790fee87563e22361d09e9f6386/output/pdf/SkewHilbertNorm.pdf) · [Alignment](../lean/Palomar/SkewHilbert/formalization.yaml) · [Import Math.Analysis.SkewHilbert.PaperChecks](../lean/Math/Analysis/SkewHilbert/PaperChecks.lean)

| Module | Additional declarations |
|---|---:|
| [HilbertAngle](../lean/Math/Analysis/SkewHilbert/HilbertAngle.lean) | 8 |
| [HilbertConcentration](../lean/Math/Analysis/SkewHilbert/HilbertConcentration.lean) | 5 |
| [SignArithmetic](../lean/Math/Analysis/SkewHilbert/SignArithmetic.lean) | 3 |
| [SignForm](../lean/Math/Analysis/SkewHilbert/SignForm.lean) | 8 |
| [SignMatrix](../lean/Math/Analysis/SkewHilbert/SignMatrix.lean) | 8 |
| [SignMinors](../lean/Math/Analysis/SkewHilbert/SignMinors.lean) | 3 |
| [SignNorm](../lean/Math/Analysis/SkewHilbert/SignNorm.lean) | 5 |
| [SignOrder128](../lean/Math/Analysis/SkewHilbert/SignOrder128.lean) | 2 |
| [SignOrder32](../lean/Math/Analysis/SkewHilbert/SignOrder32.lean) | 2 |
| [SignOrder64](../lean/Math/Analysis/SkewHilbert/SignOrder64.lean) | 2 |
| [SignOrder8](../lean/Math/Analysis/SkewHilbert/SignOrder8.lean) | 2 |
| [SignPivot](../lean/Math/Analysis/SkewHilbert/SignPivot.lean) | 3 |
| [SignRecursion](../lean/Math/Analysis/SkewHilbert/SignRecursion.lean) | 0 |
| [SignResults](../lean/Math/Analysis/SkewHilbert/SignResults.lean) | 9 |
| [SignRows](../lean/Math/Analysis/SkewHilbert/SignRows.lean) | 8 |
| [SignSound](../lean/Math/Analysis/SkewHilbert/SignSound.lean) | 3 |

## Grouping smooth Rényi entropy

The proof of (3.2) uses all sorted probability distributions on at most N letters before truncation. It pads with zeros, proves attainment and stability, and realizes the needed residue class with a fixed excess factor c > 1 before taking c down to one. This gives a two-sided bound with remainder o(v_N + v_N^ρ). See EntropyGrouping.FiniteCap.finite_alphabet_asymptotic for the statement in the original variables, power_law for the leading constant, and four_letter_limit for the coefficient 2. The eight values in the table are rounded values for specified sources. They are not assumed to be maximizers for a fixed N.

[Paper](https://github.com/yxchen-leo/smooth-renyi-grouping/blob/e2d444bb9bface40db266e525e4ec506580ed5ea/output/pdf/SmoothGrouping.pdf) · [Alignment](../lean/Palomar/SmoothGrouping/formalization.yaml) · [Import Math.InformationTheory.SmoothGrouping.PaperChecks](../lean/Math/InformationTheory/SmoothGrouping/PaperChecks.lean)

| Module | Additional declarations |
|---|---:|
| [CapDomain](../lean/Math/InformationTheory/SmoothGrouping/CapDomain.lean) | 11 |
| [CapFill](../lean/Math/InformationTheory/SmoothGrouping/CapFill.lean) | 4 |
| [CapFit](../lean/Math/InformationTheory/SmoothGrouping/CapFit.lean) | 3 |
| [CapFlat](../lean/Math/InformationTheory/SmoothGrouping/CapFlat.lean) | 7 |
| [CapGap](../lean/Math/InformationTheory/SmoothGrouping/CapGap.lean) | 4 |
| [CapLaw](../lean/Math/InformationTheory/SmoothGrouping/CapLaw.lean) | 5 |
| [CapLimits](../lean/Math/InformationTheory/SmoothGrouping/CapLimits.lean) | 2 |
| [CapPowers](../lean/Math/InformationTheory/SmoothGrouping/CapPowers.lean) | 9 |
| [CapProfile](../lean/Math/InformationTheory/SmoothGrouping/CapProfile.lean) | 9 |
| [CapRates](../lean/Math/InformationTheory/SmoothGrouping/CapRates.lean) | 7 |
| [CapScale](../lean/Math/InformationTheory/SmoothGrouping/CapScale.lean) | 7 |
| [CapTail](../lean/Math/InformationTheory/SmoothGrouping/CapTail.lean) | 9 |
| [Illustration](../lean/Math/InformationTheory/SmoothGrouping/Illustration.lean) | 16 |
| [LossTerms](../lean/Math/InformationTheory/SmoothGrouping/LossTerms.lean) | 5 |
| [Singleton](../lean/Math/InformationTheory/SmoothGrouping/Singleton.lean) | 3 |

## A trace inequality and its remainder

Section 5 of the trace paper. Lean enumerates the two grids and recovers the displayed rational comparisons, including the equality cases. The published code performs the same tests in Python.

[Paper](https://github.com/yxchen-leo/trace-tilting-inequality/blob/eca506d47983922b3737fdad703def2083ba4dbf/output/pdf/TraceTilting.pdf) · [Alignment](../lean/Palomar/TraceTilting/formalization.yaml) · [Import Math.LinearAlgebra.TraceTilting.PaperChecks](../lean/Math/LinearAlgebra/TraceTilting/PaperChecks.lean)

| Module | Additional declarations |
|---|---:|
| [FiniteChecks](../lean/Math/LinearAlgebra/TraceTilting/FiniteChecks.lean) | 27 |
| [FiniteTables](../lean/Math/LinearAlgebra/TraceTilting/FiniteTables.lean) | 3 |
