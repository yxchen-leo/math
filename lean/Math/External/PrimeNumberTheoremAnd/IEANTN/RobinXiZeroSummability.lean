/- Adapted for Lean 4.35.0 from PrimeNumberTheoremAnd at f8f58c749d6cde8a641348fcd5e4702993651cd6.
   See PORTING.md for the source, changes, attribution and Apache-2.0 terms. -/
module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.External.PrimeNumberTheoremAnd.Mathlib.NumberTheory.LSeries.RiemannXiDivisorZeros

@[expose] public section

/-!
# Absolute fractional moments of the multiplicity-counted xi divisor

These moments justify integration of the Hadamard series against the
continuous cutoff Mellin test.  They are not substituted for the sharper
inverse-square moment in Robin's final estimate.
-/

noncomputable section

open Complex

theorem summable_riemannXiDivisorZero_norm_inv_rpow
    {a : Real} (ha : 1 < a) :
    Summable (fun p : RiemannXiDivisorZeroIndex =>
      (Inv.inv (norm (riemannXiDivisorZeroValue p))) ^ a) := by
  have hMid : (1 : Real) < (1 + a) / 2 := by linarith
  have hMidNonneg : (0 : Real) <= (1 + a) / 2 := by linarith
  have hMidLt : (1 + a) / 2 < a := by linarith
  exact Complex.Hadamard.summable_norm_inv_rpow_divisorZeroIndex₀_of_growth
    hMidNonneg hMidLt differentiable_riemannXi riemannXi_nontrivial
    (riemannXi_entireOfOrderAtMost_one.exists_log_growth hMid hMidNonneg)
