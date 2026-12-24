module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Analysis.DyadicSeries.DyLaws

/-!
# Counts from a shared sample

Two different cells of the same nonempty sample cannot each contain
the full sample. Each event separately has positive probability.
-/

@[expose] public section
noncomputable section
open Real Filter Finset Topology MeasureTheory
namespace MO94143.Dyadic.Correction

variable {x y : ℝ} {s k : ℕ}

open ProbabilityTheory
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {X : ℕ → Ω → ℕ}

theorem full_cell {j : ℕ} (hl : HasLaw (X j) (binomial s (successProb j)) μ) :
    0 < μ (X j ⁻¹' {s}) := by
  have hz := hl.measureReal_eq (p:=fun u => u = s) (measurableSet_singleton s)
  change μ.real (X j ⁻¹' {s}) = (binomial s (successProb j)).real {s} at hz
  rw [binomial_real_self] at hz
  have hp : 0 < μ.real (X j ⁻¹' {s}) := by
    rw [hz];simp only [successProb];positivity
  exact pos_of_ne_zero (fun h => hp.ne' (by rw [measureReal_def,h,ENNReal.toReal_zero]))

theorem shared_sample (hs : 1 ≤ s)
    (hl : ∀ j, 1 ≤ j → HasLaw (X j) (binomial s (successProb j)) μ)
    (hc : ∀ᵐ w ∂μ, X 1 w + X 2 w ≤ s) : ¬ IndepFun (X 1) (X 2) μ := by
  intro h
  have hz : μ (X 1 ⁻¹' {s} ∩ X 2 ⁻¹' {s}) = 0 := by
    refine measure_mono_null ?_ (ae_iff.mp hc)
    intro w hw
    change ¬ X 1 w + X 2 w ≤ s
    have h₁ : X 1 w = s := hw.1
    have h₂ : X 2 w = s := hw.2
    omega
  rw [h.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton s)
    (measurableSet_singleton s)] at hz
  exact mul_ne_zero (full_cell (hl 1 le_rfl)).ne' (full_cell (hl 2 (by decide))).ne' hz
end MO94143.Dyadic.Correction
