import Mathlib.Dynamics.Flow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring

/-!
# Two steps in the single-time circle-coordinate obstruction

Companion to the written supplement to MathOverflow 239470.
The first two lemmas average a real displacement cocycle along a flow.
The final one gives a uniform gap from all maps returning one phase.
Lifting, smooth approximation, the bundle construction and the gauge
theory obstruction are outside this file.
-/

noncomputable section
open MeasureTheory
namespace FlowReturn

/-- Slide both endpoints of an integral with continuous integrand. -/
theorem shift_integral {f : ℝ → ℝ} (hf : Continuous f) (T s : ℝ) :
    HasDerivAt (fun r => ∫ t in r..T + r, f t) (f (T + s) - f s) s := by
  have a := (hf.integral_hasStrictDerivAt 0 (T + s)).hasDerivAt.comp s
    ((hasDerivAt_id' s).const_add T)
  have b := (hf.integral_hasStrictDerivAt 0 s).hasDerivAt
  rw [mul_one] at a
  apply (a.sub b).congr_of_eventuallyEq
  apply Filter.Eventually.of_forall
  intro r
  change _ = (∫ t in (0 : ℝ)..T + r, f t) - ∫ t in (0:ℝ)..r, f t
  apply eq_sub_iff_add_eq.mpr
  rw [add_comm, intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)]

/-- The derivative of the lifted average multiplied by the length T. -/
theorem averaged_displacement_deriv {M : Type*} [TopologicalSpace M]
    (Ψ : Flow ℝ M) (D : ℝ → M → ℝ)
    (hD : ∀ x, Continuous (fun t => D t x))
    (hc : ∀ t s x, D (t + s) x = D t (Ψ s x) + D s x)
    (T s : ℝ) (x : M) :
    HasDerivAt (fun r => T * D r x + ∫ t in (0 : ℝ)..T, D t (Ψ r x))
      (D T (Ψ s x)) s := by
  have a := shift_integral (hD x) T s
  rw [hc T s x, add_sub_cancel_right] at a
  apply a.congr_of_eventuallyEq
  apply Filter.Eventually.of_forall
  intro r
  have e : (fun t => D t (Ψ r x)) = fun t => D (t + r) x - D r x :=
    funext fun t => by rw [hc t r x, add_sub_cancel_right]
  dsimp only
  rw [e]
  have B : Continuous (fun t => D (t + r) x) := (hD x).comp (continuous_id.add continuous_const)
  rw [intervalIntegral.integral_sub (B.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)]
  rw [intervalIntegral.integral_const,
    intervalIntegral.integral_comp_add_right (fun t => D t x),
    zero_add, sub_zero, smul_eq_mul]
  ring

/-- A uniform phase difference separates A from every map with a phase return. -/
theorem phase_gap {M Y : Type*} [MetricSpace M] [CompactSpace M] [MetricSpace Y]
    {π : M → Y} (hπ : Continuous π) {A : M → M}
    {η : ℝ} (hη : 0 < η) (hA : ∀ x, η ≤ dist (π (A x)) (π x)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ B : M → M, (∃ x, π (B x) = π x) →
      ∃ x, ε ≤ dist (A x) (B x) := by
  obtain ⟨ε, hε, h⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hπ) η hη
  refine ⟨ε, hε, ?_⟩
  rintro B ⟨x, hx⟩
  refine ⟨x, le_of_not_gt ?_⟩
  intro hlt
  have bad := h hlt
  rw [hx] at bad
  exact (not_lt_of_ge (hA x)) bad

end FlowReturn
end

