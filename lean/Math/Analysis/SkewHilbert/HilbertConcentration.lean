module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Analysis.SkewHilbert.Sampling
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The mass around the stationary speed of a logarithmic phase

The squared distance to the midpoint has an exact integral. An indicator
bound then gives concentration with an explicit rate. The statement
about the angular threshold quantifies over fixed admissible angles.
-/

@[expose] public section
noncomputable section
namespace HilbertEdge
open Filter MeasureTheory intervalIntegral
open scoped Topology Real

theorem phase_speed (A : ℝ) {x : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    HasDerivAt (fun t => A * (Real.log t - Real.log (1-t))) (A / bump x) x := by
  have hp := hx.1
  have hq := sub_pos.mpr hx.2
  convert (((hasDerivAt_id' x).log hp.ne').sub
    (((hasDerivAt_id' x).const_sub 1).log hq.ne')).const_mul A using 1
  unfold bump
  field_simp
  ring

theorem speed_min {A x : ℝ} (ha : 0 < A) (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    4*A ≤ A / bump x ∧ (A / bump x = 4*A ↔ x = 1/2) := by
  have hp : 0 < bump x := mul_pos hx.1 (sub_pos.mpr hx.2)
  rw [le_div_iff₀ hp,div_eq_iff hp.ne']
  constructor
  · unfold bump
    nlinarith [mul_nonneg ha.le (sq_nonneg (x-1/2))]
  constructor
  · intro h
    unfold bump at h
    have he : (x - 1/2)^2 = 0 := (mul_eq_zero.mp
      (show A*(x - 1/2)^2 = 0 by linarith)).resolve_left ha.ne'
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp he)
  · rintro rfl
    unfold bump
    ring

/-- Exact second moment about the midpoint for the density proportional to p^n. -/
theorem center_variance (n : ℕ) :
    (∫ x in (0:ℝ)..1, (x-1/2)^2 * bump x^n) = mass n / (4*(2*(n:ℝ)+3)) := by
  have eq (x : ℝ) : (x-1/2)^2 * bump x^n = 1/4 * bump x^n - bump x^(n+1) := by
    rw [pow_succ]
    unfold bump
    ring
  simp_rw [eq]
  have h (j : ℕ) : Continuous (fun x => bump x^j) := cbump.pow _
  have hc : Continuous (fun x => (1:ℝ)/4 * bump x^n) := continuous_const.mul (h n)
  rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _)
    ((h (n+1)).intervalIntegrable _ _),intervalIntegral.integral_const_mul]
  change 1/4 * mass n - mass (n+1) = _
  rw [eq_div_iff (by positivity : 4*(2*(n:ℝ)+3) ≠ 0)]
  linarith [mass_step n]

theorem mass_away (n : ℕ) {r : ℝ} (hr : 0 < r) :
    0 ≤ tailMass n r / mass n ∧
    tailMass n r / mass n ≤ 1 / ((4*(2*(n:ℝ)+3))*r^2) := by
  let S := {x : ℝ | r ≤ |x-1/2|}
  let f := S.indicator (fun t => bump t^n)
  have hs : MeasurableSet S := measurableSet_le measurable_const (by fun_prop)
  have hi : IntervalIntegrable f volume 0 1 := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      ((cbump.pow n).intervalIntegrable 0 1)).indicator hs
  have hp : ∀ x ∈ Set.Icc (0:ℝ) 1, 0 ≤ f x := by
    intro x hx
    exact Set.indicator_nonneg (fun _ _ => pow_nonneg (bump_nn hx) _) _
  have hm := mass_pos n
  constructor
  · exact div_nonneg (intervalIntegral.integral_nonneg zero_le_one hp) hm.le
  have ht : r^2 * tailMass n r ≤ mass n / (4*(2*(n:ℝ)+3)) := by
    change r^2 * (∫ x in (0:ℝ)..1, f x) ≤ _
    rw [← center_variance,← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on zero_le_one (hi.const_mul _)
      (((continuous_id.sub continuous_const).pow 2 |>.mul (cbump.pow n)).intervalIntegrable 0 1)
    intro x hx
    have hn := pow_nonneg (bump_nn hx) n
    by_cases hxS : x ∈ S
    · rw [show f x = bump x^n from Set.indicator_of_mem hxS _]
      apply mul_le_mul_of_nonneg_right _ hn
      change r^2 ≤ (x-1/2)^2
      rw [← sq_abs (x-1/2)]
      exact pow_le_pow_left₀ hr.le hxS _
    · rw [show f x = 0 from Set.indicator_of_notMem hxS _,mul_zero]
      exact mul_nonneg (sq_nonneg _) hn
  rw [le_div_iff₀ (by positivity)] at ht
  rw [div_le_div_iff₀ hm (by positivity)]
  linarith

theorem concentration {r : ℝ} (hr : 0 < r) :
    Tendsto (fun m : ℕ => tailMass (2*m) r / mass (2*m)) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds _
    (fun m => (mass_away (2*m) hr).1) (fun m => (mass_away (2*m) hr).2)
  apply tendsto_const_nhds.div_atTop
  have ht : Tendsto (fun m : ℕ => ((2*m:ℕ):ℝ)) atTop atTop := by
    simp only [Nat.cast_mul,Nat.cast_ofNat]
    exact tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
  have hq : Tendsto (fun m : ℕ => 4*(2*((2*m:ℕ):ℝ)+3)) atTop atTop := by
    apply tendsto_atTop_mono _ ht
    intro m
    linarith [(by positivity : 0 ≤ ((2*m:ℕ):ℝ))]
  exact hq.atTop_mul_const (by positivity)
end HilbertEdge
end
