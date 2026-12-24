module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Analysis.SkewHilbert.Reduction

-- Adapted and reorganized for Lean 4.35.0. See NOTICE for attribution.

@[expose] public section

noncomputable section
namespace HilbertEdge
open OMA.S_oeis_a076823 Filter Asymptotics
open scoped InnerProductSpace Topology ComplexConjugate
open Complex MeasureTheory intervalIntegral
open scoped Real
abbrev Vec (R : ℕ) := EuclideanSpace ℂ (Fin R)
variable {R : ℕ}

/-- The uncentered trigonometric polynomial. -/
abbrev P (x : Vec R) (t : ℝ) : ℂ :=
  ∑ j : Fin R, x j * exp (-(j.val:ℂ) * I * t)

abbrev density (x : Vec R) (t : ℝ) : ℝ := ‖P x t‖ ^ 2
def loss (x : Vec R) : ℝ := ∫ t in 0..2*π, t * density x t
def gain (x : Vec R) : ℝ := (∫ t in 0..2*π, (π-t) * density x t) / (2*π)

theorem cP (x : Vec R) : Continuous (P x) := by unfold P; fun_prop
theorem cdens (x : Vec R) : Continuous (density x) := by unfold density; fun_prop
theorem dens_nn (x : Vec R) (t : ℝ) : 0 ≤ density x t := sq_nonneg _
theorem dens_int (x : Vec R) (a b : ℝ) : IntervalIntegrable (density x) volume a b :=
  (cdens x).intervalIntegrable _ _
theorem loss_int (x : Vec R) (a b : ℝ) :
    IntervalIntegrable (fun t => t * density x t) volume a b :=
  (continuous_id.mul (cdens x)).intervalIntegrable _ _

private theorem orth (j k : Fin R) :
    (∫ t : ℝ in 0..2*π, exp (((j.val:ℂ) - k.val) * I * t)) =
      if k = j then (2 * π:ℂ) else 0 := by
  by_cases e : k = j
  · subst k
    simp [real_smul]
  rw [ite_eq_right e]
  let c : ℂ := ((j.val:ℂ) - k.val) * I
  have ne : (j.val:ℂ) - k.val ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast Fin.val_ne_of_ne (Ne.symm e))
  have hc : c ≠ 0 := mul_ne_zero ne I_ne_zero
  have period : exp (c * ↑(2*π:ℝ)) = 1 := by
    push_cast
    rw [show c * (2 * (π:ℂ)) =
        j.val * (2 * π * I) - k.val * (2 * π * I) by unfold c; ring,
      exp_sub, exp_nat_mul,exp_nat_mul,exp_two_pi_mul_I]
    simp
  have d (t : ℝ) : HasDerivAt (fun t : ℝ => exp (c*t) / c) (exp (c*t)) t := by
    convert ((ofRealCLM.hasDerivAt.const_mul c).cexp.div_const c) using 1 <;> try rfl
    simp [hc]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => d t)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  rw [period]
  simp

theorem parseval (x : Vec R) : (∫ t in 0..2*π, density x t) = 2*π * ‖x‖^2 := by
  apply ofReal_injective
  let f (j k : Fin R) (t : ℝ) :=
    (conj (x j) * x k) * exp (((j.val:ℂ) - k.val) * I * t)
  have eq (t : ℝ) : (↑(density x t):ℂ) = ∑ j, ∑ k, f j k t := by
    unfold density P
    rw [ofReal_pow,← conj_mul',map_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    unfold f
    rw [map_mul,← exp_conj]
    simp only [map_mul,map_neg,conj_I,conj_ofReal,conj_natCast]
    rw [show ((j.val:ℂ) - k.val) * I * t = (-j.val:ℂ) * -I * t + (-k.val:ℂ) * I * t by ring,
      exp_add]
    ring
  rw [← intervalIntegral.integral_ofReal,EuclideanSpace.norm_sq_eq,ofReal_mul,
    ofReal_sum,Finset.mul_sum]
  simp_rw [eq]
  rw [intervalIntegral.integral_finsetSum (by
    intro j _; exact Continuous.intervalIntegrable (by unfold f; fun_prop) _ _)]
  apply Finset.sum_congr rfl
  intro j _
  rw [intervalIntegral.integral_finsetSum (by
    intro k _; exact Continuous.intervalIntegrable (by unfold f; fun_prop) _ _)]
  simp only [f,intervalIntegral.integral_const_mul,orth,mul_ite,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true,conj_mul',ofReal_pow]
  push_cast
  ring

theorem gain_eq (x : Vec R) : gain x = π * ‖x‖^2 - loss x / (2 * π) := by
  unfold gain loss
  simp_rw [sub_mul]
  rw [intervalIntegral.integral_sub ((dens_int x _ _).const_mul _) (loss_int x _ _),
    intervalIntegral.integral_const_mul,parseval]
  field_simp

theorem periodic (x : Vec R) (t : ℝ) : P x (t+2*π) = P x t := by
  unfold P
  apply Finset.sum_congr rfl
  intro j _
  push_cast
  rw [show -(j.val:ℂ) * I * (t+2*π) =
    -(j.val:ℂ) * I * t - j.val * (2*π*I) by ring,
    exp_sub,exp_nat_mul,exp_two_pi_mul_I]
  simp

theorem dens_shift (x : Vec R) (t : ℝ) : density x (t+2*π) = density x t := by
  simp only [density,periodic]

theorem flipped_integral (x : Vec R) :
    (∫ t in π..2*π, density x t) = (∫ t in 0..π, density x (-t)) := by
  have he (t : ℝ) : density x (-t) = density x (2*π-t) := by
    rw [← dens_shift x (-t), show -t+2*π = 2*π-t by ring]
  simp_rw [he]
  rw [intervalIntegral.integral_comp_sub_left,sub_zero,show 2*π-π = π by ring]

theorem flip_vec (x : Vec R) : ∃ y : Vec R, ‖y‖ = ‖x‖ ∧ gain y = -gain x := by
  let y : Vec R := WithLp.toLp 2 (fun j => conj (x j))
  refine ⟨y,?_,?_⟩
  · simp [y,EuclideanSpace.norm_eq]
  have he (t : ℝ) : P y t = conj (P x (2*π-t)) := by
    rw [show 2*π-t = -t+2*π by ring,periodic]
    unfold P
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_mul,← exp_conj]
    simp [y]
  let f (t : ℝ) := (π-t) * density x t
  have eq (t : ℝ) : (π-t)*density y t = -(f (2*π-t)) := by
    unfold f density
    rw [he,norm_conj]
    ring
  unfold gain
  simp_rw [eq]
  rw [intervalIntegral.integral_neg,intervalIntegral.integral_comp_sub_left,
    sub_zero,sub_self,neg_div]

theorem unit_gain (x : Vec R) (hx : x ≠ 0) :
    ∃ y : Vec R, ‖y‖ = 1 ∧ gain y = gain x / ‖x‖^2 := by
  let c : ℂ := (↑‖x‖)⁻¹
  have eq : ‖c‖ = ‖x‖⁻¹ := by simp [c]
  refine ⟨c • x,?_,?_⟩
  · rw [norm_smul,eq,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  have he (t : ℝ) : (π-t) * density (c • x) t = (‖x‖^2)⁻¹ * ((π-t) * density x t) := by
    have hp : P (c • x) t = c * P x t := by
      simp [P,PiLp.smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum]
    unfold density
    rw [hp,norm_mul,eq,mul_pow,inv_pow]
    ring
  unfold gain
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul]
  ring

theorem gain_bound {A : ℝ} (h : ∀ x : Vec R, ‖x‖ = 1 → A * (2 * π) ≤ loss x)
    (x : Vec R) : |gain x| ≤ (π-A)*‖x‖^2 := by
  have hu (u : Vec R) (hu : ‖u‖ = 1) : gain u ≤ π-A := by
    rw [gain_eq,hu,one_pow,mul_one]
    exact sub_le_sub_left ((le_div_iff₀ (by positivity)).mpr (h u hu)) _
  by_cases hx : x = 0
  · simp [hx,gain,density,P]
  obtain ⟨v,hv,eq⟩ := unit_gain x hx
  obtain ⟨w,hw,ew⟩ := flip_vec v
  have h1 := hu v hv
  have h2 := hu w (hw.trans hv)
  rw [ew] at h2
  have hh := abs_le'.mpr ⟨h1,h2⟩
  rw [eq,abs_div,abs_sq] at hh
  exact (div_le_iff₀ (by have := norm_pos_iff.mpr hx; positivity)).mp hh

theorem cauchyInt {f : ℝ → ℂ} (hf : Continuous f) {a b : ℝ} (hab : a ≤ b) :
    ‖∫ t in a..b, f t‖^2 ≤ (b-a) * ∫ t in a..b, ‖f t‖^2 := by
  rcases hab.eq_or_lt with e|h
  · simp [e]
  let s := (∫ t in a..b, ‖f t‖)/(b-a)
  have he : (∫ t in a..b, ‖f t‖) = s*(b-a) := (div_mul_cancel₀ _ (sub_pos.mpr h).ne').symm
  have aux := intervalIntegral.integral_mono_on (μ:=volume) hab
    (f:=fun t => 2*s*‖f t‖ - s^2) (g:=fun t => ‖f t‖^2)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (fun t _ => by nlinarith [sq_nonneg (‖f t‖-s)])
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (continuous_const.intervalIntegrable _ _),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const,smul_eq_mul,he] at aux
  refine (pow_le_pow_left₀ (norm_nonneg _) (intervalIntegral.norm_integral_le_integral_norm hab) 2).trans ?_
  rw [he]
  linarith only [mul_le_mul_of_nonneg_left aux (sub_nonneg.mpr hab)]

theorem swapBox {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {a b c d : ℝ}
    (ha : a ≤ b) (hc : c ≤ d) (f : ℝ → ℝ → E)
    (hf : ContinuousOn (Function.uncurry f) (Set.Icc a b ×ˢ Set.Icc c d)) :
    (∫ x in a..b, ∫ y in c..d, f x y) = (∫ y in c..d, ∫ x in a..b, f x y) := by
  simp_rw [intervalIntegral.integral_of_le ha,intervalIntegral.integral_of_le hc]
  apply integral_integral_swap
  rw [Measure.prod_restrict]
  exact (hf.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)

end HilbertEdge
end
