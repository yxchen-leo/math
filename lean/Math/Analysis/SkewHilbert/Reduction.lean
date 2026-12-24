module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Analysis.SkewHilbert.Definitions

-- Adapted and reorganized for Lean 4.35.0. See NOTICE for attribution.

@[expose] public section

-- Problem: OEIS A076823. The skew Hilbert matrix of Preissmann and Montgomery.
-- Credit: @yxchen-leo with Codex (GPT-6)
-- Based on the reduction, Rayleigh principle and Fourier identities of @dzako,
-- upstream PR 275806 at 954eba6b63e20b3f3aa5f74519ea4249cc57ac97 (Apache 2.0).
-- Adapted here to use within one independent proof of the original statement.
-- See also @nixhound, desk note 1216266, for an earlier order bound.

noncomputable section
namespace HilbertEdge
open OMA.S_oeis_a076823 Filter Asymptotics
open scoped InnerProductSpace Topology ComplexConjugate
/-- Rayleigh's principle applied after multiplication by i. -/
def H1 : Prop := ∀ (R : ℕ) (M : ℝ), 0 ≤ M →
    (normT R ≤ M ↔ ∀ x : EuclideanSpace ℂ (Fin R),
      |(⟪x, Complex.I • (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin R) (T R) x)⟫_ℂ).re| ≤ M * ‖x‖^2)

/-- The centered sawtooth quadratic form. -/
def H2 : Prop := ∀ (R : ℕ) (x : EuclideanSpace ℂ (Fin R)),
    (⟪x, Complex.I • (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin R) (T R) x)⟫_ℂ).re =
    ((∫ t : ℝ in 0..2 * Real.pi, (Real.pi - t) *
      ‖∑ j : Fin R, x j * Complex.exp (-(j.val : ℂ) * Complex.I * t)‖^2) / (2 * Real.pi))

/-- Uniform estimate on both edges by reflection. -/
def H3 : Prop := ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℕ in atTop,
    ∀ x : EuclideanSpace ℂ (Fin R),
    |((∫ t : ℝ in 0..2 * Real.pi, (Real.pi - t) *
      ‖∑ j : Fin R, x j * Complex.exp (-(j.val : ℂ) * Complex.I * t)‖^2) / (2 * Real.pi))| ≤
      (Real.pi - (1-ε) * (2 / Real.pi * Real.log (R : ℝ) / R)) * ‖x‖^2

/-- Trial polynomials concentrated at the lower end of the interval. -/
def H4 : Prop := ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℕ in atTop,
    ∃ x : EuclideanSpace ℂ (Fin R), ‖x‖ = 1 ∧
    Real.pi - (1+ε) * (2 / Real.pi * Real.log (R : ℝ) / R) ≤
    ((∫ t : ℝ in 0..2 * Real.pi, (Real.pi - t) *
      ‖∑ j : Fin R, x j * Complex.exp (-(j.val : ℂ) * Complex.I * t)‖^2) / (2 * Real.pi))

theorem finish : H1 → H2 → H3 → H4 → OMA.S_oeis_a076823.Target := by
  intro ray four bound trial
  refine ⟨2 / Real.pi,by positivity,isEquivalent_of_tendsto_one ?_⟩
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hp : 0 < ε/2 := by positivity
  filter_upwards [bound _ hp,trial _ hp,eventually_gt_atTop 1] with R b t hr
  obtain ⟨x,hx,est⟩ := t
  let z := (2 / Real.pi * Real.log (R : ℝ) / R)
  have hz : 0 < z := by
    have := Real.log_pos (show 1 < (R:ℝ) by exact_mod_cast hr)
    unfold z
    positivity
  have nn : 0 ≤ normT R := norm_nonneg _
  have aux := b x
  rw [hx,one_pow,mul_one] at aux
  have high : normT R ≤ Real.pi - (1-ε/2) * z := by
    apply (ray R _ ((abs_nonneg _).trans aux)).mpr
    intro v
    rw [four]
    exact b v
  have low : Real.pi - (1+ε/2) * z ≤ normT R := by
    have le := (ray R _ nn).mp le_rfl x
    rw [hx,one_pow,mul_one,four] at le
    exact est.trans ((le_abs_self _).trans le)
  change dist ((Real.pi - normT R) / z) 1 < ε
  rw [Real.dist_eq,abs_lt]
  constructor
  · rw [lt_sub_iff_add_lt,lt_div_iff₀ hz]
    nlinarith
  · rw [sub_lt_iff_lt_add,div_lt_iff₀ hz]
    nlinarith

section Spectral
open Complex


theorem step1 : H1 := by
  intro R M hM
  let L := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin R) (T R)
  let A := I • L
  have herm : (I • T R).IsHermitian := by
    ext i j
    rw [Matrix.conjTranspose_apply]
    by_cases h : i = j
    · simp [T,h]
    · simp [T,h,Ne.symm h]
      rw [← neg_sub (i.val:ℂ) (j.val:ℂ), inv_neg, mul_neg,neg_neg]
  have adj : IsSelfAdjoint A := by
    have e : Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin R) (I • T R) = A := map_smul _ _ _
    rw [← e]
    exact (Matrix.isHermitian_iff_isSelfAdjoint.mp herm).map _
  have norm : normT R = ‖A‖ := by simp [A,L,normT,norm_smul]
  rw [norm]
  have equal (x : EuclideanSpace ℂ (Fin R)) : A.rayleighQuotient x =
      (⟪x, Complex.I • (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin R) (T R) x)⟫_ℂ).re / ‖x‖^2 := by
    unfold ContinuousLinearMap.rayleighQuotient
    rw [ContinuousLinearMap.reApplyInnerSelf_apply,inner_re_symm]
    rfl
  constructor
  · intro hn x
    by_cases hx : x = 0
    · simp [hx]
    have := (A.rayleighQuotient_le_norm x).trans hn
    rw [equal,abs_div,abs_sq] at this
    exact (div_le_iff₀ (by positivity)).mp this
  · intro h
    rw [A.norm_eq_iSup_rayleighQuotient adj.isSymmetric]
    apply ciSup_le
    intro x
    by_cases hx : x = 0
    · simpa [hx] using hM
    rw [equal,abs_div,abs_sq]
    exact (div_le_iff₀ (by positivity)).mpr (h x)


theorem matrix_entry (R : ℕ) (j k : Fin R) :
    (∫ t : ℝ in 0..2 * Real.pi, ((Real.pi:ℂ) - t) *
      exp (((j.val:ℂ) - k.val) * I * t)) = (2 * Real.pi:ℂ) * (I * T R j k) := by
  by_cases e : j = k
  · subst k
    simp only [sub_self,zero_mul,exp_zero,mul_one,T,ite_true,mul_zero]
    rw [intervalIntegral.integral_sub
      (by exact continuous_const.intervalIntegrable _ _)
      (by exact continuous_ofReal.intervalIntegrable _ _),intervalIntegral.integral_const,
      intervalIntegral.integral_ofReal,integral_id]
    simp [real_smul]
    ring
  let c : ℂ := ((j.val:ℂ) - k.val) * I
  have ne : (j.val:ℂ) - k.val ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast Fin.val_ne_of_ne e)
  have hc : c ≠ 0 := mul_ne_zero ne I_ne_zero
  have period : exp (c * ↑(2*Real.pi:ℝ)) = 1 := by
    push_cast
    rw [show c * (2 * (Real.pi:ℂ)) =
        j.val * (2 * Real.pi * I) - k.val * (2 * Real.pi * I) by unfold c; ring,
      exp_sub, exp_nat_mul,exp_nat_mul,exp_two_pi_mul_I]
    simp
  let F (t : ℝ) := (((Real.pi:ℂ) - t) / c + (c^2)⁻¹) * exp (c*t)
  have deriv (t : ℝ) : HasDerivAt F (((Real.pi:ℂ) - t) * exp (c*t)) t := by
    have d := ((((hasDerivAt_const t (Real.pi:ℂ)).sub
      (ofRealCLM.hasDerivAt)).div_const c).add_const ((c^2)⁻¹)).mul
      ((ofRealCLM.hasDerivAt.const_mul c).cexp)
    convert d using 1 <;> try rfl
    simp
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => deriv t)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  unfold F
  rw [period,T,ite_eq_right e]
  simp
  unfold c
  field_simp
  ring_nf
  simp [I_sq]

theorem quadratic_integral (R : ℕ) (x : EuclideanSpace ℂ (Fin R)) :
    (↑(∫ t : ℝ in 0..2 * Real.pi, (Real.pi - t) *
      ‖∑ j : Fin R, x j * exp (-(j.val : ℂ) * I * t)‖^2) : ℂ) =
    (2 * Real.pi:ℂ) * ⟪x, I • (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin R) (T R) x)⟫_ℂ := by
  let f (j k : Fin R) (t : ℝ) :=
    (conj (x j) * x k) * (((Real.pi:ℂ) - t) *
      exp (((j.val:ℂ) - k.val) * I * t))
  have eq (t : ℝ) :
      (((Real.pi - t) * ‖∑ j : Fin R, x j * exp (-(j.val : ℂ) * I * t)‖^2 : ℝ) : ℂ) =
        ∑ j, ∑ k, f j k t := by
    rw [ofReal_mul,ofReal_pow,← conj_mul',map_sum,Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    unfold f
    rw [map_mul,← exp_conj]
    simp only [map_mul,map_neg,conj_I,conj_ofReal,conj_natCast,ofReal_sub]
    rw [show ((j.val:ℂ) - k.val) * I * t = (-j.val:ℂ) * -I * t + (-k.val:ℂ) * I * t by ring,
      exp_add]
    ring
  rw [← intervalIntegral.integral_ofReal]
  simp_rw [eq]
  rw [intervalIntegral.integral_finsetSum (by
    intro j _; exact Continuous.intervalIntegrable (by unfold f; fun_prop) _ _)]
  rw [inner_smul_right,EuclideanSpace.inner_eq_star_dotProduct,Matrix.ofLp_toEuclideanCLM]
  simp only [dotProduct,Matrix.mulVec,Pi.star_apply,star_def,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [intervalIntegral.integral_finsetSum (by
    intro k _; exact Continuous.intervalIntegrable (by unfold f; fun_prop) _ _)]
  simp only [Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  unfold f
  rw [intervalIntegral.integral_const_mul,matrix_entry]
  ring

theorem step2 : H2 := by
  intro R x
  have eq := congrArg Complex.re (quadratic_integral R x)
  apply (eq_div_iff (by positivity : 2 * Real.pi ≠ 0)).mpr
  rw [mul_comm]
  symm
  norm_num [mul_re,mul_im] at eq ⊢
  exact eq
end Spectral

end HilbertEdge
end
