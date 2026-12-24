module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Analysis.SkewHilbert.Sampling
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # The angular threshold in Remark 3.3, with the explicit constant in Lemma 3.2 -/
@[expose] public section
noncomputable section
namespace HilbertEdge
open Complex Filter intervalIntegral
open scoped Topology Real

theorem angle_possible (a : ℝ) :
    (∃ θ : ℝ, 0 < θ ∧ θ < π ∧ 1 < 2*a*θ) ↔ 1/(2*π) < a := by
  have hp := Real.pi_pos
  rw [div_lt_iff₀ (by positivity)]
  constructor
  · rintro ⟨θ,h1,h2,h3⟩
    have ha : 0 < 2*a := pos_of_mul_pos_left (zero_lt_one.trans h3) h1.le
    nlinarith [mul_lt_mul_of_pos_left h2 ha]
  · intro h
    have ha : 0 < a := pos_of_mul_pos_left (zero_lt_one.trans h) (by positivity)
    have hq : 1/(2*a) < π := by
      rw [div_lt_iff₀ (by positivity)]
      linarith
    obtain ⟨θ,hl,ht⟩ := exists_between hq
    exact ⟨θ,lt_trans (by positivity) hl,ht,by
      linarith [(div_lt_iff₀ (by positivity)).mp hl]⟩

theorem angular_power {a θ R C : ℝ} (hr : 0 < R) :
    R * (C * Real.exp (-(a*Real.log R*θ)))^2 =
      C^2 * R ^ (1-2*a*θ) := by
  rw [Real.rpow_def_of_pos hr]
  conv_lhs => lhs; rw [← Real.exp_log hr]
  rw [show Real.log R * (1-2*a*θ) = Real.log R +
    (-(a*Real.log R*θ) + -(a*Real.log R*θ)) by ring,Real.exp_add,Real.exp_add]
  ring

theorem line_bound (x p : ℝ) : Real.cos (p/2)^2 ≤ ‖lineD x p‖^2 := by
  have hr : (turn p).re = Real.cos p := by
    rw [turn,exp_mul_I,← ofReal_cos,← ofReal_sin,add_re,mul_I_re,ofReal_im,ofReal_re,neg_zero,add_zero]
  have hs : Real.cos p = 2 * Real.cos (p/2)^2 - 1 := by
    simpa only [show 2*(p/2)=p by ring] using Real.cos_two_mul (p/2)
  rw [← normSq_eq_norm_sq,normSq_apply]
  simp only [lineD,add_re,sub_re,one_re,ofReal_re,mul_re,ofReal_im,zero_mul,
    sub_zero,add_im,sub_im,one_im,mul_im,add_zero,zero_add,hr,turn_im]
  have ht := Real.sin_sq_add_cos_sq p
  have hq := mul_nonneg (sq_nonneg (2*x-1)) (sub_nonneg.mpr (Real.cos_le_one p))
  nlinarith [congrArg (fun z : ℝ => x^2*z) ht]

theorem angle_pos (m : ℕ) {p : ℝ} (h0 : 0 < p) (hp : p < π) : 0 < angleConstant m p := by
  have hc : 0 < Real.cos (p/2) := Real.cos_pos_of_mem_Ioo ⟨by linarith,by linarith⟩
  have hs := Real.sin_pos_of_pos_of_lt_pi h0 hp
  unfold angleConstant
  positivity

theorem constant_limit (m : ℕ) :
    Tendsto (angleConstant m) (𝓝[<] π) atTop := by
  have hs : Tendsto Real.sin (𝓝[<] π) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using Real.continuous_sin.continuousWithinAt (s := Set.Iio π) (x := π) |>.tendsto
    · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
        (lt_mem_nhds Real.pi_pos)] with p hp h0
      exact Real.sin_pos_of_pos_of_lt_pi h0 hp
  apply tendsto_atTop_mono' _ _ (tendsto_inv_nhdsGT_zero.comp hs)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (lt_mem_nhds Real.pi_pos)] with p hp h0
  change 0 < p at h0
  change p < π at hp
  have hc : 0 < Real.cos (p/2) := Real.cos_pos_of_mem_Ioo ⟨by linarith,by linarith⟩
  have hk : Real.cos (p/2)^2 ≤ 1 := pow_le_one₀ hc.le (Real.cos_le_one _)
  change (Real.sin p)⁻¹ ≤ _
  rw [← one_div,angleConstant]
  exact div_le_div_of_nonneg_right
    (one_le_pow₀ ((one_le_div (by positivity)).mpr hk))
    (Real.sin_pos_of_pos_of_lt_pi h0 hp).le

theorem jacobian_bound {p : ℝ} (h0 : 0 < p) (hp : p < π) (x : ℝ) :
    ‖jac x p‖ ≤ 1 / Real.cos (p/2)^2 := by
  have hc : 0 < Real.cos (p/2) := Real.cos_pos_of_mem_Ioo ⟨by linarith,by linarith⟩
  rw [jac,norm_div,turn_norm,norm_pow]
  exact one_div_le_one_div_of_le (by positivity) (line_bound x p)

/-- The precise constant chosen in the paper, for wave exponent m+1. -/
theorem contour_constant (m : ℕ) {p : ℝ} (h0 : 0 < p) (hp : p < π)
    (A k : ℝ) (hk : 0 ≤ k) :
    ‖∫ x in (0:ℝ)..1, wave (m+1) A x * exp (I*k*x)‖ ≤
      angleConstant (m+1) p * Real.exp (-(A*p))/(1+k) := by
  rw [← shift_eq _ _ _ h0.le hp]
  have h (x : ℝ) (hx : x ∈ Set.uIoc (0:ℝ) 1) :
      ‖integrand (m+1) A k x p‖ ≤
        angleConstant (m+1) p * Real.exp (-(A*p))/(1+k) := by
    rw [Set.uIoc_of_le zero_le_one] at hx
    have hh := Set.Ioc_subset_Icc_self hx
    have hd : ‖jac x p ^ (m+1+1)‖ ≤ (1 / Real.cos (p/2)^2)^(m+1+1) := by
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (jacobian_bound h0 hp x) _
    unfold integrand
    rw [norm_mul,norm_mul,norm_mul,wave_norm,abs_of_nonneg (bump_nn hh),norm_exp,
      norm_exp,show (-(A:ℂ)*p).re = -(A*p) by simp [mul_re],
      show (I*k*arc x p).re = -(k*(arc x p).im) by simp [mul_re,mul_im]]
    have hs := Real.sin_pos_of_pos_of_lt_pi h0 hp
    calc
      _ = (bump x^(m+1)*Real.exp (-(k*(arc x p).im))) *
          ‖jac x p ^ (m+1+1)‖ * Real.exp (-(A*p)) := by ring
      _ ≤ ((1/Real.sin p)/(1+k))*(1 / Real.cos (p/2)^2)^(m+1+1)*Real.exp (-(A*p)) := by
        gcongr
        exact arc_decay m h0 hp hh hk
      _ = _ := by unfold angleConstant; ring
  simpa using norm_integral_le_of_norm_le_const h

/-- Below and at the threshold no fixed angle gives a decaying bound. -/
theorem fixed_angle_iff {a C : ℝ} (hc : 0 < C) :
    (∃ p : ℝ, 0 < p ∧ p < π ∧
      Tendsto (fun R : ℕ => (R:ℝ) * (C * Real.exp (-(a*Real.log R*p)))^2)
        atTop (𝓝 0)) ↔ 1/(2*π) < a := by
  rw [← angle_possible]
  constructor
  · rintro ⟨p,h0,hp,hlim⟩
    refine ⟨p,h0,hp,?_⟩
    by_contra! hn
    obtain ⟨R,hr,hR⟩ := ((eventually_ge_atTop (1:ℕ)).and
      (hlim.eventually (gt_mem_nhds (by positivity : (0:ℝ) < C^2)))).exists
    change (R:ℝ) * (C * Real.exp (-(a*Real.log R*p)))^2 < C^2 at hR
    have hr1 : (1:ℝ) ≤ R := by exact_mod_cast hr
    rw [angular_power (by linarith : 0 < (R:ℝ))] at hR
    exact (not_le.mpr hR) (le_mul_of_one_le_right (sq_nonneg _)
      (Real.one_le_rpow hr1 (by linarith)))
  · rintro ⟨p,h0,hp,h⟩
    exact ⟨p,h0,hp,vanish h C⟩

end HilbertEdge
end
