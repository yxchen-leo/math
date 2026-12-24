module

public import Math.Analysis.SkewHilbert.SignForm
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Math.Analysis.SkewHilbert.Endpoint

/-! # From signs of the Toeplitz pivots to the Euclidean operator norm -/

@[expose] public section
noncomputable section
namespace HilbertEdge.FiniteSigns
open Matrix Complex
open scoped ComplexConjugate

variable {n D L : ℕ}

open OMA.S_oeis_a076823
open scoped InnerProductSpace Real

theorem at_scale :
    sectionH D L n = (D:ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) -
      (L:ℂ) • (I • T n) := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [sectionH,T]
  · have hj : i.val ≠ j.val := fun he => h (Fin.ext he)
    simp [sectionH,T,h,hj]
    ring

theorem real_form (D L : ℕ) (x : Vec n) :
    (form D L x.ofLp x.ofLp).re = D * ‖x‖^2 - L * gain x := by
  have eq : form D L x.ofLp x.ofLp = D * ⟪x,x⟫_ℂ -
      (L:ℂ) * ⟪x, I • op n x⟫_ℂ := by
    rw [form,at_scale,sub_mulVec,smul_mulVec,smul_mulVec,smul_mulVec,one_mulVec,
      dotProduct_sub,dotProduct_smul,dotProduct_smul,dotProduct_smul,inner_smul_right,
      EuclideanSpace.inner_eq_star_dotProduct,EuclideanSpace.inner_eq_star_dotProduct]
    unfold op
    rw [Matrix.ofLp_toEuclideanCLM,dotProduct_comm (star x.ofLp) x.ofLp,
      dotProduct_comm (star x.ofLp) (T n *ᵥ x.ofLp)]
    rfl
  have hg : (⟪x, I • op n x⟫_ℂ).re = gain x := step2 n x
  rw [eq,inner_self_eq_norm_sq_to_K,← ofReal_natCast,← ofReal_natCast]
  change ((↑(D:ℝ):ℂ) * (↑‖x‖:ℂ)^2 - (↑(L:ℝ):ℂ)*⟪x,I • op n x⟫_ℂ).re = _
  rw [← ofReal_pow,← ofReal_mul,sub_re,ofReal_re,mul_re,ofReal_re,hg,ofReal_im,
    zero_mul,sub_zero]

theorem norm_upper (hl : 0 < L) (h : Signs D L n true) :
    normT (n+1) < (D:ℝ)/L := by
  obtain ⟨x,hx,he⟩ := (moment_min (R:=n+1) (Nat.succ_pos n)).1
  change ‖x‖ = 1 at hx
  change loss x / (2 * π) = π - normT (n+1) at he
  have hh : x.ofLp ≠ 0 := by
    intro h0
    have h1 : x = 0 := by
      ext i
      exact congrFun h0 i
    simp [h1] at hx
  have w := positive_form h x.ofLp hh
  rw [real_form,hx,gain_eq,hx,he,one_pow] at w
  rw [lt_div_iff₀ (by positivity)]
  linarith

theorem norm_lower (hl : 0 < L) (h : Signs D L n false) :
    (D:ℝ)/L < normT (n+1) := by
  obtain ⟨z,hz⟩ := negative_witness h
  let x : Vec (n+1) := WithLp.toLp 2 z
  change (form D L x.ofLp x.ofLp).re < 0 at hz
  rw [real_form] at hz
  have hg := (step1 (n+1) (normT (n+1)) (norm_nonneg _)).mp le_rfl x
  rw [step2] at hg
  have hu := (le_abs_self (gain x)).trans hg
  rw [div_lt_iff₀ (by positivity)]
  by_contra! hn
  have hq := mul_le_mul_of_nonneg_right hn (sq_nonneg ‖x‖)
  linarith [mul_le_mul_of_nonneg_left hu (show (0:ℝ) ≤ L by positivity)]

/-- Both reported columns lie strictly inside their decimal cells. -/
def row (n : ℕ) (t g : ℝ) :=
  t < normT n ∧ normT n < t + 1/10^10 ∧
  g < n * (π - normT n) / Real.log n ∧
  n * (π - normT n) / Real.log n < g + 1/10^6

theorem decimals {t g : ℝ} {k : ℕ}
    (hk : 0 < k) (hn : n = 2^k) (hg : 0 < g)
    (hl : t < normT n) (hu : normT n < t+1/10^10)
    (lb : g * (k * 0.6931471808) < n * (3.14159265358979323846 - (t+1/10^10)))
    (ub : n * (3.14159265358979323847 - t) < (g+1/10^6) * (k * 0.6931471803)) :
    row n t g := by
  have ln : Real.log n = k * Real.log 2 := by
    rw [hn,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
  have hkl : (k:ℝ) * 0.6931471803 < Real.log n := by
    rw [ln]
    exact mul_lt_mul_of_pos_left Real.log_two_gt_d9 (by positivity)
  have hku : Real.log n < (k:ℝ) * 0.6931471808 := by
    rw [ln]
    exact mul_lt_mul_of_pos_left Real.log_two_lt_d9 (by positivity)
  have h0 : 0 < Real.log n := lt_trans (by positivity) hkl
  have hp : 0 < (n:ℝ) := by rw [hn]; positivity
  refine ⟨hl,hu,(lt_div_iff₀ h0).mpr ?_,(div_lt_iff₀ h0).mpr ?_⟩
  · exact (mul_lt_mul_of_pos_left hku hg).trans
      (lb.trans (mul_lt_mul_of_pos_left (sub_lt_sub Real.pi_gt_d20 hu) hp))
  · exact (mul_lt_mul_of_pos_left (sub_lt_sub Real.pi_lt_d20 hl) hp).trans
      (ub.trans (mul_lt_mul_of_pos_left hkl (by positivity)))


end HilbertEdge.FiniteSigns
end
