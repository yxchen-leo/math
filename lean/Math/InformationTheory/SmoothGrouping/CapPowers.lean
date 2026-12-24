module

public import Math.InformationTheory.SmoothGrouping.CapProfile

/-!
# Constants and estimates for the finite-alphabet law

The supporting line for the power function will be applied twice. It
controls the change of a block norm and the loss from spreading the tail.
-/

@[expose] public section
noncomputable section
open Finset Filter Topology
namespace EntropyGrouping.FiniteCap

variable {B n N : ℕ} {s d a x y : ℝ}


def peak (B : ℕ) (d : ℝ) := bestFirst d (factor B d)
def line (B : ℕ) (d a : ℝ) := factor B d + (1-factor B d)*a
def top (B : ℕ) (d : ℝ) := line B d (peak B d)
def cost (B : ℕ) (d : ℝ) := factor B d * ((B:ℝ)-1) - endGain B d
def slope (B : ℕ) (d : ℝ) := d * top B d ^ (d-1) * cost B d
def limitValue (B : ℕ) (d : ℝ) := constantOf d (factor B d)

/-- The two cases of v_N use s = 1 - ε. -/
def scale (B : ℕ) (d s : ℝ) (N : ℕ) : ℝ :=
  if s = 1 then (1-peak B d) / N else peak B d * ((1-s)/(s*N))^(1/d)

theorem peak_range (hB : 1 < B) (hd : 1 < d) :
    0 < peak B d ∧ peak B d < 1 := by
  have hB' : 1 < (B:ℝ) := by exact_mod_cast hB
  have hb := zero_lt_one.trans hB'
  have hd' := zero_lt_one.trans hd
  have hk := (factor_bounds (Nat.zero_lt_of_lt hB) hd).1
  have ks : factor B d < 1 := by
    have e := Real.rpow_lt_rpow_of_exponent_lt hB' ((div_lt_one hd').mpr hd)
    exact (div_lt_iff₀ hb).mpr (by simpa using e)
  have he := (Real.HolderConjugate.conjExponent hd).right_pos
  have h₁ := sub_pos.mpr ks
  have h₂ := sub_pos.mpr (Real.rpow_lt_one h₁.le (sub_lt_self _ hk) he)
  refine ⟨?_,(bestFirst_spec hd hk ks.le).2.1⟩
  unfold peak bestFirst
  exact mul_pos (Real.rpow_pos_of_pos h₁ _) (div_pos hk h₂)

theorem top_pos (hB : 1 < B) (hd : 1 < d) : 0 < top B d := by
  obtain ⟨hk,hk1⟩ := factor_bounds (Nat.zero_lt_of_lt hB) hd
  exact add_pos_of_pos_of_nonneg hk
    (mul_nonneg (sub_nonneg.mpr hk1) (peak_range hB hd).1.le)

theorem slope_pos (hB : 1 < B) (hd : 1 < d) : 0 < slope B d :=
  mul_pos (mul_pos (zero_lt_one.trans hd)
    (Real.rpow_pos_of_pos (top_pos hB hd) _)) (endGain_strict hB hd).2

theorem peak_identity (hB : 0 < B) (hd : 1 < d) :
    top B d ^ d - peak B d ^ d = limitValue B d :=
  (bestFirst_spec hd (factor_bounds hB hd).1 (factor_bounds hB hd).2).2.2

/-- The affine expression for A_* agrees with the formula in Theorem 3.1. -/
theorem top_formula (hB : 1 < B) (hd : 1 < d) :
    top B d = factor B d / (1-((1-factor B d)^((d-1)⁻¹))^d) := by
  obtain ⟨hk,hk1⟩ := factor_bounds (Nat.zero_lt_of_lt hB) hd
  let k := factor B d
  let t := (1-k)^((d-1)⁻¹)
  have ha : 0 ≤ 1-k := sub_nonneg.mpr hk1
  have ht : 0 ≤ t := Real.rpow_nonneg ha _
  have hp : t^d = (1-k)^Real.conjExponent d := by
    unfold t Real.conjExponent
    rw [← Real.rpow_mul ha, inv_mul_eq_div]
  have hm : (1-k)*t = t^d := by
    have hr : t^(d-1) = 1-k := Real.rpow_inv_rpow ha (by linarith)
    rw [← hr, ← Real.rpow_add_one' ht (by linarith : d-1+1 ≠ 0),sub_add_cancel]
  have he := (Real.HolderConjugate.conjExponent hd).right_pos
  have hw : 0 < 1-t^d := by
    rw [hp]
    exact sub_pos.mpr (Real.rpow_lt_one ha (sub_lt_self _ hk) he)
  change k + (1-k)*(t*(k/(1-(1-k)^Real.conjExponent d))) = k/(1-t^d)
  rw [← hp, ← mul_assoc, hm]
  field_simp
  ring

theorem power_mul (hd : 1 < d) (hx : 0 ≤ x) : x^(d-1)*x = x^d := by
  rw [← Real.rpow_add_one' hx (by linarith : d-1+1 ≠ 0),sub_add_cancel]

theorem tangent (hd : 1 < d) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    d * x^(d-1) * (y-x) ≤ y^d - x^d := by
  have hp := zero_lt_one.trans hd
  have hh := sub_pos.mpr hd
  have hv := Real.young_inequality_of_nonneg hy (Real.rpow_nonneg hx (d-1))
    (Real.HolderConjugate.conjExponent hd)
  have he : (d-1)*Real.conjExponent d = d := by
    unfold Real.conjExponent
    field_simp
  rw [← Real.rpow_mul hx, he] at hv
  unfold Real.conjExponent at hv
  field_simp at hv
  have hr := congrArg (d * ·) (power_mul hd hx)
  linarith only [hv,hr]

theorem scalar_peak (hB : 0 < B) (hd : 1 < d) (ha : 0 ≤ a) :
    line B d a ^ d - a^d ≤ limitValue B d := by
  obtain ⟨hk,hk1⟩ := factor_bounds hB hd
  have hs := scalar_bound hd hk hk1 (show 0 ≤ (1:ℝ) from zero_le_one) ha
  rw [Real.one_rpow,mul_one,mul_one] at hs
  exact sub_le_iff_le_add'.mpr hs

theorem optimum_upper (hB : 0 < B) (hd : 1 < d) (hs : 0 < s)
    (hs1 : s ≤ 1) (hN : 0 < N) : optimum B d s N ≤ limitValue B d := by
  obtain ⟨p,hp,e⟩ := (optimum_attained hB hd hs hs1 hN).1
  rw [← e,ratio]
  refine (div_le_iff₀ (smooth_pos hp.1.1 hp.2.1 hp.2.2.1 hs hs1 d)).mpr ?_
  exact sub_le_iff_le_add'.mpr (grouped_smooth hB hd (Nat.succ_pos _) hp.1.1 hp.2.1
    hs.le (hs1.trans_eq hp.2.2.1.symm))

end EntropyGrouping.FiniteCap
