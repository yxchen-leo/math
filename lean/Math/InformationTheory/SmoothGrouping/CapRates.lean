module

public import Math.InformationTheory.SmoothGrouping.CapLaw
public import Math.InformationTheory.SmoothGrouping.Illustration

/-!
# Leading terms at zero and positive error

The normalized expression uses p = min(1,d-1). The convention 0^0 = 1
keeps both terms when the two exponents agree.
-/

@[expose] public section
noncomputable section
open Finset Filter Topology
namespace EntropyGrouping.FiniteCap

variable {B n N : ℕ} {s d a x y : ℝ}


def exponent (d : ℝ) := min 1 (d-1)
def order (d s : ℝ) := if s = 1 then (1:ℝ) else 1/d
def scaleConstant (B : ℕ) (d s : ℝ) :=
  if s = 1 then 1-peak B d else peak B d * ((1-s)/s)^(1/d)
def leading (B : ℕ) (d : ℝ) :=
  slope B d * (0:ℝ)^(1-exponent d) + (1-peak B d)* (0:ℝ)^(d-1-exponent d)

theorem leading_cases (B : ℕ) (d : ℝ) :
    leading B d =
      if d < 2 then 1-peak B d else if d = 2 then slope B d + (1-peak B d) else slope B d := by
  unfold leading exponent
  rcases lt_trichotomy d 2 with h|h|h
  · rw [ite_eq_left h, min_eq_right (by linarith : d-1 ≤ 1),
      Real.zero_rpow (by linarith : 1-(d-1) ≠ 0), sub_self,Real.rpow_zero]
    ring
  · subst d
    norm_num
  · rw [ite_eq_right h.not_gt,ite_eq_right h.ne', min_eq_left (by linarith : 1 ≤ d-1),
      sub_self,Real.rpow_zero,Real.zero_rpow (by linarith : d-1-1 ≠ 0)]
    ring

theorem leading_pos (hB : 1 < B) (hd : 1 < d) : 0 < leading B d := by
  have h1 := slope_pos hB hd
  have h2 := sub_pos.mpr (peak_range hB hd).2
  rw [leading_cases]
  split_ifs <;> first | exact h1 | exact h2 | exact add_pos h1 h2

theorem leading_limit (hB : 1 < B) (hd : 1 < d) (hs : 0 < s) (hs1 : s ≤ 1) :
    Tendsto (fun i : ℕ => (limitValue B d - optimum B d s i) /
      scale B d s i ^ exponent d) atTop (𝓝 (leading B d)) := by
  let v := scale B d s
  let p := exponent d
  let r := d-1
  let L := slope B d
  let T := 1-peak B d
  have hv := scale_limit B hd s
  have h₁ := hv.rpow_const (Or.inr (sub_nonneg.mpr (show p ≤ 1 from min_le_left _ _)))
  have h₂ := hv.rpow_const (Or.inr (sub_nonneg.mpr (show p ≤ r from min_le_right _ _)))
  have e := ((loss_asymptotic hB hd hs hs1).mul (h₁.add h₂)).add
    ((h₁.const_mul L).add (h₂.const_mul T))
  rw [zero_mul,zero_add] at e
  refine e.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with i hi
  have hv' := scale_pos hB hd hs hs1 hi
  have hv0 : 0 < v i := hv'
  have hz := add_pos hv0 (Real.rpow_pos_of_pos hv0 r)
  change ((limitValue B d - optimum B d s i - (L*v i + T*v i^r))/(v i+v i^r)) *
    (v i^(1-p)+v i^(r-p)) + (L*v i^(1-p)+T*v i^(r-p)) =
    (limitValue B d - optimum B d s i)/v i ^ p
  rw [show v i^(1-p) = v i/v i^p by rw [Real.rpow_sub hv0,Real.rpow_one],
    show v i^(r-p) = v i^r/v i^p from Real.rpow_sub hv0 r p]
  rw [← add_div, ← mul_div_assoc, div_mul_cancel₀ _ hz.ne']
  ring

theorem scale_exact (hN : 0 < N) (hs : 0 < s) (hs1 : s ≤ 1) (B : ℕ) (d : ℝ) :
    scale B d s N * (N:ℝ)^order d s = scaleConstant B d s := by
  unfold scale order scaleConstant
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  split
  · rw [Real.rpow_one,div_mul_cancel₀ _ hn.ne']
  · rw [mul_assoc,← Real.mul_rpow (div_nonneg (sub_nonneg.mpr hs1)
      (mul_pos hs hn).le) hn.le,← div_div,div_mul_cancel₀ _ hn.ne']

theorem scaleConstant_pos (hB : 1 < B) (hd : 1 < d) (hs : 0 < s) (hs1 : s ≤ 1) :
    0 < scaleConstant B d s := by
  rw [← scale_exact (N := 1) (by decide) hs hs1 B d]
  exact mul_pos (scale_pos hB hd hs hs1 (by decide)) (Real.rpow_pos_of_pos (by norm_num) _)

/-- The order is N^(-p) when the error vanishes, N^(-p/d) otherwise.
The limit constant is strictly positive and equals the sum of both
contributions at d = 2. -/
theorem power_law (hB : 1 < B) (hd : 1 < d) (hs : 0 < s) (hs1 : s ≤ 1) :
    let p := min 1 (d-1)
    let z := if s = 1 then p else p/d
    let K := leading B d * scaleConstant B d s ^ p
    0 < K ∧ Tendsto (fun N : ℕ =>
      (limitValue B d - optimum B d s N) * (N:ℝ)^z) atTop (𝓝 K) := by
  intro p z K
  refine ⟨mul_pos (leading_pos hB hd)
    (Real.rpow_pos_of_pos (scaleConstant_pos hB hd hs hs1) _),?_⟩
  refine ((leading_limit hB hd hs hs1).mul_const (scaleConstant B d s ^ p)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with i hi
  have he : z = order d s*p := by
    unfold z order
    split <;> ring
  have hv := scale_pos hB hd hs hs1 hi
  rw [show exponent d = p from rfl, he,Real.rpow_mul (Nat.cast_nonneg i),← scale_exact hi hs hs1 B d,
    Real.mul_rpow hv.le (Real.rpow_nonneg (Nat.cast_nonneg i) _),
    ← mul_assoc, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hv _).ne']

theorem four_letter_limit (hs : 0 < s) (hs1 : s ≤ 1) :
    Tendsto (fun N : ℕ => (1/3 - optimum 4 2 s N) / scale 4 2 s N) atTop (𝓝 2) := by
  obtain ⟨_,ha,ht,_,hc,hc'⟩ := FourLetterTable.example_constants
  have e := leading_limit (B := 4) (d := 2) (by decide) (by norm_num) hs hs1
  have h : leading 4 2 = 2 := by
    rw [leading_cases,ite_eq_right (by norm_num : ¬(2:ℝ)<2),ite_eq_left rfl]
    change 2*top 4 2^((2:ℝ)-1)*cost 4 2+(1-peak 4 2) = 2
    rw [show top 4 2 = 2/3 from ht,show cost 4 2 = 1 from hc,show peak 4 2=1/3 from ha]
    norm_num
  rw [h,show exponent 2 = 1 by norm_num [exponent], show limitValue 4 2 = 1/3 from hc'] at e
  simpa only [Real.rpow_one] using e

end EntropyGrouping.FiniteCap
