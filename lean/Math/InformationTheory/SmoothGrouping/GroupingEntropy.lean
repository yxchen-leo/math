module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.InformationTheory.SmoothGrouping.GroupingFixed
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section
/-!
The logarithmic definition (19) and the comparison (86) in
Saito and Joudeh, arXiv:2510.09015v1, for a fixed error rate.
Letters are arranged by decreasing probability, with trailing zeroes if needed.
-/
open Finset
noncomputable section
namespace EntropyGrouping
variable {ι : Type*} [Fintype ι] {ρ ε : ℝ} {B n : ℕ}

private lemma power_sum [LinearOrder ι] {α : ℝ} (hα : 0 < α) (hα' : α ≤ 1)
    {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (ho : Antitone p)
    (hm : ∑ i, p i = 1) (he : 0 ≤ ε) :
    IsLeast (sumsAt α ε p) (∑ i, (retain univ p (1-ε) i)^α) := by
  constructor
  · refine ⟨retain univ p (1-ε), retain_bounds univ hp (1-ε), ?_,rfl⟩
    rw [sum_retain univ hp ho,hm]
    exact le_min (sub_le_self _ he) (le_max_right _ _)
  rintro v ⟨q,hq,hs,rfl⟩
  exact (retain_minimizes hα hα' univ hp ho _ q (fun i _ => hq i) hs).2

/-- Equality with the minimum of the power objective, at positive retained mass. -/
theorem exponentiate_entropy [LinearOrder ι] (hr : 0 < ρ)
    {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (ho : Antitone p) (hm : ∑ i, p i = 1)
    (he : 0 ≤ ε) (he' : ε < 1) :
    (2:ℝ)^(ρ * smoothedEntropy (1/(1+ρ)) ε p) = smooth (1+ρ) (1-ε) p := by
  have hd : 1 < 1+ρ := by linarith
  have hd' : 0 < 1+ρ := by linarith
  have ha : 0 < 1/(1+ρ) := by positivity
  have ha' : 1/(1+ρ) ≤ 1 := (div_le_one hd').mpr hd.le
  let q := retain univ p (1-ε)
  have hs : 0 < ∑ i, q i := by
    unfold q
    rw [sum_retain univ hp ho,hm, max_eq_right (sub_nonneg.mpr he'.le),
      min_eq_right (sub_le_self _ he)]
    exact sub_pos.mpr he'
  have hn (i) : 0 ≤ q i := (retain_bounds univ hp _ i).1
  have hex : ∃ i, 0 < q i := by
    by_contra! h
    exact hs.not_ge (sum_nonpos (fun i _ => h i))
  obtain ⟨i,hqi⟩ := hex
  have hi := mem_univ i
  have hz : 0 < ∑ i, (q i)^(1/(1+ρ)) :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos hqi _)
      (single_le_sum (f := fun j => (q j)^(1/(1+ρ)))
        (fun j _ => Real.rpow_nonneg (hn j) _) hi)
  have hprod : ρ * (1 - 1/(1+ρ))⁻¹ = 1+ρ := by
    have h : 1 - 1/(1+ρ) = ρ/(1+ρ) := by field_simp; ring
    rw [h,inv_div,mul_div_cancel₀ _ hr.ne']
  unfold smoothedEntropy
  rw [(power_sum ha ha' hp ho hm he).csInf_eq, ← mul_assoc, hprod, mul_comm,
    Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2), Real.rpow_logb (by norm_num) (by norm_num) hz]
  rfl


theorem equation_iff_smooth (hB : 0 < B) (hr : 0 < ρ) (he : 0 ≤ ε) (he' : ε < 1) :
    Equation86 B ρ ε ↔ SmoothWorks B (1+ρ) (1-ε) ((2/(B:ℝ))^ρ) := by
  have hb : 0 < (B:ℝ) := by exact_mod_cast hB
  have hcoef (x : ℝ) : (2:ℝ)^ρ * (2:ℝ)^(x - ρ * Real.logb 2 B) =
      (2/(B:ℝ))^ρ * (2:ℝ)^x := by
    rw [Real.rpow_sub (by norm_num), mul_comm ρ (Real.logb 2 B),
      Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2) (Real.logb 2 B) ρ,
      Real.rpow_logb (by norm_num) (by norm_num) hb,
      Real.div_rpow (by norm_num) hb.le, ← mul_div_assoc, div_mul_eq_mul_div]
  unfold Equation86 SmoothWorks
  refine forall_congr' fun n => forall_congr' fun _ => forall_congr' fun p =>
    forall_congr' fun hp => forall_congr' fun ho => forall_congr' fun hm => ?_
  have hm' : (∑ i, rows p i) = 1 := (sum_cells p).trans hm
  have hp' (i) : 0 ≤ rows p i := sum_nonneg (fun j _ => hp _)
  rw [hcoef,exponentiate_entropy hr hp' (rows_antitone ho) hm' he he',
    exponentiate_entropy hr hp ho hm he he']

/-- Necessary and sufficient condition, with the actual infimum and logs. -/
theorem equation_86_iff (hB : 0 < B) (hr : 0 < ρ) (he : 0 ≤ ε) (he' : ε < 1) :
    Equation86 B ρ ε ↔ 1 ≤ (B:ℝ)^(-(ρ/(1+ρ))) + (2:ℝ)^(-(ρ/(1+ρ))) := by
  rw [equation_iff_smooth hB hr he he']
  simpa only [add_sub_cancel_left] using
    smooth_criterion hB (show 1 < 1+ρ by linarith) he he'

end EntropyGrouping
