module

public import Math.InformationTheory.SmoothGrouping.CapTail

/-!
# A quantitative lower bound on the deficit

Writing the first-block correction as a multiple of the mass off the
first coordinate avoids assuming the tail letters have the same size.
-/

@[expose] public section
noncomputable section
open Finset Filter Topology
namespace EntropyGrouping.FiniteCap

variable {B n N : ℕ} {s d a x y : ℝ}


variable {u : ℕ → Fin B → ℝ}

def spill (hB : 0 < B) (d : ℝ) (u : ℕ → Fin B → ℝ) : ℝ :=
  second hB u ^ (d-1) / lead hB u ^ (d-1)

def effectiveCost (hB : 0 < B) (d : ℝ) (u : ℕ → Fin B → ℝ) : ℝ :=
  factor B d * (1-spill hB d u) * ((B:ℝ)-1) - endGain B d

def multiplier (hB : 0 < B) (d : ℝ) (n : ℕ) (u : ℕ → Fin B → ℝ) : ℝ :=
  d * grouped d n u ^ (d-1) * effectiveCost hB d u

theorem first_correction (hB : 0 < B) (hd : 1 < d)
    (hu : Ordered (n+2) u) (hx : 0 < lead hB u) :
    blockNorm d (u 0) - lead hB u ≤ spill hB d u * ((∑ j, u 0 j) - lead hB u) := by
  let z : Fin B := ⟨0,hB⟩
  let x := lead hB u
  let y := second hB u
  let a := blockNorm d (u 0)
  have hxa : x ≤ a := entry_le_norm hd (hu.1 0) z
  have ha : 0 ≤ a := norm_nonneg (hu.1 0)
  have hxa' := Real.rpow_le_rpow hx.le hxa (sub_nonneg.mpr hd.le)
  have hmul : x^(d-1) * a ≤ a^d :=
    (mul_le_mul_of_nonneg_right hxa' ha).trans_eq (power_mul hd ha)
  have hl := (order_second hB hu hd).2.2.1
  have he : (∑ j ∈ univ.erase z, u 0 j ^ d) ≤
      ∑ j ∈ univ.erase z, y^(d-1) * u 0 j :=
    sum_le_sum fun j hj => power_upper hd (hu.1 0 j) (hl j (mem_erase.mp hj).1)
  rw [← mul_sum,sum_erase_eq_sub (mem_univ z),sum_erase_eq_sub (mem_univ z),
    ← norm_power hd (hu.1 0)] at he
  change a^d - x^d ≤ y^(d-1) * ((∑ j, u 0 j) - x) at he
  change a - x ≤ y^(d-1) / x^(d-1) * ((∑ j, u 0 j) - x)
  rw [div_mul_eq_mul_div,le_div_iff₀ (Real.rpow_pos_of_pos hx _)]
  linarith only [hmul,he,show x^(d-1)*x=x^d from power_mul hd hx.le]

theorem first_width (hB : 0 < B) (hu : Ordered n u) :
    ((B:ℝ)-1)*last hB u ≤ (∑ j, u 0 j) - lead hB u := by
  let z : Fin B := ⟨0,hB⟩
  have he : (∑ _ ∈ univ.erase z, last hB u) ≤ ∑ j ∈ univ.erase z, u 0 j := by
    refine sum_le_sum fun j _ => hu.2.1 0 (Fin.mk_le_mk.mpr ?_)
    omega
  rw [sum_const,card_erase_of_mem (mem_univ z),card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_sub hB,Nat.cast_one,sum_erase_eq_sub (mem_univ z)] at he
  exact he

theorem cost_bound (hB : 0 < B) (hd : 1 < d)
    (hu : Ordered (n+2) u) (hm : (∑ i ∈ range (n+2), ∑ j, u i j) = 1)
    (hx : 0 < lead hB u) :
    effectiveCost hB d u * last hB u ≤
      line B d (blockNorm d (u 0)) - grouped d (n+2) u := by
  obtain ⟨hy,hyx,_⟩ := order_second hB hu hd
  have hsp : spill hB d u ≤ 1 :=
    (div_le_one (Real.rpow_pos_of_pos hx _)).mpr
      (Real.rpow_le_rpow hy hyx (sub_nonneg.mpr hd.le))
  have he := mul_le_mul_of_nonneg_left (first_width hB hu) (sub_nonneg.mpr hsp)
  have hle : (1-spill hB d u) * (((B:ℝ)-1) * last hB u) ≤
      (∑ j, u 0 j) - blockNorm d (u 0) := by
    linarith only [he,first_correction hB hd hu hx]
  have hb := finite_tail hB hd hu hm (show ∃ j, u 0 j = last hB u from ⟨_,rfl⟩)
  unfold effectiveCost line grouped
  linarith only [hb,mul_le_mul_of_nonneg_left hle (factor_bounds hB hd).1.le]

theorem lower_loss (hB : 0 < B) (hd : 1 < d)
    (hu : Ordered (n+2) u) (hm : (∑ i ∈ range (n+2), ∑ j, u i j) = 1)
    (hx : 0 < lead hB u) :
    multiplier hB d (n+2) u * last hB u + tailEnergy d (n+2) u ≤
      limitValue B d - score d (n+2) u := by
  let A := line B d (blockNorm d (u 0))
  let R := grouped d (n+2) u
  have hr : 0 ≤ R := sum_nonneg fun i _ => norm_nonneg (hu.1 i)
  have ha : 0 ≤ blockNorm d (u 0) := norm_nonneg (hu.1 0)
  obtain ⟨hk,hk1⟩ := factor_bounds hB hd
  have hA : 0 ≤ A := add_nonneg hk.le (mul_nonneg (sub_nonneg.mpr hk1) ha)
  have hh : multiplier hB d (n+2) u * last hB u ≤ A^d-R^d := by
    unfold multiplier
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (cost_bound hB hd hu hm hx)
      (mul_nonneg (zero_lt_one.trans hd).le (Real.rpow_nonneg hr _))).trans (tangent hd hr hA)
  rw [score_split hd hu]
  change multiplier hB d (n+2) u * last hB u + _ ≤
    limitValue B d - (R^d - _ - _)
  have hs : A^d - blockNorm d (u 0)^d ≤ limitValue B d := scalar_peak hB hd ha
  linarith only [hh,hs]

end EntropyGrouping.FiniteCap
