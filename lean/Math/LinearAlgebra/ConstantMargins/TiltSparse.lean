module

public import Math.LinearAlgebra.ConstantMargins.TiltRow
public import Mathlib.Tactic.IntervalCases

/-!
# Rows supported on one or two columns

In a row of support two, the two binomial ratios are reciprocals.
Thus only a row with larger support can change the individual weights.
-/

@[expose] public section
noncomputable section
namespace Margin.Tilt
open Finset Real
set_option autoImplicit false

open Cross
variable {k m n : ℕ} {B : Table k} {A : Box k m}


def active (B : Table k) (i : Fin k) : Finset (Fin k) :=
  univ.filter fun j => 0 < B i j

theorem off_zero {i j : Fin k} (h : j ∉ active B i) : B i j = 0 :=
  Nat.eq_zero_of_not_pos (fun hj => h (mem_filter.mpr ⟨mem_univ _,hj⟩))

theorem active_margin (hb : hasMargins n B) (i : Fin k) :
    ∑ j ∈ active B i, B i j = n :=
  (sum_subset (subset_univ _) (fun _ _ h => off_zero h)).trans (hb.1 i)

theorem active_split (ha : A ∈ lowerMatrices m B) (i : Fin k) :
    ∑ j ∈ active B i, (A i j).val = m := by
  obtain ⟨h,hl⟩ := (legal_iff _).mp ha
  exact (sum_subset (subset_univ _) (fun j _ hj =>
    Nat.eq_zero_of_le_zero ((hl i j).trans_eq (off_zero hj)))).trans (h.1 i)

theorem active_row (hm : m ≤ n) (ha : A ∈ lowerMatrices m B) (i : Fin k) :
    row n B A i = ∏ j ∈ active B i, localMass m n (B i j) (A i j).val := by
  symm
  refine prod_subset (subset_univ _) ?_
  intro j _ hj
  have he := off_zero hj
  have h := Nat.eq_zero_of_le_zero ((((legal_iff _).mp ha).2 i j).trans_eq he)
  rw [h,he,blank hm]

theorem reciprocal {a b c d : ℕ} (h : b+c=n) (g : a+d=m) (ha : a ≤ b) (hd : d ≤ c) :
    localMass m n b a * localMass m n c d = (n.choose m : ℚ)^2 := by
  have h₁ : 0 < (b.choose a : ℚ) := Nat.cast_pos.mpr (Nat.choose_pos ha)
  have h₂ : 0 < (c.choose d : ℚ) := Nat.cast_pos.mpr (Nat.choose_pos hd)
  rw [localMass,localMass,show n-b=c by omega,show m-a=d by omega,
    show n-c=b by omega,show m-d=a by omega]
  field_simp

theorem sparse_row (hm : m ≤ n) (hn : 0 < n) (hb : hasMargins n B)
    (ha : A ∈ lowerMatrices m B) {i : Fin k} (hs : (active B i).card ≤ 2) :
    row n B A i = (n.choose m : ℚ)^2 := by
  have h := active_margin hb i
  have g := active_split ha i
  rw [active_row hm ha]
  interval_cases hc : (active B i).card
  · rw [card_eq_zero.mp hc,sum_empty] at h
    omega
  · obtain ⟨j,hj⟩ := card_eq_one.mp hc
    rw [hj,sum_singleton] at h g
    rw [hj,prod_singleton,localMass,h,g]
    simp [sq]
  · obtain ⟨j,l,hjl,he⟩ := card_eq_two.mp hc
    rw [he,sum_pair hjl] at h g
    rw [he,prod_pair hjl]
    exact reciprocal h g (((legal_iff _).mp ha).2 _ _) (((legal_iff _).mp ha).2 _ _)

end Margin.Tilt
