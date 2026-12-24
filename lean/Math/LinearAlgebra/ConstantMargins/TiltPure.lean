module

public import Math.LinearAlgebra.ConstantMargins.TiltSparse

/-!
# Pure rows and scaled permutations

These statements also cover supports of arbitrary degree. A pure
table of positive margin has a supported perfect matching, and
every matched entry must exhaust its entire row.
-/

@[expose] public section
noncomputable section
namespace Margin.Tilt
open Finset Real
set_option autoImplicit false

open Cross
variable {k m n : ℕ} {B : Table k} {A : Box k m}


theorem pure_unique (hb : hasMargins n B) {i p : Fin k}
    (hp : pureRow n B i) (ht : 0 < B i p) (j : Fin k) (hj : j ≠ p) : B i j = 0 := by
  have h : B i p = n := (hp p).resolve_left ht.ne'
  have he := sum_erase_add univ (B i) (mem_univ p)
  rw [hb.1,h] at he
  have hu : B i j ≤ ∑ t ∈ univ.erase p, B i t :=
    single_le_sum (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨hj,mem_univ _⟩)
  omega

theorem pure_scaled (hn : 0 < n) (hb : hasMargins n B) (h : ∀ i, pureRow n B i) :
    ∃ p, B = scaled p n := by
  obtain ⟨p,hp⟩ := has_match hn hb
  refine ⟨p,?_⟩
  funext i j
  rw [scaled]
  split
  · rename_i e
    rw [e]
    exact (h i (p i)).resolve_left (hp i).ne'
  · exact pure_unique hb (h i) (hp i) _ (by assumption)

theorem pure_support (hn : 0 < n) (hb : hasMargins n B)
    {i : Fin k} (h : pureRow n B i) : (active B i).card ≤ 2 := by
  obtain ⟨p,hp⟩ := has_match hn hb
  have ht : active B i ⊆ {p i} := by
    intro j hj
    rw [mem_singleton]
    by_contra hne
    exact (mem_filter.mp hj).2.ne' (pure_unique hb h (hp i) j hne)
  exact (card_le_card ht).trans (by simp)

/-- Outside the exceptional row, all local row products cancel. -/
theorem mass_one_row (hm : m ≤ n) (hn : 0 < n) (hb : hasMargins n B)
    (ha : A ∈ lowerMatrices m B) (r : Fin k)
    (hs : ∀ i, i ≠ r → (active B i).card ≤ 2) :
    mass n B A = ((n.choose m:ℚ)^2)^(k-1) * row n B A r := by
  change ∏ i, row n B A i = _
  rw [← prod_erase_mul _ (fun i => row n B A i) (mem_univ r)]
  have h : ∏ i ∈ univ.erase r, row n B A i =
      ∏ _i ∈ univ.erase r, (n.choose m:ℚ)^2 :=
    prod_congr rfl fun i hi => sparse_row hm hn hb ha (hs i (mem_erase.mp hi).1)
  rw [h,prod_const,card_erase_of_mem (mem_univ r),card_univ,Fintype.card_fin]

theorem ref_value (hm : m ≤ n) (k : ℕ) :
    reference k m n =
      (n.choose m : ℚ)^(k*k) * (n.choose m : ℚ)^(2*(k:ℤ)-(k:ℤ)^2) := by
  have h : 0 < (n.choose m:ℚ) := Nat.cast_pos.mpr (Nat.choose_pos hm)
  rw [reference,← zpow_natCast,← zpow_natCast _ (k*k),← zpow_add₀ h.ne']
  congr 1
  push_cast
  ring

theorem W_perm (hm : m ≤ n) (p : Equiv.Perm (Fin k)) :
    W m n (scaled p n) = reference k m n := by
  rw [W_eq,perm_equality p hm,ref_value hm]

end Margin.Tilt
