module

public import Math.LinearAlgebra.ConstantMargins.CrossRange
public import Math.LinearAlgebra.ConstantMargins.TiltOne

/-!
# Exact switch loss and a quantitative lower bound

The equal-count formula for a one-entry switch appears in mariebks,
Left to Solve MO 198423 notes 2512019 and 2512496. Here we isolate the
discarded summands and bound two of them using the row estimate. This
bound needs no coefficient inequality as an assumption.
-/

@[expose] public section
noncomputable section
namespace Margin.Cross
open Finset
set_option autoImplicit false

open Tilt
variable {k m n : ℕ}
variable {B : Fin k → Fin k → ℕ}


def rejected (m : ℕ) (B : Table k) (e : Cell k) :=
  ((lowerMatrices m B) ×ˢ (lowerMatrices m B)).filter
    (fun p => ¬p.1 e.1 e.2 = p.2 e.1 e.2)

theorem loss_exact (hm : m ≤ n) (B : Table k) (e : Cell k) :
    W m n B ^ 2 = W m n (lift e B) +
      ∑ p ∈ rejected m B e, mass n B p.1 * mass n B p.2 := by
  rw [W_square,crossed_sum hm,pairs,rejected,sum_filter_add_sum_filter_not]

theorem mass_floor (hm : 0 < m) (hn : m < n) (hb : hasMargins n B)
    {A : Box k m} (ha : A ∈ lowerMatrices m B) :
    (n.choose m:ℚ)^k ≤ mass n B A := by
  have h (i : Fin k) : 1 ≤ (choices B A i:ℚ) := by
    have h' : 0 < choices B A i := prod_pos fun j _ =>
      Nat.choose_pos (((legal_iff _).mp ha).2 i j)
    exact_mod_cast (show 1 ≤ choices B A i from h')
  have ht (i : Fin k) : (n.choose m:ℚ) ≤ row n B A i :=
    (le_mul_of_one_le_right (Nat.cast_nonneg _) (h i)).trans (row_comparison hm hn hb ha i).1
  have hu := prod_le_prod₀ (s := univ) (fun _ _ => Nat.cast_nonneg (α := ℚ) (n.choose m))
    (fun i _ => ht i)
  rw [prod_const,card_univ,Fintype.card_fin] at hu
  exact hu

theorem two_terms (hn : m < n) (hb : hasMargins n B) {e : Cell k}
    {A D : Box k m} (ha : A ∈ lowerMatrices m B) (hd : D ∈ lowerMatrices m B)
    (hdiff : A e.1 e.2 ≠ D e.1 e.2) :
    2 * (mass n B A * mass n B D) ≤
      ∑ p ∈ rejected m B e, mass n B p.1 * mass n B p.2 := by
  have h₁ : (A,D) ∈ rejected m B e :=
    mem_filter.mpr ⟨mem_product.mpr ⟨ha,hd⟩,hdiff⟩
  have h₂ : (D,A) ∈ rejected m B e :=
    mem_filter.mpr ⟨mem_product.mpr ⟨hd,ha⟩,Ne.symm hdiff⟩
  have hne : (A,D) ≠ (D,A) :=
    fun h => hdiff (congrArg (fun p => p.1 e.1 e.2) h)
  have hsub : {(A,D),(D,A)} ⊆ rejected m B e :=
    insert_subset h₁ (singleton_subset_iff.mpr h₂)
  have h := sum_le_sum_of_subset_of_nonneg (f := fun p => mass n B p.1 * mass n B p.2)
    hsub (fun p hp _ => by
      obtain ⟨hu,hv⟩ := mem_product.mp (mem_filter.mp hp).1
      exact (mul_pos (mass_pos hn.le hb hu) (mass_pos hn.le hb hv)).le)
  rw [sum_pair hne] at h
  exact le_trans (by dsimp;ring_nf;exact le_rfl) h

/-- A strictly positive loss at any mixed entry, uniform over all other cells. -/
theorem switch_gap (hm : 0 < m) (hn : m < n) (hb : hasMargins n B)
    (e : Cell k) (hp : 0 < B e.1 e.2) (hu : B e.1 e.2 < n) :
    W m n (lift e B) + 2 * reference k m n ≤ W m n B ^ 2 := by
  obtain ⟨A,ha,D,hd,hne⟩ := two_values hm hn hb hp hu (e := e)
  rw [loss_exact hn.le B e]
  apply add_le_add le_rfl
  refine le_trans ?_ (two_terms hn hb ha hd hne (e := e))
  have hv := mul_le_mul (mass_floor hm hn hb ha) (mass_floor hm hn hb hd)
    (by positivity) (mass_pos hn.le hb ha).le
  rw [← pow_add,← two_mul] at hv
  exact mul_le_mul_of_nonneg_left hv (by norm_num)

end Margin.Cross
