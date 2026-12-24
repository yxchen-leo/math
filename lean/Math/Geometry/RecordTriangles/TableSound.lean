module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Geometry.RecordTriangles.DirectionTable
public import Math.Geometry.RecordTriangles.PolygonContents

/-!
# Soundness of the small-radius checks
-/

@[expose] public section
namespace LatticeTriangles.Sieve
open Finset OMA.R_oeis_a372916_R1_H2_R1
set_option autoImplicit false
variable {p n t k i : ℕ}

theorem group_eq (t n k i : ℕ) (hi : 0 < i) (hk : n+1 ≤ i+k) :
    grouped t n k i = ∑ a ∈ Ico i (n+1), slot t (n/a) := by
  induction k generalizing i with
  | zero => rw [grouped,Ico_eq_empty_of_le (by omega),sum_empty]
  | succ k ih =>
    rw [grouped]
    by_cases h : i ≤ n
    · let q := n/i
      let j := n/q
      have hq : 0 < q := Nat.div_pos h hi
      have hj : i ≤ j := (Nat.le_div_iff_mul_le hq).mpr
        (by rw [mul_comm];exact Nat.div_mul_le_self n i)
      have h₁ : j ≤ n := Nat.div_le_self _ _
      have he (a : ℕ) (ha : a ∈ Ico i (j+1)) : slot t (n/a) = slot t q := by
        obtain ⟨hl,hu⟩ := mem_Ico.mp ha
        have h₂ : q ≤ n/a := (Nat.le_div_iff_mul_le (by omega)).mpr
          ((Nat.mul_le_mul_left q (show a ≤ j by omega)).trans (Nat.mul_div_le n q))
        rw [le_antisymm (Nat.div_le_div_left hl hi) h₂]
      rw [ite_eq_left h]
      change (j+1-i)*slot t q + grouped t n k (j+1) = _
      rw [ih _ (by omega) (by omega),← sum_Ico_consecutive _ (by omega : i ≤ j+1)
        (by omega : j+1 ≤ n+1),sum_congr rfl he,sum_const,Nat.card_Ico,smul_eq_mul]
    · rw [ite_eq_right h,Ico_eq_empty_of_le (by omega),sum_empty]

theorem scan_true {f : ℕ → Bool} (h : scan f k i = true) (hn : i ≤ n) (hu : n < i+k) :
    f n = true := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    rw [scan,Bool.and_eq_true] at h
    rcases eq_or_lt_of_le hn with he|he
    · exact he ▸ h.1
    · exact ih h.2 he (by omega)

theorem checked (h : tableCheck p t = true) (hn : n ≤ 1024) :
    exactTotal p n = slot t n + grouped t n n 2 ∧
      (p = 1 → 1000*slot t n ≤ 630*n*n+1500*n) := by
  have he : checkSlot p t n = true := by
    rw [tableCheck,Bool.and_eq_true] at h
    rcases eq_or_lt_of_le hn with rfl|hn
    · exact h.2
    · have hh := scan_true h.1 (Nat.zero_le (n/32)) (by omega)
      exact scan_true hh (by omega) (by omega)
  exact of_decide_eq_true he

theorem slot_correct (hp : Supported p) (hc : tableCheck p t = true) (hn : n ≤ 1024) :
    slot t n = J p n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have h := (checked hc hn).1
    rw [exact_value hp,total_sum,group_eq t n n 2 (by decide) (by omega)] at h
    by_cases h0 : n = 0
    · subst n
      simp [J] at h ⊢
      exact h.symm
    have he (a : ℕ) (ha : a ∈ Ico 2 (n+1)) : slot t (n/a) = J p (n/a) := by
      have he := Nat.div_lt_self (Nat.pos_of_ne_zero h0) (mem_Ico.mp ha).1
      exact ih _ he (by omega)
    rw [sum_congr rfl he,← Ico_add_one_right_eq_Icc,sum_eq_sum_Ico_succ_bot
      (by omega : 1 < n+1),Nat.div_one] at h
    exact (Nat.add_right_cancel h).symm

end LatticeTriangles.Sieve
end
