module

public import Mathlib

/-!
Signed binary expansions including both endpoints.
Extracted from CycleDigits.lean in dyadic-four-cycles. See NOTICE and notices/sources.json.
-/

@[expose] public section

noncomputable section
namespace CycleComparison

/-- A signed expansion uses k+1 digits, including the endpoints ±2^k. -/
lemma exists_digits (k : ℕ) (z : ℤ) (h : |z| ≤ 2^k) :
    ∃ a : Fin (k+1) → SignType, z = ∑ i, 2^i.val * (a i : ℤ) := by
  induction k generalizing z with
  | zero =>
    rw [pow_zero, abs_le] at h
    rcases (show z = -1 ∨ z = 0 ∨ z = 1 by omega) with rfl|rfl|rfl
    · exact ⟨fun _ => -1, by simp⟩
    · exact ⟨fun _ => 0, by simp⟩
    · exact ⟨fun _ => 1, by simp⟩
  | succ k ih =>
    rw [pow_succ, abs_le] at h
    obtain ⟨b,hb⟩ := ih (z/2) (by rw [abs_le]; omega)
    let d : SignType := if z%2=0 then 0 else 1
    have hd : (d:ℤ) = z%2 := by
      unfold d
      split <;> simp <;> omega
    refine ⟨Fin.cons d b, ?_⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ,Fin.val_zero,pow_zero,one_mul,hd,
      Fin.val_succ,pow_succ',mul_assoc,← Finset.mul_sum,← hb]
    omega

def digit (k : ℕ) (z : ℤ) : Fin (k+1) → SignType :=
  if h : |z| ≤ 2^k then (exists_digits k z h).choose else fun _ => 0

lemma digit_eq (k : ℕ) (z : ℤ) (h : |z| ≤ 2^k) :
    z = ∑ i, 2^i.val * (digit k z i : ℤ) := by
  simp only [digit,dite_eq_left h]
  exact (exists_digits k z h).choose_spec

end CycleComparison
end
