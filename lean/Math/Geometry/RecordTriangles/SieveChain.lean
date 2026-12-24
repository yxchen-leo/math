module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Geometry.RecordTriangles.SieveTree

/-!
# Adjacent intervals in the division sieve

Each row gives the right endpoint and a threshold for its open left
endpoint. The latter is the witness for every eligible index in the row.
Checking consecutive endpoints also checks the two ends of the range.
-/

@[expose] public section
namespace LatticeTriangles.Sieve
open OMA.R_oeis_a372916_R1_H2_R1
set_option autoImplicit false

def Earlier (n : ℕ) : Prop :=
  ∃ m : ℕ, 3 ≤ m ∧ m < n ∧ 6 ∣ m ∧ clean (m / D m) ∧
    U n + (n^2).divisors.card + H m < U m + H n

def Covers (lo hi : ℕ) : Prop :=
  ∀ n : ℕ, Eligible n → lo < n → n ≤ hi → Earlier n

variable {lo B hi : ℕ}

theorem Covers.trans (left : Covers lo B) (right : Covers B hi) :
    Covers lo hi := by
  intro n hn hl hu
  rcases le_or_gt n B with hb|hb
  · exact left n hn hl hb
  · exact right n hn hb hu

def chain : ℕ → ℕ → List (ℕ × ℕ) → Bool
  | start, last, [] => decide (start = last)
  | start, last, (bound,L)::xs =>
    decide (start < bound ∧ bound ≤ 5000000) && checkRow start bound L &&
      chain bound last xs

theorem chain_sound (rows : List (ℕ × ℕ)) (h : chain lo hi rows = true) :
    Covers lo hi := by
  induction rows generalizing lo with
  | nil =>
    simp only [chain,decide_eq_true_eq] at h
    intro n _ hl hu
    omega
  | cons z xs ih =>
    obtain ⟨bound,L⟩ := z
    rw [chain,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
    refine Covers.trans ?_ (ih h.2)
    intro n hn hl hu
    obtain ⟨hm,ht⟩ := row_sound h.1.2 h.1.1.2 hn hl hu
    exact ⟨lo,hm,hl,ht⟩

end LatticeTriangles.Sieve
end
