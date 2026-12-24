module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.NumberTheory.OEISA279609.Paper

/-!
An additional audit of the interpretation of A279609.
No external table of integer terms is assumed. Index 0 in this file
is c₁ in the manuscript and the first printed entry of A279609.
The divisor sum and harmonic number are unfolded as finite sums.
-/

@[expose] public section

namespace IndexAudit
open Real A279609Converse
open OMA.S_oeis_a279609

noncomputable section

def S (n : ℕ) : ℕ := ∑ d ∈ n.divisors, d

def H (n : ℕ) : ℝ := ∑ k ∈ Finset.range n, ((k : ℝ) + 1)⁻¹

def C (n : ℕ) : Prop :=
  2 ≤ n ∧ ∃ t : ℝ, t > 0 ∧ ∀ k : ℕ, 2 ≤ k →
    (S k : ℝ) / (k : ℝ) ^ (1+t) ≤ (S n : ℝ) / (n : ℝ) ^ (1+t)

def c (j : ℕ) := Nat.nth C j

def a (j : ℕ) : ℤ := ⌊H (c j) + exp (H (c j)) * log (H (c j))⌋ - (S (c j) : ℤ)

theorem isCA_iff (n : ℕ) : C n ↔ IsCA n := by
  simp only [C, S, IsCA, ArithmeticFunction.sigma_one_apply]
  rfl

theorem H_eq (n : ℕ) : H n = harmonic n := by
  simp [H, harmonic]

theorem a_eq (j : ℕ) : a j = F (c j) := by
  simp only [a, F, H_eq, ArithmeticFunction.sigma_one_apply, S]

theorem inf : (Set.ofPred C).Infinite := by
  intro fin
  obtain ⟨b,hb⟩ := fin.bddAbove
  obtain ⟨n, hn, hc⟩ := ca_large maximizers b
  exact (not_le.mpr hn) (hb (show n ∈ Set.ofPred C from (isCA_iff n).mpr hc))

theorem increasing : StrictMono c := Nat.nth_strictMono inf

theorem onto {n : ℕ} (h : IsCA n) : ∃ j, c j = n := by
  change n ∈ Set.range (Nat.nth C)
  rw [Nat.range_nth_of_infinite inf]
  exact (isCA_iff n).mpr h

theorem member (j : ℕ) : IsCA (c j) := (isCA_iff _).mp (Nat.nth_mem_of_infinite inf j)

theorem start : c 0 = 2 := by
  obtain ⟨j,hj⟩ := onto A279609Finite.initial_pairs.1.1
  have hi := increasing.monotone (Nat.zero_le j)
  have ha : 1 < c 0 := (member 0).1
  omega

/-- Discarding a fixed number of initial CA inputs preserves the RH criterion. -/
theorem shifted (k : ℕ) :
    RiemannHypothesis ↔ Monotone (fun i : ℕ => a (i + k)) := by
  constructor
  · intro rh i j hij
    change a (i+k) ≤ a (j+k)
    rw [a_eq,a_eq]
    rcases hij.eq_or_lt with rfl|h
    · exact le_rfl
    · exact A279609Paper.main.1.mp rh _ _ (member _) (member _)
        (increasing (Nat.add_lt_add_right h k))
  · intro h
    apply A279609Paper.main.2.1.mpr
    refine ⟨c k, ?_⟩
    intro m n hm hcm hcn hmn
    obtain ⟨i,rfl⟩ := onto hcm
    obtain ⟨j,rfl⟩ := onto hcn
    have hi : k ≤ i := increasing.le_iff_le.mp hm
    have hij : i < j := increasing.lt_iff_lt.mp hmn
    have hj := hi.trans hij.le
    have h' : a (i-k+k) ≤ a (j-k+k) := h (Nat.sub_le_sub_right hij.le k)
    rw [Nat.sub_add_cancel hi,Nat.sub_add_cancel hj, a_eq, a_eq] at h'
    exact h'

theorem consecutive :
    RiemannHypothesis ↔ ∀ j, a j ≤ a (j+1) := by
  have h : RiemannHypothesis ↔ Monotone a := by simpa using shifted 0
  exact h.trans ⟨fun m j => m (Nat.le_succ j), monotone_nat_of_le_succ⟩

theorem eventual :
    RiemannHypothesis ↔ ∃ k, ∀ j, k ≤ j → a j ≤ a (j+1) := by
  refine ⟨fun rh => ⟨0,fun j _ => consecutive.mp rh j⟩, ?_⟩
  rintro ⟨k,h⟩
  apply (shifted k).mpr
  apply monotone_nat_of_le_succ
  intro i
  rw [Nat.succ_add]
  exact h (i+k) (Nat.le_add_left k i)

end
end IndexAudit

#print axioms IndexAudit.isCA_iff
#print axioms IndexAudit.a_eq
#print axioms IndexAudit.start
#print axioms IndexAudit.shifted
#print axioms IndexAudit.consecutive
#print axioms IndexAudit.eventual
