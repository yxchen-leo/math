module

public import Mathlib

/-!
# OEIS A279609 on the colossally abundant numbers

The floor of the Lagarias difference is nondecreasing if and only if the
Riemann hypothesis holds. The stronger suggestion in the OEIS comment,
after dividing by powers of two, is false unconditionally. We specify
the position of the first decrease as well as both exact floor values.

The enumeration starts at c 0 = 2. Thus a 23 is the 24th term. The
display in the OEIS b-file starts at label 2. A change of the initial
label in the denominator cannot alter a comparison. We also allow the
initial segment of the numerator to be omitted through position 23.
See Theorem 1.1 and the results in Sections 3, 5 and 7 of the paper.

This file specifies the statements independently of the proof modules.
Only the specification has intentional holes. See Solution.lean.
-/

@[expose] public section

namespace A279609Registry

open ArithmeticFunction (sigma)
open Real

/-- A colossally abundant integer, with a positive real parameter and
comparison against every integer greater than one. -/
def IsCA (n : ℕ) : Prop :=
  1 < n ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ k : ℕ, 1 < k →
    (sigma 1 k : ℝ) / (k : ℝ) ^ (1 + ε) ≤
      (sigma 1 n : ℝ) / (n : ℝ) ^ (1 + ε)

/-- The real-valued difference between the Lagarias expression and the divisor sum. -/
noncomputable def gap (n : ℕ) : ℝ :=
  (harmonic n : ℝ) + exp (harmonic n : ℝ) * log (harmonic n : ℝ) - (sigma 1 n : ℝ)

/-- The integer term of A279609 at a colossally abundant argument. -/
noncomputable def term (n : ℕ) : ℤ := ⌊gap n⌋

/-- The increasing enumeration, with c 0 = 2. All tied maximizers count. -/
noncomputable def c (i : ℕ) : ℕ := Nat.nth IsCA i

/-- The formula at position i+1, as an integer. -/
noncomputable def a (i : ℕ) : ℤ := term (c i)

/-- Shift the initial position by start and label its denominator by offset. -/
noncomputable def scaled (start offset i : ℕ) : ℚ :=
  (a (i + start) : ℚ) / 2 ^ (i + offset)

/-- The three criteria are nondecrease of all terms, eventual nondecrease
of the terms, and a uniform lower bound for the real gaps, respectively. -/
theorem criteria :
    (RiemannHypothesis ↔
      ∀ m n : ℕ, IsCA m → IsCA n → m < n → term m ≤ term n) ∧
    (RiemannHypothesis ↔
      ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → IsCA m → IsCA n → m < n → term m ≤ term n) ∧
    (RiemannHypothesis ↔ ∃ L : ℝ, ∀ n : ℕ, IsCA n → L ≤ gap n) := by
  sorry

/-- The pairwise catalogue statement is exactly the indexed monotonicity assertion. -/
theorem all_pairs :
    (∀ m n : ℕ, IsCA m → IsCA n → m < n → term m ≤ term n) ↔ Monotone a := by
  sorry

/-- Discarding any fixed number of initial terms leaves the criterion unchanged. -/
theorem shifted (k : ℕ) : RiemannHypothesis ↔ Monotone (fun i : ℕ => a (i+k)) := by
  sorry

/-- Nonnegativity on the increasing CA sequence is already equivalent to RH. -/
theorem nonnegative : RiemannHypothesis ↔ ∀ j, 0 ≤ a j := by
  sorry

/-- The remaining, non-strict Robin premise of the Left to Solve reduction. -/
theorem robin_criterion :
    (∀ n : ℕ, 5040 < n →
      (sigma 1 n : ℝ) / n ≤ exp eulerMascheroniConstant * log (log n)) ↔
      RiemannHypothesis := by
  sorry

/-- If RH fails, there are arbitrarily large negative excursions on the CA numbers. -/
theorem excursions (h : ¬ RiemannHypothesis) :
    ∃ b β : ℝ, 0 < b ∧ 0 < β ∧ β < 1/2 ∧
      Set.Infinite {n : ℕ | IsCA n ∧
        gap n < -b * (n : ℝ) * log (log n) / (log n)^β} := by
  sorry

/-- A lower bound for the growth from the two endpoint bounds alone. -/
theorem growth {m n : ℕ} (hm : IsCA m) (hn : IsCA n) (hmn : m < n)
    (hadj : ∀ k : ℕ, m < k → k < n → ¬ IsCA k)
    (hm100 : 100 ≤ log m) (hn65536 : 65536 ≤ log n)
    (hl : (sigma 1 m : ℝ) / m ≤ exp eulerMascheroniConstant * log (log m))
    (hr : (sigma 1 n : ℝ) / n ≤ exp eulerMascheroniConstant * log (log n)) :
    exp eulerMascheroniConstant * ((n : ℝ) - m) / (100 * log n) < gap n - gap m := by
  sorry

/-- Under RH the only adjacent pair where the real gap does not increase is 6,12. -/
theorem exception (rh : RiemannHypothesis) {m n : ℕ} (hm : IsCA m) (hn : IsCA n)
    (hlt : m < n) (hadj : ∀ k : ℕ, m < k → k < n → ¬ IsCA k) :
    gap n ≤ gap m ↔ m = 6 ∧ n = 12 := by
  sorry

/-- Positions 23, 24 and 25 in the increasing enumeration of all maximizers. -/
theorem inputs :
    c 22 = 9200527969062830400 ∧
    c 23 = 395622702669701707200 ∧
    c 24 = 791245405339403414400 := by
  sorry

/-- The three exact floor values beyond the 22-row table. -/
theorem values :
    a 22 = 1712740195139495761 ∧
    a 23 = 70751447496390094448 ∧
    a 24 = 140784258857100994253 := by
  sorry

/-- The unscaled increase at the first scaled decrease and the exact shortfall. -/
theorem deficit : a 23 < a 24 ∧ 2 * a 23 - a 24 = 718636135679194643 := by
  sorry

/-- Every tail starting no later than position 24 first decreases at the
same original pair, irrespective of the starting label in the denominator. -/
theorem first_scaled_drop (start offset : ℕ) (h : start ≤ 23) :
    IsLeast {i : ℕ | scaled start offset (i+1) < scaled start offset i} (23 - start) := by
  sorry

/-- In particular, neither of the two conventional indexings is monotone after scaling. -/
theorem scaled_failure (start offset : ℕ) (h : start ≤ 23) :
    ¬ Monotone (scaled start offset) := by
  sorry

end A279609Registry
