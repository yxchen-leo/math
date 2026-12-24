module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.NumberTheory.OEISA279609.Scaled
public import Math.NumberTheory.OEISA279609.FigureSupport
public import Math.NumberTheory.OEISA279609.HistoricalRows
public import Math.NumberTheory.OEISA279609.QueueCorrect

/-!
# OEIS A279609, Robin’s inequality and the first decrease after scaling

The declarations below use the independent mathematical formulation in
Challenge.lean. The floor identity converts the integer terms to the OEIS
convention used in the proof of the manuscript.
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

private theorem index_c : c = IndexAudit.c := by
  unfold c IndexAudit.c
  rw [show IsCA = IndexAudit.C from funext fun n => propext (IndexAudit.isCA_iff n).symm]

private theorem index_a : a = IndexAudit.a := by
  funext i
  simp only [a, index_c, IndexAudit.a_eq, term, gap, Int.floor_sub_natCast, OMA.S_oeis_a279609.F]

private theorem rises (start offset i : ℕ) :
    scaled start offset i ≤ scaled start offset (i+1) ↔
      2 * IndexAudit.a (i+start) ≤ IndexAudit.a (i+start+1) := by
  unfold scaled
  rw [index_a, Nat.succ_add i start, div_le_div_iff₀ (by positivity) (by positivity), Nat.succ_add, pow_succ]
  rw [mul_comm ((2:ℚ)^(i+offset)) 2, ← mul_assoc, mul_le_mul_iff_left₀ (by positivity), mul_comm _ (2:ℚ)]
  exact_mod_cast Iff.rfl

/-- The three criteria are nondecrease of all terms, eventual nondecrease
of the terms, and a uniform lower bound for the real gaps, respectively. -/
theorem criteria :
    (RiemannHypothesis ↔
      ∀ m n : ℕ, IsCA m → IsCA n → m < n → term m ≤ term n) ∧
    (RiemannHypothesis ↔
      ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → IsCA m → IsCA n → m < n → term m ≤ term n) ∧
    (RiemannHypothesis ↔ ∃ L : ℝ, ∀ n : ℕ, IsCA n → L ≤ gap n) := by
  simp only [term, gap, Int.floor_sub_natCast]
  exact A279609Paper.main

/-- The pairwise catalogue statement is exactly the indexed monotonicity assertion. -/
theorem all_pairs :
    (∀ m n : ℕ, IsCA m → IsCA n → m < n → term m ≤ term n) ↔ Monotone a := by
  rw [index_a]
  simp only [term, gap, Int.floor_sub_natCast]
  exact IndexAudit.all_pairs

/-- Discarding any fixed number of initial terms leaves the criterion unchanged. -/
theorem shifted (k : ℕ) : RiemannHypothesis ↔ Monotone (fun i : ℕ => a (i+k)) := by
  simpa only [index_a] using IndexAudit.shifted k

/-- Nonnegativity on the increasing CA sequence is already equivalent to RH. -/
theorem nonnegative : RiemannHypothesis ↔ ∀ j, 0 ≤ a j := by
  simpa only [index_a] using IndexAudit.nonnegative

/-- The remaining, non-strict Robin premise of the Left to Solve reduction. -/
theorem robin_criterion :
    (∀ n : ℕ, 5040 < n →
      (sigma 1 n : ℝ) / n ≤ exp eulerMascheroniConstant * log (log n)) ↔
      RiemannHypothesis := by
  exact IndexAudit.robin_h3

/-- If RH fails, there are arbitrarily large negative excursions on the CA numbers. -/
theorem excursions (h : ¬ RiemannHypothesis) :
    ∃ b β : ℝ, 0 < b ∧ 0 < β ∧ β < 1/2 ∧
      Set.Infinite {n : ℕ | IsCA n ∧
        gap n < -b * (n : ℝ) * log (log n) / (log n)^β} := by
  exact A279609Converse.proposition5 h

/-- A lower bound for the growth from the two endpoint bounds alone. -/
theorem growth {m n : ℕ} (hm : IsCA m) (hn : IsCA n) (hmn : m < n)
    (hadj : ∀ k : ℕ, m < k → k < n → ¬ IsCA k)
    (hm100 : 100 ≤ log m) (hn65536 : 65536 ≤ log n)
    (hl : (sigma 1 m : ℝ) / m ≤ exp eulerMascheroniConstant * log (log m))
    (hr : (sigma 1 n : ℝ) / n ≤ exp eulerMascheroniConstant * log (log n)) :
    exp eulerMascheroniConstant * ((n : ℝ) - m) / (100 * log n) < gap n - gap m := by
  exact A279609Growth.growth_of_endpoints hm hn hmn hadj hm100 hn65536 hl hr

/-- Under RH the only adjacent pair where the real gap does not increase is 6,12. -/
theorem exception (rh : RiemannHypothesis) {m n : ℕ} (hm : IsCA m) (hn : IsCA n)
    (hlt : m < n) (hadj : ∀ k : ℕ, m < k → k < n → ¬ IsCA k) :
    gap n ≤ gap m ↔ m = 6 ∧ n = 12 := by
  obtain ⟨v,hv,hvlog,_,_,_,_,hinc,_,_,hd,_,_⟩ := A279609Finite.lemma10
  refine ⟨?_,fun ⟨hm',hn'⟩ => ?_⟩
  intro h
  by_contra he
  apply not_lt_of_ge h
  rcases le_or_gt n v with hnv | hnv
  · exact hinc m n ⟨hm,hn,hlt,hadj⟩ hnv (by tauto)
  have hvm : v ≤ m := le_of_not_gt (fun hmv => hadj v hmv hnv hv)
  have hlo := hvlog.trans_le (log_le_log (Nat.cast_pos.mpr (Nat.zero_lt_of_lt hv.1)) (Nat.cast_le.mpr hvm))
  have hhi := hvlog.trans_le (log_le_log (Nat.cast_pos.mpr (Nat.zero_lt_of_lt hv.1)) (Nat.cast_le.mpr hnv.le))
  have hg := A279609Growth.equation12 (A279609Robin.equation4 rh)
    hm hn hlt hadj (by linarith) (by linarith)
  have h₁ : (0:ℝ) < n - (m:ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hlt)
  have h₂ : 0 < log n := by linarith
  exact sub_pos.mp (lt_trans (by positivity) hg)
  rw [hm',hn']
  exact hd.le

/-- Positions 23, 24 and 25 in the increasing enumeration of all maximizers. -/
theorem inputs :
    c 22 = 9200527969062830400 ∧
    c 23 = 395622702669701707200 ∧
    c 24 = 791245405339403414400 := by
  simpa only [index_c] using IndexAudit.nextThree

/-- The three exact floor values beyond the 22-row table. -/
theorem values :
    a 22 = 1712740195139495761 ∧
    a 23 = 70751447496390094448 ∧
    a 24 = 140784258857100994253 := by
  simpa only [index_a] using IndexAudit.extra_terms

/-- The unscaled increase at the first scaled decrease and the exact shortfall. -/
theorem deficit : a 23 < a 24 ∧ 2 * a 23 - a 24 = 718636135679194643 := by
  simpa only [index_a] using IndexAudit.scaled_deficit

/-- Every tail starting no later than position 24 first decreases at the
same original pair, irrespective of the starting label in the denominator. -/
theorem first_scaled_drop (start offset : ℕ) (h : start ≤ 23) :
    IsLeast {i : ℕ | scaled start offset (i+1) < scaled start offset i} (23 - start) := by
  constructor
  · rw [Set.mem_ofPred_eq, ← not_le, rises, Nat.sub_add_cancel h, IndexAudit.extra_terms.2.1, IndexAudit.extra_terms.2.2]
    decide +kernel
  intro i hi
  by_contra! he
  exact (not_lt_of_ge ((rises start offset i).mpr (IndexAudit.doubles_before (i+start) (by omega)))) hi

/-- In particular, neither of the two conventional indexings is monotone after scaling. -/
theorem scaled_failure (start offset : ℕ) (h : start ≤ 23) :
    ¬ Monotone (scaled start offset) := by
  intro hm
  exact (not_lt_of_ge (hm (Nat.le_succ (23 - start)))) (first_scaled_drop start offset h).1

end A279609Registry

#print axioms A279609Registry.criteria
#print axioms A279609Registry.all_pairs
#print axioms A279609Registry.shifted
#print axioms A279609Registry.nonnegative
#print axioms A279609Registry.robin_criterion
#print axioms A279609Registry.excursions
#print axioms A279609Registry.growth
#print axioms A279609Registry.exception
#print axioms A279609Registry.inputs
#print axioms A279609Registry.values
#print axioms A279609Registry.deficit
#print axioms A279609Registry.first_scaled_drop
#print axioms A279609Registry.scaled_failure
