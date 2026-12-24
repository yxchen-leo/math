module

-- Math collection. Rebased project imports. See notices/sources.json.
public import Math.NumberTheory.OEISA279609.OEISAudit

/-!
# The two monotonicity questions in the comment on OEIS A279609

Index zero denotes the first colossally abundant number. The sequence in
the article is indexed from one. The b-file labels the first entry two.
The scaled comparison has the same sign for every fixed change of labels.
-/
@[expose] public section
namespace IndexAudit
open A279609Converse A279609Enumeration A279609StepProof A279609Trace
open A279609Finite A279609Product A279609Numbers HarmonicAudit
open OMA.S_oeis_a279609
open ArithmeticFunction (sigma)
noncomputable section

set_option maxHeartbeats 6000000
set_option maxRecDepth 18000

/-- Exact positions, the three multipliers after position 22 are 41, 43 and 2. -/
theorem nextThree :
    c 22 = 9200527969062830400 ∧
    c 23 = 395622702669701707200 ∧
    c 24 = 791245405339403414400 := by
  let ps : List ℕ := [3,2,5,2,3,7,2,11,13,2,3,5,17,19,23,2,29,31,7,3,37,41,43,2]
  have hu := start_two maximizers (below order steps)
  have ho := order
  have hs := steps
  rw [show multipliers = ps ++ multipliers.drop 24 from rfl] at ho hs
  have r := firstProducts ps _ start hu ho hs
  have t : reads 22 [9200527969062830400,395622702669701707200,791245405339403414400] :=
    r.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  exact ⟨t.1,t.2.1,t.2.2.1⟩

theorem bounds23 :
    ((1712740195139495761:ℚ):ℝ) ≤ gap 9200527969062830400 ∧
      gap 9200527969062830400 < ((1712740195139495762:ℚ):ℝ) := by
  have hs : sigma 1 9200527969062830400 = 60388297378401484800 :=
    factor [(2,6),(3,4),(5,2),(7,2),(11,1),(13,1),(17,1),(19,1),(23,1),(29,1),(31,1),(37,1),(41,1)] (by decide +kernel)
  exact interval 62 5 1712740195139495761 1712740195139495762
    (57721566490153286066085469/10^26) (57721566490153286066086472/10^26)
    (4424300820914433687468549381/10^26) (4424300820914433687468550396/10^26)
    (178107241799019798533329219/10^26) (178107241799019798533331009/10^26)
    (378969735239657553932614219/10^26) (378969735239657553932614246/10^26)
    hs (by decide +kernel)

theorem term23 : F 9200527969062830400 = 1712740195139495761 :=
  integer (i:=1712740195139495761) bounds23 (by decide +kernel)

theorem bounds24 :
    ((70751447496390094448:ℚ):ℝ) ≤ gap 395622702669701707200 ∧
      gap 395622702669701707200 < ((70751447496390094449:ℚ):ℝ) := by
  have hs : sigma 1 395622702669701707200 = 2657085084649665331200 :=
    factor [(2,6),(3,4),(5,2),(7,2),(11,1),(13,1),(17,1),(19,1),(23,1),(29,1),(31,1),(37,1),(41,1),(43,1)] (by decide +kernel)
  exact interval 68 5 70751447496390094448 70751447496390094449
    (57721566490153286060777382/10^26) (57721566490153286060778385/10^26)
    (4800420832483789929810525545/10^26) (4800420832483789929810526561/10^26)
    (178107241799019798523875132/10^26) (178107241799019798523876921/10^26)
    (387128868049892292866692881/10^26) (387128868049892292866692906/10^26)
    hs (by decide +kernel)

theorem term24 : F 395622702669701707200 = 70751447496390094448 :=
  integer (i:=70751447496390094448) bounds24 (by decide +kernel)

theorem bounds25 :
    ((140784258857100994253:ℚ):ℝ) ≤ gap 791245405339403414400 ∧
      gap 791245405339403414400 < ((140784258857100994254:ℚ):ℝ) := by
  have hs : sigma 1 791245405339403414400 = 5335092099099721728000 :=
    factor [(2,7),(3,4),(5,2),(7,2),(11,1),(13,1),(17,1),(19,1),(23,1),(29,1),(31,1),(37,1),(41,1),(43,1)] (by decide +kernel)
  exact interval 69 5 140784258857100994253 140784258857100994254
    (57721566490153286060714190/10^26) (57721566490153286060715193/10^26)
    (4869735550539784460752185565/10^26) (4869735550539784460752186581/10^26)
    (178107241799019798523762583/10^26) (178107241799019798523764372/10^26)
    (388562472687694081669546416/10^26) (388562472687694081669546441/10^26)
    hs (by decide +kernel)

theorem term25 : F 791245405339403414400 = 140784258857100994253 :=
  integer (i:=140784258857100994253) bounds25 (by decide +kernel)

theorem extra_terms :
    a 22 = 1712740195139495761 ∧
    a 23 = 70751447496390094448 ∧
    a 24 = 140784258857100994253 := by
  simp only [a_eq,nextThree.1,nextThree.2.1,nextThree.2.2,term23,term24,term25,true_and]

/-- On the next transition, the unscaled term increases but falls short of doubling. -/
theorem scaled_deficit :
    a 23 < a 24 ∧ 2 * a 23 - a 24 = 718636135679194643 := by
  rw [extra_terms.2.1,extra_terms.2.2]
  decide +kernel

theorem doubles_before (i : ℕ) (hi : i < 23) : 2 * a i ≤ a (i+1) := by
  by_cases h : i < 21
  · have all : ∀ k : Fin 21,
      2 * ((entries 0 22)[k.val]?).getD 0 ≤ ((entries 0 22)[k.val+1]?).getD 0 := by
      rw [first22]
      decide +kernel
    have t := all ⟨i,h⟩
    change 2 * ((entries 0 22)[i]?).getD 0 ≤ ((entries 0 22)[i+1]?).getD 0 at t
    rw [entries_get 0 22 i (by omega),entries_get 0 22 (i+1) (by omega),
        Nat.zero_add,Nat.zero_add] at t
    exact t
  have end22 := entries_get 0 22 21 (by decide)
  rw [first22] at end22
  have last : a 21 = 41803530162253946 := end22.symm
  interval_cases i <;> norm_num [last,extra_terms.1,extra_terms.2.1]

/-- The offset fixes how one labels the first term in the denominator. -/
def scaled (offset i : ℕ) : ℚ := (a i : ℚ) / 2^(i+offset)

theorem scaled_step (offset i : ℕ) :
    scaled offset i ≤ scaled offset (i+1) ↔ 2 * a i ≤ a (i+1) := by
  unfold scaled
  rw [div_le_div_iff₀ (by positivity) (by positivity), Nat.succ_add, pow_succ]
  rw [mul_comm ((2:ℚ)^(i+offset)) 2, ← mul_assoc, mul_le_mul_iff_left₀ (by positivity), mul_comm _ (2:ℚ)]
  exact_mod_cast Iff.rfl

/-- For every fixed choice of labels the first decrease is from positions 24 to 25. -/
theorem first_scaled_drop (offset : ℕ) :
    IsLeast {i : ℕ | scaled offset (i+1) < scaled offset i} 23 := by
  constructor
  · rw [Set.mem_ofPred_eq, ← not_le, scaled_step, extra_terms.2.1, extra_terms.2.2]
    decide +kernel
  intro i h
  exact le_of_not_gt fun hi => (not_lt_of_ge ((scaled_step offset i).mpr (doubles_before i hi))) h

theorem scaled_not_monotone (offset : ℕ) : ¬ Monotone (scaled offset) := by
  intro h
  exact (not_lt_of_ge (h (Nat.le_succ 23))) (first_scaled_drop offset).1

/-- The outstanding hypothesis H3 of the catalogue reduction is equivalent to RH. -/
theorem robin_h3 : OMA.R_oeis_a279609_R1.H3 ↔ RiemannHypothesis := by
  refine ⟨?_, A279609Robin.equation4⟩
  intro h
  apply A279609Paper.main.1.mpr
  exact OMA.R_oeis_a279609_R1.main A279609Replay.h1 CA279609.supportBound h A279609.smoothBound

/-- Rewriting the catalogue predicate with the increasing enumeration loses no ties. -/
theorem all_pairs : Monotonicity ↔ Monotone a := by
  have h : RiemannHypothesis ↔ Monotone a := by simpa using shifted 0
  exact A279609Paper.main.1.symm.trans h

/-- Nonnegativity on this subsequence suffices, as in Smith's comment. -/
theorem nonnegative : RiemannHypothesis ↔ ∀ j, 0 ≤ a j := by
  constructor
  · intro rh j
    rw [a_eq, A279609Certificate.floor_realGap, Int.floor_nonneg]
    exact (A279609Background.strict_lagarias rh (member j).1).le
  intro h
  apply A279609Paper.main.2.2.mpr
  refine ⟨0,?_⟩
  intro n hn
  obtain ⟨j, rfl⟩ := onto hn
  have t := h j
  rw [a_eq,A279609Certificate.floor_realGap,Int.floor_nonneg] at t
  exact t

end
end IndexAudit

#print axioms IndexAudit.nextThree
#print axioms IndexAudit.bounds23
#print axioms IndexAudit.term23
#print axioms IndexAudit.bounds24
#print axioms IndexAudit.term24
#print axioms IndexAudit.bounds25
#print axioms IndexAudit.term25
#print axioms IndexAudit.extra_terms
#print axioms IndexAudit.scaled_deficit
#print axioms IndexAudit.doubles_before
#print axioms IndexAudit.scaled_step
#print axioms IndexAudit.first_scaled_drop
#print axioms IndexAudit.scaled_not_monotone
#print axioms IndexAudit.robin_h3
#print axioms IndexAudit.all_pairs
#print axioms IndexAudit.nonnegative
