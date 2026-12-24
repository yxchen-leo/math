module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.InformationTheory.CirculantEntropy.SourceComparison

@[expose] public section

noncomputable section
namespace Circulant.Conditional.Example
open OMA.S_mo_176987 Finset

abbrev output (s : ℕ) := bitsOut 2 s (by decide)

def count (s : ℕ) (v x : Bits 2) := fibre (sec (output s) v) (output s (x,v))

/-- When s is at least two the first two rows determine all the rest. -/
lemma period_two (s : ℕ) (hs : 2 ≤ s) (x y v : Bits 2) :
    output s (x,v) = output s (y,v) ↔ output 2 (x,v) = output 2 (y,v) := by
  constructor
  · exact fun h => funext fun i => congrFun h (i.castLE hs)
  · refine fun h => funext fun i => ?_
    simpa only [output, bitsOut, circ, shiftIdx, Nat.mod_mod] using
      congrFun h ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩

lemma count_eq (s : ℕ) (hs : 2 ≤ s) (v x : Bits 2) : count s v x = count 2 v x :=
  congrArg card (filter_congr (s := univ) fun y _ => period_two s hs y x v)

/-- The 16 fibres counted with multiplicity, by kernel reduction. -/
theorem tally :
    (∀ v x, count 2 v x = 2 ^ Nat.log 2 (count 2 v x)) ∧
    (∑ v, ∑ x, count 2 v x) = 30 ∧ (∑ v, ∑ x, Nat.log 2 (count 2 v x)) = 10 := by
  decide +kernel

/-- Section 8, shared-input collision probability. -/
theorem collision (s : ℕ) (hs : 2 ≤ s) : pairs (output s) / 2^(3*2) = 15/32 := by
  change (∑ v, ∑ x, (count s v x:ℝ)) / 2^(3*2) = 15/32
  norm_num [count_eq s hs, ← Nat.cast_sum, tally.2.1]

lemma information (s : ℕ) (hs : 2 ≤ s) (v x : Bits 2) :
    -(Real.log ((count s v x : ℝ) / Fintype.card (Bits 2)) / Real.log 2) =
      2 - (Nat.log 2 (count 2 v x) : ℝ) := by
  have he := congrArg (Nat.cast : ℕ → ℝ) ((count_eq s hs v x).trans (tally.1 v x))
  rw [he, sizeBits, Nat.cast_pow, Nat.cast_ofNat, Real.log_div (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, sub_div]
  simp [(Real.log_pos (by norm_num : (1:ℝ)<2)).ne']

/-- Section 8, conditional entropy for every list with at least two rows. -/
theorem conditioned (s : ℕ) (hs : 2 ≤ s) : given (output s) = 11/8 := by
  simp only [given, entropy_eq_average_information]
  change (∑ v, (∑ x, -(Real.log ((count s v x:ℝ) / Fintype.card (Bits 2)) / Real.log 2)) /
    Fintype.card (Bits 2)) / Fintype.card (Bits 2) = 11/8
  simp only [information s hs, ← sum_div, sum_sub_distrib, ← Nat.cast_sum, tally.2.2]
  norm_num [Bits]

theorem at_rows :
    given (output (rows 2)) = 11/8 ∧ pairs (output (rows 2)) / 64 = 15/32 := by
  have hs : 2 ≤ rows 2 := le_of_not_gt (mt (cutoff 2 le_rfl).mp (by decide))
  exact ⟨conditioned _ hs,
    by simpa only [show (2:ℝ)^(3*2) = 64 by norm_num] using collision _ hs⟩

end Circulant.Conditional.Example
end
