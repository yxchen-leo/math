module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Combinatorics.DyadicFourCycles.PolygonSeparation

/-!
# The unique change of the better placement at each step bound
-/

@[expose] public section
noncomputable section
open scoped CycleComparison.Numerals
open CycleComparison.Line

namespace CycleComparison.Polygon
set_option autoImplicit false

variable {m r : ℕ}

private theorem no_tie (hm : 4 ≤ m) (hr : r < m) :
    coefficient m r ≠ value m r 5 := by
  have h := coefficient_ne_rat hm hr ((m:ℚ) - ((m:ℚ)+r*12)/5)
  simpa [value] using h

/-- Exactly one threshold separates two strict comparisons. Below it, the polygon
beats every line. From it onwards the five-step line beats the polygon. -/
theorem threshold (hr : 0 < r) :
    ∃! M : ℕ, 8*r < M ∧ M ≤ 9*r ∧
      (∀ m, r < m → m < M → ∀ l, allowed m r l → value m r l < coefficient m r) ∧
      (∀ m, M ≤ m → allowed m r 5 ∧ coefficient m r < value m r 5) := by
  classical
  let P (m : ℕ) := 8*r < m ∧ coefficient m r < value m r 5
  have h9 : P (9*r) := ⟨by omega,(line_wins hr le_rfl).2⟩
  have ex : ∃ m, P m := ⟨9*r,h9⟩
  let M := Nat.find ex
  have hM : P M := Nat.find_spec ex
  have h8 := hM.1
  have hle : M ≤ 9*r := Nat.find_min' ex h9
  have small : ∀ m, r < m → m < M → ∀ l, allowed m r l → value m r l < coefficient m r := by
    intro m hm hm' l hl
    by_cases h : m ≤ 8*r
    · exact polygon_wins (by omega) hm h hl
    have hcr : crossing m r 2 := by constructor <;> norm_num <;> omega
    have hn : ¬ coefficient m r < value m r 5 :=
      fun ht => Nat.find_min ex hm' ⟨by omega,ht⟩
    exact (grid_le hcr hl.1).trans_lt
      (lt_of_le_of_ne (le_of_not_gt hn) (no_tie (by omega) hm).symm)
  have large : ∀ m, M ≤ m → allowed m r 5 ∧ coefficient m r < value m r 5 := by
    intro m hm
    refine ⟨by unfold allowed; norm_num; omega, ?_⟩
    rcases hm.eq_or_lt with h|h
    · exact h ▸ hM.2
    · have hs := separation_increases hr h8.le h
      linarith only [hs,hM.2]
  refine ⟨M, ⟨h8,hle,small,large⟩, ?_⟩
  rintro N ⟨hn,_,low,high⟩
  apply le_antisymm
  · by_contra! h
    exact (low M (by omega) h 5 (large M le_rfl).1).not_ge (large M le_rfl).2.le
  · exact Nat.find_min' ex ⟨hn,(high N le_rfl).2⟩

end CycleComparison.Polygon
