module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Combinatorics.DyadicFourCycles.LineGeometry
public import Math.Combinatorics.DyadicFourCycles.TerminalBound
public import Math.Combinatorics.DyadicFourCycles.PolygonCompare

/-!
# Specializations and numerical examples in the placement problem
-/

@[expose] public section
noncomputable section
open scoped CycleComparison.Numerals
open Real Set

namespace CycleComparison.Optimum
set_option autoImplicit false

/-- The square is optimal when all splits are permitted. -/
theorem all_splits : sharp (Icc (0:ℝ) 1) = Real.sqrt 2 - 1 := by
  have h : (1:ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num : (0:ℝ) ≤ 1)]
    norm_num
  rw [sharp,csInf_Icc (by norm_num),csSup_Icc (by norm_num)]
  simp only [mul_zero,sub_self,max_self]
  exact max_eq_left (by linarith)

/-- A singleton set of split ratios admits the larger of the two line values. -/
theorem fixed_split {p : ℝ} :
    sharp {p} = 2*max p (1-p) := by
  have h : Real.sqrt 2 < 2 := (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)
  rw [sharp, csInf_singleton, csSup_singleton, mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
  apply max_eq_right
  rcases le_total p (1-p) with hp|hp
  · exact le_max_of_le_right (by linarith)
  · exact le_max_of_le_left (by linarith)

end CycleComparison.Optimum

namespace CycleComparison.Line
set_option autoImplicit false

/-- Each row in the line column is rounded correctly to four decimal places. -/
theorem line_rounded :
    |value 2 1 1 - 0| < 1/20000 ∧
    |value 4 1 3 - 13333/10000| < 1/20000 ∧
    |value 9 1 5 - 48000/10000| < 1/20000 ∧
    |value 10 1 5 - 56000/10000| < 1/20000 ∧
    |value 20 1 7 - 137143/10000| < 1/20000 := by
  norm_num [value]

/-- The displayed eighteen coordinates, the actual maximum step and the demand sum. -/
theorem eighteen :
    let p := folded 9 1 5
    (List.range 18).map (fun i => 5 * p i) =
      [0,1,2,3,4,5,5,5,5,5,4,3,2,1,0,0,0,0] ∧
    Placed 9 1 p 0 1 (1/5) ∧ 5 * distanceSum 9 p = 33 ∧
    distanceSum 9 p - 9*(1/5) = 24/5 := by
  let p := folded 9 1 5
  have h : allowed 9 1 (2*2+1) := by constructor <;> decide
  obtain ⟨h0,h1⟩ := admissible (by decide : 0 < 1) (by decide : 1 ≤ 9) h
  have he := folded_value (by decide : 0 < 1) h
  change distanceSum 9 p - (↑(9:ℕ):ℝ)*(1/(↑(5:ℕ):ℝ)) = value 9 1 5 at he
  norm_num [value] at he
  refine ⟨?_,⟨h0.period,h0.unit,h0.lo,h0.hi,h0.steps,0,1,by decide,by decide,h1⟩,?_,?_⟩
  · rw [show List.range 18 = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17] by decide]
    norm_num [folded,stair,level]
  · change 5 * distanceSum 9 p = 33
    linarith only [he]
  · change distanceSum 9 p - 9*(1/5) = 24/5
    linarith only [he]

end CycleComparison.Line

end
