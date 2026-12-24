module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Analysis.DyadicSeries.DyTest

/-!
# Table in Section 4

The six inequalities certify both strict bounds in each row, including
the stated decimal increment of one unit in the seventh place.
-/

@[expose] public section
noncomputable section
open Real Filter Finset Topology MeasureTheory
namespace MO94143.Dyadic.Correction

variable {x y : ℝ} {s k : ℕ}

open Bounds

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5500000 in
theorem check_32 : tableTest 1 5 5 unitStart 12244729 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5500000 in
theorem check_512 : tableTest 1 9 9 unitStart 12364782 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5500000 in
theorem check_2048 : tableTest 1 11 11 unitStart 12370889 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5500000 in
theorem check_96 : tableTest 3 5 6 otherStart 12324203 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5500000 in
theorem check_384 : tableTest 3 7 8 otherStart 12357630 := by decide +kernel

theorem table_rows :
    row 8 11882053 ∧
    row 32 12244729 ∧
    row 512 12364782 ∧
    row 2048 12370889 ∧
    row 96 12324203 ∧
    row 384 12357630 := by
  have h : unitStart.v = 1/2^42 := by
    rw [unitStart,V.div_v,V.one_v]
    change (1:ℝ)/↑(4398046511104:ℕ) = _
    norm_num
  have h' : otherStart.v = (3/2)/2^42 := by
    rw [otherStart,V.div_v]
    change (↑(3:ℕ):ℝ)/↑(8796093022208:ℕ) = _
    norm_num
  have hp : (1:ℝ) ∈ Set.Icc (1:ℝ) 2 := ⟨le_rfl,by norm_num⟩
  have hp' : (3:ℝ)/2 ∈ Set.Icc (1:ℝ) 2 := ⟨by norm_num,by norm_num⟩
  exact ⟨
    estimate_row (by decide) (by decide) hp (by norm_num) h check_8,
    estimate_row (by decide) (by decide) hp (by norm_num) h check_32,
    estimate_row (by decide) (by decide) hp (by norm_num) h check_512,
    estimate_row (by decide) (by decide) hp (by norm_num) h check_2048,
    estimate_row (by decide) (by decide) hp' (by norm_num) h' check_96,
    estimate_row (by decide) (by decide) hp' (by norm_num) h' check_384⟩
end MO94143.Dyadic.Correction
