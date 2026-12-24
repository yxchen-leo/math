module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Analysis.DyadicSeries.DyCalc

/-!
# Disjoint certified values of G

Starting at x / 2^42 and taking 49 doublings ends at 128 x.
The two finite interval tests below are evaluated by kernel reduction.
-/

@[expose] public section
noncomputable section
open Real Filter Finset Topology MeasureTheory
namespace MO94143.Dyadic.Correction

variable {x y : ℝ} {s k : ℕ}

open Bounds

def unitStart : V := (1:V)/4398046511104
def otherStart : V := (3:V)/8796093022208

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem box_one :
    box unitStart (dec 123729267990000000000) (dec 123729268010000000000) 49 :=
  by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem box_other :
    box otherStart (dec 123687774440000000000) (dec 123687774460000000000) 49 :=
  by decide +kernel

theorem first_value : 12372926/10^7 < G 1 ∧ G 1 < 12372927/10^7 := by
  have h : unitStart.v = 1/2^42 := by
    rw [unitStart,V.div_v,V.one_v]
    change (1:ℝ)/↑(4398046511104:ℕ) = _
    norm_num
  have hp : 0 < unitStart.v := by rw [h];norm_num
  obtain ⟨hl,hu⟩ := box_valid hp box_one
  rw [dec_val] at hl hu
  have ha := truncation hp (by rw [h];norm_num) (k := 49)
    (by rw [grow,h];norm_num) (by linarith only [hu])
  rw [← G_doubling unitStart.v 42,show (2:ℝ)^42*unitStart.v = 1 by rw [h];norm_num] at ha
  obtain ⟨a,b⟩ := abs_le.mp ha
  exact ⟨by linarith only [hl,a],by linarith only [hu,b]⟩

theorem second_value :
    12368777/10^7 < G (3/2) ∧ G (3/2) < 12368778/10^7 := by
  have h : otherStart.v = (3/2)/2^42 := by
    rw [otherStart,V.div_v]
    change (↑(3:ℕ):ℝ)/↑(8796093022208:ℕ) = _
    norm_num
  have hp : 0 < otherStart.v := by rw [h];norm_num
  obtain ⟨hl,hu⟩ := box_valid hp box_other
  rw [dec_val] at hl hu
  have ha := truncation hp (by rw [h];norm_num) (k := 49)
    (by rw [grow,h];norm_num) (by linarith only [hu])
  rw [← G_doubling otherStart.v 42,
    show (2:ℝ)^42*otherStart.v = 3/2 by rw [h];norm_num] at ha
  obtain ⟨a,b⟩ := abs_le.mp ha
  exact ⟨by linarith only [hl,a],by linarith only [hu,b]⟩

theorem G_separated : G (3/2) < G 1 := by
  linarith only [second_value.2,first_value.1]

end MO94143.Dyadic.Correction
