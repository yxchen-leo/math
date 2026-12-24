module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Combinatorics.DyadicFourCycles.CycleNumerals
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-!
# The regular polygon coefficient

We enclose the sine at one ninth of the target angle by the cubic Taylor
polynomial with a fifth-order remainder. Two uses of the triple-angle
formula then give rational bounds for every entry of the table.
-/

@[expose] public section
noncomputable section
open scoped CycleComparison.Numerals

open Real Set
namespace CycleComparison.Polygon
set_option autoImplicit false

def coefficient (m r : ℕ) : ℝ :=
  (1 - Real.sin (r*π/(2*m))) / Real.sin (π/(2*m))

private theorem small {x u v : ℝ} (hu : 0 ≤ u) (h : x ∈ Icc u v) (hv : v ≤ 1) :
    Real.sin x ∈ Icc (u - v^3/6 - v^5/100) (v - u^3/6 + v^5/100) := by
  have hx := hu.trans h.1
  have hx' := h.2.trans hv
  have hs := Real.sin_bound (x := x) (by rwa [abs_of_nonneg hx])
  rw [abs_of_nonneg hx, abs_le] at hs
  have h3 := pow_le_pow_left₀ hu h.1 3
  have h3' := pow_le_pow_left₀ hx h.2 3
  have h5 := pow_le_pow_left₀ hx h.2 5
  constructor <;> linarith only [h.1, h.2, hs.1, hs.2, h3, h3', h5]

private theorem triple {x u v : ℝ} (hu : 0 ≤ u) (h : Real.sin x ∈ Icc u v) :
    Real.sin (3*x) ∈ Icc (3*u-4*v^3) (3*v-4*u^3) := by
  rw [Real.sin_three_mul]
  have h3 := pow_le_pow_left₀ hu h.1 3
  have h3' := pow_le_pow_left₀ (hu.trans h.1) h.2 3
  constructor <;> linarith only [h.1,h.2,h3,h3']

private theorem rounded (m : ℕ) (t u v a b c d : ℝ) (hm : 0 < m)
    (hu : 0 ≤ u) (hv : v ≤ 1)
    (h₁ : u*(18*m) ≤ 3.141592653589) (h₂ : 3.141592653590 ≤ v*(18*m))
    (ha : 0 ≤ a) (ha' : a ≤ u-v^3/6-v^5/100) (hb : v-u^3/6+v^5/100 ≤ b)
    (hc : 0 ≤ c) (hc' : c ≤ 3*a-4*b^3) (hd : 3*b-4*a^3 ≤ d)
    (hp : 0 < 3*c-4*d^3) (ht : 0 ≤ t)
    (hlo : (t+1-1/20000)*(3*d-4*c^3) < 1)
    (hhi : 1 < (t+1+1/20000)*(3*c-4*d^3)) :
    |coefficient m 1 - t| < 1/20000 := by
  let x := π/(18*m)
  have hx : x ∈ Icc u v := by
    have hm' : 0 < (18:ℝ)*m := by positivity
    exact ⟨(le_div_iff₀ hm').2 (h₁.trans (by linarith only [Real.pi_gt_d20])),
      (div_le_iff₀ hm').2 ((by linarith only [Real.pi_lt_d20] : π ≤ 3.141592653590).trans h₂)⟩
  have hs := small hu hx hv
  have hs' := triple ha (x := x) (v := b) ⟨ha'.trans hs.1,hs.2.trans hb⟩
  have hw := triple hc (x := 3*x) (v := d) ⟨hc'.trans hs'.1,hs'.2.trans hd⟩
  rw [show 3*(3*x) = π/(2*m) by unfold x; ring] at hw
  have hpos := hp.trans_le hw.1
  have hL := (mul_le_mul_of_nonneg_left hw.2
    (show 0 ≤ t+1-1/20000 by linarith only [ht])).trans_lt hlo
  have hU := hhi.trans_le (mul_le_mul_of_nonneg_left hw.1
    (show 0 ≤ t+1+1/20000 by linarith only [ht]))
  simp only [coefficient, Nat.cast_one, one_mul, abs_lt, lt_sub_iff_add_lt, sub_lt_iff_lt_add]
  constructor
  · apply (lt_div_iff₀ hpos).2
    linarith only [hL]
  · apply (div_lt_iff₀ hpos).2
    linarith only [hU]

private theorem row2 : |coefficient 2 1 - 4142/10000| < 1/20000 := by
  apply rounded 2 _ (3.141592653589/36) (3.141592653590/36)
    (8715564996/10^11) (8715575121/10^11) (25881876595/10^11) (25881907896/10^11) <;> norm_num

private theorem row4 : |coefficient 4 1 - 16131/10000| < 1/20000 := by
  apply rounded 4 _ (3.141592653589/72) (3.141592653590/72)
    (4361938445/10^11) (4361938764/10^11) (13052618345/10^11) (13052619313/10^11) <;> norm_num

private theorem row9 : |coefficient 9 1 - 47588/10000| < 1/20000 := by
  apply rounded 9 _ (3.141592653589/162) (3.141592653590/162)
    (1939133171/10^11) (1939133179/10^11) (5814482871/10^11) (5814482898/10^11) <;> norm_num

private theorem row10 : |coefficient 10 1 - 53925/10000| < 1/20000 := by
  apply rounded 10 _ (3.141592653589/180) (3.141592653590/180)
    (1745240639/10^11) (1745240645/10^11) (5233595609/10^11) (5233595630/10^11) <;> norm_num

private theorem row20 : |coefficient 20 1 - 117455/10000| < 1/20000 := by
  apply rounded 20 _ (3.141592653589/360) (3.141592653590/360)
    (872653548/10^11) (872653551/10^11) (2617694824/10^11) (2617694836/10^11) <;> norm_num

/-- All five entries have error strictly less than half a unit in the fourth decimal. -/
theorem polygon_table :
    |coefficient 2 1 - 4142/10000| < 1/20000 ∧
    |coefficient 4 1 - 16131/10000| < 1/20000 ∧
    |coefficient 9 1 - 47588/10000| < 1/20000 ∧
    |coefficient 10 1 - 53925/10000| < 1/20000 ∧
    |coefficient 20 1 - 117455/10000| < 1/20000 := by
  exact ⟨row2,row4,row9,row10,row20⟩

end CycleComparison.Polygon
