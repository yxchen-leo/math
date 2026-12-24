module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Combinatorics.DyadicFourCycles.PolygonTable
public import Math.Combinatorics.DyadicFourCycles.LineBound
public import Mathlib.Analysis.Convex.SpecificFunctions.Deriv

/-!
# Comparing a regular polygon with the best line

For each fixed step bound the polygon wins up to m = 8r, apart from
the degenerate tie at m = r. A five-step line wins for m ≥ 9r.
Beyond m = 8r the difference in favor of the five-step line increases.
-/

@[expose] public section
noncomputable section
open scoped CycleComparison.Numerals
open Real Set
open CycleComparison.Line

namespace CycleComparison.Polygon
set_option autoImplicit false

variable {m r : ℕ}

private theorem sine_pair {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1) :
    x - x^3/6 ≤ Real.sin x ∧ 0 < Real.sin x ∧
    1 / Real.sin x ≤ 1/x + x/5 := by
  have h := Real.abs_sub_sin_le x
  rw [abs_of_pos hx] at h
  have hl : x - x^3/6 ≤ Real.sin x := by linarith only [(abs_le.mp h).2]
  have h2 := pow_le_pow_left₀ hx.le hx' 2
  have hs : 0 < Real.sin x := by nlinarith [mul_le_mul_of_nonneg_left h2 hx.le]
  refine ⟨hl, hs, (div_le_iff₀ hs).2 ?_⟩
  have hv : 0 ≤ x^2 * (1 - x^2) := by
    apply mul_nonneg (sq_nonneg _)
    linarith only [h2]
  calc
    1 ≤ 1 + x^2*(1-x^2)/30 := by linarith
    _ = (1/x+x/5)*(x-x^3/6) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hl (by positivity)

private theorem angle (hm : 2 ≤ m) (hr : r ≤ m) :
    let x := π/(2*m)
    0 < x ∧ x ≤ 1 ∧ 1/x = 2*m/π ∧ 0 ≤ Real.sin (r*x) := by
  have h2 : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hm' : (0:ℝ) < m := by linarith
  have h : (r:ℝ) ≤ m := by exact_mod_cast hr
  refine ⟨by positivity, (div_le_iff₀ (by positivity : (0:ℝ) < 2*m)).2 ?_, ?_, ?_⟩
  · linarith only [Real.pi_lt_four,h2]
  · field_simp
  · apply Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
    rw [← mul_div_assoc, div_le_iff₀ (by positivity : (0:ℝ) < 2*m)]
    nlinarith [Real.pi_pos]

private theorem rewrite_coefficient (m r : ℕ) :
    let x := π/(2*m)
    coefficient m r = (1 - Real.sin (r*x))/Real.sin x := by
  simp only [coefficient, mul_div_assoc]

/-- A uniform error bound around the leading term for the regular polygon. -/
theorem polygon_bounds (hm : 2 ≤ m) (hr : r ≤ m) :
    2*m/π - r ≤ coefficient m r ∧ coefficient m r ≤ 2*m/π + 1/5 := by
  let x := π/(2*m)
  obtain ⟨hx,hx',he,hp⟩ := angle hm hr
  obtain ⟨_,hs,hu⟩ := sine_pair hx hx'
  rw [rewrite_coefficient, ← he]
  constructor
  · have hL := Real.sin_le (x := r*x) (by positivity)
    have hR := div_le_div_of_nonneg_left (sub_nonneg.mpr (Real.sin_le_one (r*x))) hs
      (Real.sin_le hx.le)
    refine le_trans ?_ hR
    apply (le_div_iff₀ hx).2
    rw [sub_mul, div_mul_cancel₀ _ hx.ne']
    linarith only [hL]
  · exact (div_le_div_of_nonneg_right (sub_le_self _ hp) hs.le).trans
      (hu.trans (by linarith only [hx']))

private theorem polygon_pos (hm : 2 ≤ m) (hr : r < m) :
    0 < coefficient m r := by
  obtain ⟨hx,hx',_,_⟩ := angle hm hr.le
  have h : (r:ℝ) < m := by exact_mod_cast hr
  have hp : (r:ℝ) * (π/(2*m)) < π/2 := by
    have hm' : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity : (0:ℝ) < 2*m)]
    nlinarith [Real.pi_pos]
  have hs := Real.sin_lt_sin_of_lt_of_le_pi_div_two
    ((neg_nonpos.mpr (by positivity : 0 ≤ π/2)).trans (by positivity)) le_rfl hp
  rw [Real.sin_pi_div_two] at hs
  rw [rewrite_coefficient]
  exact div_pos (sub_pos.mpr hs) (sine_pair hx hx').2.1

/-- Strict advantage over every admissible line value for r < m ≤ 8r. -/
theorem polygon_wins (hm : 2 ≤ m) (hr : r < m) (h8 : m ≤ 8*r)
    {l : ℕ} (hl : allowed m r l) : value m r l < coefficient m r := by
  by_cases h : m ≤ 2*r
  · have h0 : crossing m r 0 := by
      constructor <;> norm_num <;> omega
    refine (grid_le h0 hl.1).trans_lt ?_
    simpa [value] using polygon_pos hm hr
  · have h1 : crossing m r 1 := by
      constructor <;> norm_num <;> omega
    refine (grid_le h1 hl.1).trans_lt ?_
    have hm' : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    have h8' : (m:ℝ) ≤ 8*r := by exact_mod_cast h8
    have hp : 7*(m:ℝ)/11 < 2*m/π := by
      apply (lt_div_iff₀ Real.pi_pos).2
      nlinarith only [hm',mul_lt_mul_of_pos_left Real.pi_lt_d4 hm']
    have hb := (polygon_bounds hm hr.le).1
    norm_num [value]
    linarith only [hp,hb,h8',hm']

/-- The two values are zero when every pair is an allowed edge. -/
theorem polygon_tie (hm : 2 ≤ m) :
    coefficient m m = 0 ∧ value m m 1 = 0 ∧
    ∀ l, allowed m m l → value m m l ≤ 0 := by
  have hm' : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have h0 : crossing m m 0 := by constructor <;> norm_num <;> omega
  have hv : value m m 1 = 0 := by simp [value]
  refine ⟨?_,hv,fun l hl => (grid_le h0 hl.1).trans hv.le⟩
  rw [coefficient, show (m:ℝ)*π/(2*m) = π/2 by field_simp, Real.sin_pi_div_two]
  simp

/-- A five-step placement suffices as soon as m ≥ 9r. -/
theorem line_wins (hr : 0 < r) (h9 : 9*r ≤ m) :
    allowed m r 5 ∧ coefficient m r < value m r 5 := by
  refine ⟨⟨by decide, by omega⟩,?_⟩
  let x := π/(2*m)
  have hm : 2 ≤ m := by omega
  obtain ⟨hx,hx',he,_⟩ := angle hm (show r ≤ m by omega)
  obtain ⟨_,hs,hu⟩ := sine_pair hx hx'
  have hm' : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have h9' : (9:ℝ)*r ≤ m := by exact_mod_cast h9
  have hsmall : (r:ℝ)*x ≤ 2/9 := by
    unfold x
    rw [← mul_div_assoc, div_le_iff₀ (by positivity : (0:ℝ) < 2*m)]
    nlinarith only [h9',mul_le_mul_of_nonneg_left Real.pi_lt_four.le
      (Nat.cast_nonneg (α := ℝ) r)]
  have hx2 : x ≤ 2/9 := (le_mul_of_one_le_left hx.le hr').trans hsmall
  have hpos : 0 < (r:ℝ)*x := by positivity
  have hlo : (99/100:ℝ) * r ≤ Real.sin (r*x)/Real.sin x := by
    have h2 := pow_le_pow_left₀ hpos.le hsmall 2
    have h3 := mul_le_mul_of_nonneg_left h2 hpos.le
    have h4 := (sine_pair hpos (by linarith only [hsmall])).1
    apply (le_div_iff₀ hs).2
    apply le_trans (mul_le_mul_of_nonneg_left (Real.sin_le hx.le) (by positivity))
    nlinarith only [h3,h4,hpos]
  have hb : 2*m/π < (637/1000:ℝ)*m := by
    apply (div_lt_iff₀ Real.pi_pos).2
    nlinarith only [hm',mul_lt_mul_of_pos_left Real.pi_gt_d4 hm']
  rw [rewrite_coefficient,sub_div]
  norm_num [value]
  rw [← one_div]
  dsimp only [x] at hx2 hlo
  linarith only [hr',h9',hx2,he,hu,hlo,hb]

/-- At unit step the two ranges meet, so the threshold is exact. -/
theorem first_line_advantage (hm : 2 ≤ m) :
    (∃ l, allowed m 1 l ∧ coefficient m 1 < value m 1 l) ↔ 9 ≤ m := by
  constructor
  · rintro ⟨l,hl,hp⟩
    by_contra! hw
    exact (polygon_wins hm (by omega : 1 < m) (by omega) hl).not_ge hp.le
  · intro hw
    exact ⟨5,line_wins (by omega) (by omega)⟩

private theorem ratio_decrease {x y : ℝ} (hy : 0 < y) (hyx : y ≤ x)
    (ht : (r:ℝ)*x ≤ π) :
    Real.sin (r*x)/x ≤ Real.sin (r*y)/y := by
  have hx := hy.trans_le hyx
  have hd : y/x ≤ 1 := (div_le_one hx).mpr hyx
  have hp := strictConcaveOn_sin_Icc.concaveOn.2 ⟨le_rfl,pi_pos.le⟩
    ⟨by positivity,ht⟩ (sub_nonneg.mpr hd) (by positivity : 0 ≤ y/x) (sub_add_cancel 1 _)
  rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_zero, zero_add,
    sin_zero, mul_zero, zero_add, show y/x*(r*x) = r*y by field_simp] at hp
  rw [div_le_div_iff₀ hx hy]
  simpa only [div_mul_eq_mul_div, mul_comm] using (div_le_iff₀ hx).mp
    (show y*Real.sin (r*x)/x ≤ Real.sin (r*y) by rw [← div_mul_eq_mul_div]; exact hp)

/-- In the transition range the line with five steps improves strictly faster. -/
theorem separation_increases {n : ℕ} (hr : 0 < r) (hm : 8*r ≤ m) (hn : m < n) :
    value m r 5 - coefficient m r < value n r 5 - coefficient n r := by
  let x := π/(2*m)
  let y := π/(2*n)
  obtain ⟨hx,hx',he,_⟩ := angle (by omega : 2 ≤ m) (by omega : r ≤ m)
  obtain ⟨hy,hy',hf,hp⟩ := angle (by omega : 2 ≤ n) (by omega : r ≤ n)
  obtain ⟨_,hxs,_⟩ := sine_pair hx hx'
  obtain ⟨_,hys,hu⟩ := sine_pair hy hy'
  have hm' : (8:ℝ) ≤ m := by exact_mod_cast (show 8 ≤ m by omega)
  have hn' : (m:ℝ)+1 ≤ n := by exact_mod_cast (show m+1 ≤ n by omega)
  have hr' : (r:ℝ) ≤ m := by exact_mod_cast (show r ≤ m by omega)
  have mpos : (0:ℝ) < m := by linarith
  have npos : (0:ℝ) < n := by linarith
  have hyx : y ≤ x := div_le_div_of_nonneg_left pi_pos.le (by positivity) (by linarith)
  have hy2 : y ≤ 1/4 := by
    apply (div_le_iff₀ (by positivity : (0:ℝ) < 2*n)).2
    linarith only [pi_lt_four,hm',hn']
  have ht : (r:ℝ)*x ≤ π := by
    unfold x
    rw [← mul_div_assoc, div_le_iff₀ (by positivity : (0:ℝ) < 2*m)]
    nlinarith only [mul_le_mul_of_nonneg_right hr' pi_pos.le, pi_pos, mpos]
  have hq := ratio_decrease hy hyx ht
  have h1 := div_le_div_of_nonneg_left (sub_nonneg.mpr (Real.sin_le_one (r*x))) hxs
    (Real.sin_le hx.le)
  have h2 := div_le_div_of_nonneg_left hp hys (Real.sin_le hy.le)
  have h3 : 2*(n:ℝ)/π - 2*m/π < 2*(n-m:ℝ)/3 := by
    rw [← sub_div, div_lt_iff₀ pi_pos]
    nlinarith only [mul_lt_mul_of_pos_right pi_gt_three (show 0 < (n:ℝ)-m by linarith)]
  rw [rewrite_coefficient m r, rewrite_coefficient n r, sub_div, sub_div]
  rw [sub_div, sub_div] at h1
  norm_num [value]
  dsimp only [x,y] at *
  simp only [one_div] at *
  linarith only [h1,h2,h3,hq,he,hf,hu,hn',hy2]

end CycleComparison.Polygon

end
