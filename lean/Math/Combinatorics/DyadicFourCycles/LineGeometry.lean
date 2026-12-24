module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Combinatorics.DyadicFourCycles.LineRealizer
public import Math.Combinatorics.DyadicFourCycles.TerminalWidth

/-!
# Line optimization without normalization

This file gives the statement for arbitrary endpoints and the Gaussian width
used in the paper, and evaluates the five line entries of the comparison table.
-/

@[expose] public section
noncomputable section
open scoped CycleComparison.Numerals

open MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace

namespace CycleComparison.Line

/-- The Gaussian width of the terminal set in one real dimension. -/
def lineWidth (m : ℕ) (x : ℕ → ℝ) : ℝ :=
  Real.sqrt (2*π) * ∫ g : ℝ, sSup ((fun i => g * x i) '' Set.Iio (2*m)) ∂stdGaussian ℝ

/-- Coordinates and extrema of a cyclic line placement. -/
structure Placed (m r : ℕ) (x : ℕ → ℝ) (a b c : ℝ) : Prop where
  period : ∀ i, x (i+2*m) = x i
  bounds : ∀ i, a ≤ x i ∧ x i ≤ b
  low : ∃ i, i < 2*m ∧ x i = a
  high : ∃ i, i < 2*m ∧ x i = b
  steps : ∀ i j, i ≤ j → j ≤ i+r → |x j - x i| ≤ c
  tight : ∃ i j, i ≤ j ∧ j ≤ i+r ∧ |x j - x i| = c

variable {m r : ℕ} {x : ℕ → ℝ} {a b c : ℝ}

private theorem top_projection (h : Placed m r x a b c) (g : ℝ) :
    sSup ((fun i => g * x i) '' Set.Iio (2*m)) = max (g*a) (g*b) := by
  obtain ⟨i,hi,he⟩ := h.low
  obtain ⟨j,hj,hf⟩ := h.high
  have left : g*a ∈ (fun i => g * x i) '' Set.Iio (2*m) := ⟨i,hi,congrArg (g*·) he⟩
  have right : g*b ∈ (fun i => g * x i) '' Set.Iio (2*m) := ⟨j,hj,congrArg (g*·) hf⟩
  have hu : max (g*a) (g*b) ∈ upperBounds ((fun i => g * x i) '' Set.Iio (2*m)) := by
    rintro _ ⟨l,_,rfl⟩
    rcases le_total g 0 with hg|hg
    · exact le_max_of_le_left (mul_le_mul_of_nonpos_left (h.bounds l).1 hg)
    · exact le_max_of_le_right (mul_le_mul_of_nonneg_left (h.bounds l).2 hg)
  exact le_antisymm (csSup_le ⟨_,left⟩ hu)
    (max_le (le_csSup ⟨_,hu⟩ left) (le_csSup ⟨_,hu⟩ right))

/-- The normalization on the line is exactly the range, including range zero. -/
theorem width_eq_range (h : Placed m r x a b c) : lineWidth m x = b-a := by
  obtain ⟨i,_,hi⟩ := h.low
  have he : a ≤ b := hi ▸ (h.bounds i).2
  have ht (g : ℝ) : 2 * max (g*a) (g*b) = (a+b)*g + (b-a)*|g| := by
    rcases le_total g 0 with h|h
    · rw [abs_of_nonpos h,max_eq_left (mul_le_mul_of_nonpos_left he h)]
      ring
    · rw [abs_of_nonneg h,max_eq_right (mul_le_mul_of_nonneg_left he h)]
      ring
  have hi' : Integrable (fun g : ℝ => g) (stdGaussian ℝ) := by
    simpa [Real.inner_apply] using IsGaussian.integrable_dual (stdGaussian ℝ) (innerSL ℝ (1:ℝ))
  have h0 : (∫ g : ℝ, g ∂stdGaussian ℝ) = 0 := by
    simp
  have h1 : Real.sqrt (2*π) * (∫ g : ℝ, |g| ∂stdGaussian ℝ) = 2 := by
    simpa [Real.inner_apply] using Optimum.projection (1:ℝ)
  have h2 : 2 * lineWidth m x = 2 * (b-a) := by
    unfold lineWidth
    rw [mul_left_comm,← integral_const_mul]
    simp_rw [top_projection h,ht]
    rw [integral_add (hi'.const_mul _) (hi'.abs.const_mul _),integral_const_mul,h0,
      mul_zero,zero_add,integral_const_mul,mul_left_comm,h1,mul_comm]
  linarith

theorem allowed_iff {l : ℕ} (hr : 0 < r) :
    allowed m r l ↔ 1 ≤ l ∧ l ≤ (m+r-1)/r := by
  rw [allowed,Nat.le_div_iff_mul_le hr,Nat.mul_comm l r,Nat.mul_sub_left_distrib,Nat.mul_one]
  have h : 1 ≤ l → r ≤ r*l := by intro h; nlinarith
  constructor
  · rintro ⟨h1,h2⟩
    have := h h1
    omega
  · rintro ⟨h1,h2⟩
    have := h h1
    omega

theorem original_le {k : ℕ} (hk : crossing m r k) (h : Placed m r x a b c)
    (hw : 0 < lineWidth m x) :
    (distanceSum m x - m*c)/lineWidth m x ≤ value m r (2*k+1) := by
  rw [width_eq_range h] at hw ⊢
  let y : ℕ → ℝ := fun i => (x i - a)/(b-a)
  have hy (i j : ℕ) : |y i - y j| = |x i - x j| / (b-a) := by
    dsimp only [y]
    rw [← sub_div,sub_sub_sub_cancel_right,abs_div,abs_of_pos hw]
  have hp : OnLine m r y (c/(b-a)) := by
    constructor
    · intro i
      simp only [y,h.period]
    · intro i
      exact ⟨div_nonneg (sub_nonneg.mpr (h.bounds i).1) hw.le,
        (div_le_iff₀ hw).mpr (by rw [one_mul]; exact sub_le_sub_right (h.bounds i).2 _)⟩
    · obtain ⟨i,hi,he⟩ := h.low
      exact ⟨i,hi,by simp [y,he]⟩
    · obtain ⟨i,hi,he⟩ := h.high
      exact ⟨i,hi,by simp [y,he,hw.ne']⟩
    · intro i j hij ht
      rw [hy]
      exact div_le_div_of_nonneg_right (h.steps i j hij ht) hw.le
  have he : distanceSum m y = distanceSum m x / (b-a) := by
    unfold distanceSum
    simp_rw [hy,div_eq_mul_inv]
    rw [Finset.sum_mul]
  rw [sub_div,← he,mul_div_assoc]
  exact line_le hk hp

/-- The line optimum for the Gaussian width and the actual largest edge length.
The grid cutoff (m+r−1)/r uses natural number division. -/
theorem line_geometry (hm : 2 ≤ m) (hr : 0 < r) (hrm : r ≤ m) :
    ∃ l ∈ Set.Icc 1 ((m+r-1)/r), Odd l ∧
      (∀ j ∈ Set.Icc 1 ((m+r-1)/r), value m r j ≤ value m r l) ∧
      (∀ (p : ℕ → ℝ) (u v C : ℝ), Placed m r p u v C → 0 < lineWidth m p →
        (distanceSum m p - m*C)/lineWidth m p ≤ value m r l) ∧
      ∃ (p : ℕ → ℝ) (u v C : ℝ), Placed m r p u v C ∧ 0 < lineWidth m p ∧
        (∀ i, (u+v)/2 ∈ segment ℝ (p i) (p (i+m))) ∧
        (distanceSum m p - m*C)/lineWidth m p = value m r l := by
  obtain ⟨k,hk⟩ := find_crossing (show 0 < m by omega) hr
  have hh := hk.allowed_odd
  obtain ⟨hp,he⟩ := admissible hr hrm hh
  have hs : Placed m r (folded m r (2*k+1)) 0 1 (1/(↑(2*k+1:ℕ):ℝ)) :=
    ⟨hp.period,hp.unit,hp.lo,hp.hi,hp.steps,⟨0,1,by omega,by omega,he⟩⟩
  refine ⟨2*k+1,(allowed_iff hr).mp hh,⟨k,rfl⟩,fun j hj => grid_le hk hj.1,
    fun _ _ _ _ => original_le hk,_,_,_,_,hs,?_,?_,?_⟩
  · rw [width_eq_range hs]
    norm_num
  · rw [zero_add]
    exact concurrent (by omega) _ _
  · rw [width_eq_range hs,sub_zero,div_one]
    exact folded_value hr hh

/-- An explicit remainder in the line asymptotic, uniform in m and r. -/
theorem line_error {k : ℕ} (hr : 0 < r) (h : crossing m r k) :
    let l := 2*k+1
    let z := Real.sqrt (2*(m:ℝ)*r)
    let e := value m r l - (m-z)
    0 ≤ e ∧ e ≤ (r:ℝ)/(2*l) ∧ e*z ≤ (r:ℝ)^2 := by
  let t := (2*(k:ℝ)+1)
  let z := Real.sqrt (2*(m:ℝ)*r)
  let e := value m r (2*k+1) - (m-z)
  have ht : 0 < t := by unfold t; positivity
  have hn : 0 ≤ z := Real.sqrt_nonneg _
  have hs : z^2 = 2*(m:ℝ)*r := Real.sq_sqrt (by positivity)
  have hl : 2*(r:ℝ)*k^2 ≤ m := by exact_mod_cast h.1.le
  have hu : (m:ℝ) ≤ 2*r*((k:ℝ)+1)^2 := by exact_mod_cast h.2
  have h1 : (r:ℝ)*(t-1) ≤ z := by
    have hh : ((r:ℝ)*(t-1))^2 ≤ z^2 := by
      dsimp only [t]
      linarith only [hs,mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α:=ℝ) r)]
    nlinarith
  have h2 : z ≤ (r:ℝ)*(t+1) := by
    have hh : z^2 ≤ ((r:ℝ)*(t+1))^2 := by
      dsimp only [t]
      linarith only [hs,mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α:=ℝ) r)]
    nlinarith [show 0 ≤ (r:ℝ)*(t+1) by positivity]
  have hi : e * (2*r*t) = (r:ℝ)^2 - (z-r*t)^2 := by
    unfold e
    rw [value,show (2*k+1)^2/2=2*k*(k+1) by
      rw [show (2*k+1)^2=2*(2*k*(k+1))+1 by ring];omega]
    unfold t
    push_cast
    have he : 2*(k:ℝ)+1 ≠ 0 := by positivity
    field_simp
    linarith only [hs]
  have h3 : 0 ≤ e := by
    apply nonneg_of_mul_nonneg_left _ (show (0:ℝ) < 2*r*t by positivity)
    rw [hi]
    linarith only [mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr h1)]
  have h4 : e ≤ (r:ℝ)/(2*t) := by
    apply (le_div_iff₀ (by positivity : (0:ℝ) < 2*t)).mpr
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < r)
    linarith only [hi,sq_nonneg (z-r*t)]
  have h5 : z ≤ 2*r*t := by
    unfold t at h2 ⊢
    linarith only [h2,show (0:ℝ) ≤ (k:ℝ)*r by positivity]
  refine ⟨h3,?_,?_⟩
  · push_cast
    exact h4
  · exact (mul_le_mul_of_nonneg_left h5 h3).trans (hi.le.trans (sub_le_self _ (sq_nonneg _)))

/-- Direct checks for the optimal odd parameters and the five exact line values. -/
theorem line_table :
    (crossing 2 1 0 ∧ value 2 1 1 = 0) ∧
    (crossing 4 1 1 ∧ value 4 1 3 = 4/3) ∧
    (crossing 9 1 2 ∧ value 9 1 5 = 24/5) ∧
    (crossing 10 1 2 ∧ value 10 1 5 = 28/5) ∧
    (crossing 20 1 3 ∧ value 20 1 7 = 96/7) := by
  norm_num [crossing,value]


end CycleComparison.Line
end
