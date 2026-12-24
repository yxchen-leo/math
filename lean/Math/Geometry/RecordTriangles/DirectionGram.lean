module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section
/-! Gram-matrix estimates for the primitive-direction count. -/

namespace LatticeTriangles

/-- With v and w as the ordered basis, write s,t for their squared lengths
and r for the dot product. If w-v is at least as long as v, then no vector
of length at most |v| with nonzero first coordinate can point in a fourth
direction. The result is also valid for a tie. -/
theorem short_coefficients {s t r a b : ℤ}
    (hs : 0 < s) (ht : 0 < t) (hr : 0 ≤ r) (hrv : 2*r ≤ s) (hrw : 2*r ≤ t)
    (h : a^2*s + 2*a*b*r + b^2*t ≤ s) :
    a = 0 ∨ ((a = 1 ∨ a = -1) ∧ (b = 0 ∨ (b = -a ∧ t = 2*r))) := by
  have disc : 3*s*t ≤ 4*(s*t-r^2) := by
    nlinarith [mul_le_mul hrv hrw (by omega) (by omega)]
  have aux : a^2*(s*t-r^2) + (a*r+b*t)^2 ≤ s*t := by
    nlinarith only [mul_le_mul_of_nonneg_right h ht.le]
  have ha : a^2 < 4 := by
    by_contra! bad
    have hp : 0 < s*t := mul_pos hs ht
    have hdisc : 0 ≤ s*t-r^2 := by nlinarith
    nlinarith only [mul_le_mul_of_nonneg_right bad hdisc, aux, disc, hp, sq_nonneg (a*r+b*t)]
  by_cases h0 : a = 0
  · exact Or.inl h0
  have ha' : a = 1 ∨ a = -1 := by
    by_contra! hu
    have hx : a ≤ -2 ∨ 2 ≤ a := by omega
    rcases hx with hx | hx <;> nlinarith
  refine Or.inr ⟨ha', ?_⟩
  by_cases hb : b = 0
  · exact Or.inl hb
  have hab : 2*a*b*r + b^2*t ≤ 0 := by
    rcases ha' with ha' | ha' <;> subst a <;> nlinarith
  have hbb : b^2*t ≤ b^2*(2*r) := by
    have hm : 0 ≤ (b^2+a*b)*(2*r) := by
      apply mul_nonneg _ (by omega)
      rcases ha' with ha' | ha' <;> rcases (show b ≤ -1 ∨ 1 ≤ b by omega) with hb'|hb' <;>
        subst a <;> nlinarith
    nlinarith only [hm,hab]
  have hb2 : 0 < b^2 := sq_pos_of_ne_zero hb
  have htr : t = 2*r := le_antisymm (le_of_mul_le_mul_left hbb hb2) hrw
  have hz : (b^2 + a*b)*t ≤ 0 := by
    rw [htr]
    nlinarith only [hab, show b^2*t = b^2*(2*r) by rw [htr]]
  have hp : b^2 + a*b ≤ 0 := by
    by_contra! hp
    exact (not_lt.mpr hz) (mul_pos hp ht)
  refine Or.inr ⟨?_,htr⟩
  rcases ha' with ha' | ha' <;> subst a
  · have : -1 ≤ b ∧ b ≤ 0 := by constructor <;> by_contra! hk <;> nlinarith
    omega
  · have : 0 ≤ b ∧ b ≤ 1 := by constructor <;> by_contra! hk <;> nlinarith
    omega

/-- The projection test for charging a triangle to its largest edge. -/
theorem projection_interval {s t r : ℤ} (ht : 0 < t)
    (h₁ : t ≤ s) (h₂ : s+t-2*r ≤ s) (hp : 0 < s+t-2*r) :
    0 < r ∧ r < s := by omega

/-- In a reduced basis, if the partner is too long for the incircle,
then the shortest vector has squared length 1, 2 or 4. -/
theorem thin_lengths {n s t r : ℤ} (hn : 3 ≤ n)
    (hs : 0 < s) (hst : s ≤ t) (hr : 0 ≤ r) (hrv : 2*r ≤ s)
    (hd : s*t-r^2 = 4*n^2) (hl : n^2 < t)
    (hxy : ∃ x y : ℤ, s = x^2+y^2) : s = 1 ∨ s = 2 ∨ s = 4 := by
  have hr2 : 4*r^2 ≤ s*t := by
    nlinarith [mul_le_mul hrv (show 2*r ≤ t by omega) (by omega) (by omega)]
  have h5 : s ≤ 5 := by
    by_contra! h
    have sub : 6*n^2 ≤ s*t := mul_le_mul (by omega) hl.le (sq_nonneg _) hs.le
    nlinarith only [hd,hr2,sub,show 0 < n^2 by positivity]
  have h4 : s ≤ 4 := by
    by_contra! h
    have : s = 5 := by omega
    subst s
    have hx : r ≤ 2 := by omega
    nlinarith
  obtain ⟨x,y,hxy⟩ := hxy
  have hx : 0 ≤ x^2 := sq_nonneg _
  have hy : 0 ≤ y^2 := sq_nonneg _
  have check (u : ℤ) (hu : u^2 ≤ 3) : u^2 ≤ 1 := by
    by_contra! bad
    by_cases hu' : u ≤ -2
    · nlinarith
    by_cases hu'' : u ≥ 2
    · nlinarith
    have : u = -1 ∨ u = 0 ∨ u = 1 := by omega
    rcases this with h|h|h <;> subst u <;> norm_num at bad
  by_cases h : s = 3
  · have hx' := check x (by omega)
    have hy' := check y (by omega)
    omega
  · omega

end LatticeTriangles
