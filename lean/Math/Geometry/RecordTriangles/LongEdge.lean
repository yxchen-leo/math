module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Order.Ring.Abs

@[expose] public section
/-! A coordinate lemma for integral triangles of area equal to the box side.
    The proof uses only the upper bound on twice the area. -/

namespace LatticeTriangles

private theorem left_bound {n a b x y : ℤ} (hn : 0 < n)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hA : a ≤ n) (hB : b ≤ n)
    (hd : a*y-b*x ≤ 2*n)
    (h₂ : (a-x)^2+(b-y)^2 ≤ a^2+b^2) : a-n ≤ x := by
  by_contra! he
  have hx : 1 ≤ -x := by omega
  have hx2 : 0 < x^2 := by nlinarith
  have hp : 0 < a*x+b*y := by nlinarith [sq_nonneg y]
  have ha' : 1 ≤ a := by
    by_contra! h
    have hai : a = 0 := by omega
    have hx' : n+1 ≤ -x := by omega
    have hsq : (n+1)^2 ≤ x^2 := by nlinarith
    have hbsq : b^2 ≤ n^2 := by nlinarith
    nlinarith [sq_nonneg (b-y)]
  have hi : n ≤ a*(-x) := by
    have h : n-a+1 ≤ -x := by omega
    nlinarith [mul_nonneg (show 0 ≤ a-1 by omega) (show 0 ≤ n-a by omega),
      mul_le_mul_of_nonneg_left h ha]
  have hh : 2*n*b ≤ (a^2+b^2)*(-x) := by
    nlinarith [mul_le_mul_of_nonneg_right hi hb,
      mul_nonneg (sq_nonneg (a-b)) (show 0 ≤ -x by omega)]
  nlinarith [mul_pos (show 0 < a by omega) hp, mul_le_mul_of_nonneg_right hd hb]

theorem box_of_longest {n a b x y : ℤ} (hn : 0 < n)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hA : a ≤ n) (hB : b ≤ n)
    (hd : |a*y-b*x| ≤ 2*n)
    (h₁ : x^2+y^2 ≤ a^2+b^2)
    (h₂ : (a-x)^2+(b-y)^2 ≤ a^2+b^2) :
    a-n ≤ x ∧ x ≤ n ∧ b-n ≤ y ∧ y ≤ n := by
  obtain ⟨hm,hp⟩ := abs_le.mp hd
  refine ⟨left_bound hn ha hb hA hB hp h₂, ?_, ?_, ?_⟩
  · have h := left_bound (x := a-x) (y := b-y) hn ha hb hA hB
      (by nlinarith) (by nlinarith)
    omega
  · exact left_bound (x := y) (y := x) hn hb ha hB hA (by nlinarith) (by nlinarith)
  · have h := left_bound (x := b-y) (y := a-x) hn hb ha hB hA
      (by nlinarith) (by nlinarith)
    omega

end LatticeTriangles
