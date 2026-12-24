module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Combinatorics.DyadicFourCycles.DiamondBound

@[expose] public section
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Tensor.Diagonal
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open ArithmeticProofFramework Filter
noncomputable section
namespace CycleComparison.Diamond

namespace Round

/-- The numerator of a dyadic truncation toward zero. -/
def num (H : ℕ) (x : ℝ) : ℤ :=
  if 0 ≤ x then ⌊x * 2^H⌋ else -⌊(-x) * 2^H⌋

def val (H : ℕ) (x : ℝ) : ℝ := (num H x : ℝ) / 2^H

lemma floor_aux (H : ℕ) (x : ℝ) (h : 0 ≤ x) :
    let y : ℝ := (⌊x*2^H⌋ : ℝ) / 2^H
    |y| ≤ |x| ∧ |x-y| ≤ 1/2^H := by
  have hp : (0:ℝ) < 2^H := by positivity
  have hn : (0:ℝ) ≤ (⌊x*2^H⌋:ℝ) := by exact_mod_cast (Int.le_floor.mpr
    (by rw [Int.cast_zero]; exact mul_nonneg h hp.le) : (0:ℤ) ≤ ⌊x*2^H⌋)
  have he := (div_le_iff₀ hp).mpr (Int.floor_le (x*2^H))
  dsimp only
  rw [abs_of_nonneg (div_nonneg hn hp.le),abs_of_nonneg h,abs_of_nonneg (sub_nonneg.mpr he),
    sub_div',div_le_div_iff_of_pos_right hp]
  exact ⟨he, (sub_le_iff_le_add'.mpr (Int.lt_floor_add_one _).le)⟩
  exact hp.ne'

lemma bounds (H : ℕ) (x : ℝ) : |val H x| ≤ |x| ∧ |x-val H x| ≤ 1/2^H := by
  by_cases h : 0 ≤ x
  · simpa only [val,num,ite_eq_left h] using floor_aux H x h
  · have q := floor_aux H (-x) (by linarith)
    dsimp only at q
    simp only [val,num,ite_eq_right h,Int.cast_neg,neg_div]
    rw [abs_neg, show x - -((⌊(-x)*2^H⌋ : ℝ) / 2^H) = -(-x - (⌊(-x)*2^H⌋ : ℝ) / 2^H) by ring, abs_neg] 
    simpa only [abs_neg] using q

private lemma four {ε R : ℝ} (hr : 0 ≤ R)
    {a b c d a' b' c' d' : ℝ}
    (ha : |a| ≤ R) (hb : |b| ≤ R) (hc : |c| ≤ R)
    (kb : |b'| ≤ R) (kc : |c'| ≤ R) (kd : |d'| ≤ R)
    (ea : |a-a'| ≤ ε) (eb : |b-b'| ≤ ε) (ec : |c-c'| ≤ ε) (ed : |d-d'| ≤ ε) :
    |a*b*c*d-a'*b'*c'*d'| ≤ 4*R^3*ε := by
  have he := (abs_nonneg _).trans ea
  rw [show a*b*c*d-a'*b'*c'*d' = a*b*c*(d-d') + a*b*(c-c')*d' +
      a*(b-b')*c'*d' + (a-a')*b'*c'*d' by ring]
  refine (abs_add_le _ _).trans ?_
  have g : ∀ x y z : ℝ, |x+y+z| ≤ |x|+|y|+|z| :=
    fun x y z => (abs_add_le _ _).trans (add_le_add_left (abs_add_le x y) _)
  refine (add_le_add_left (g _ _ _) _).trans ?_
  simp only [abs_mul]
  rw [show 4*R^3*ε = R*R*R*ε+R*R*ε*R+R*ε*R*R+ε*R*R*R by ring]
  gcongr

lemma prod_bound (H : ℕ) {R a b c d : ℝ} (hr : 0 ≤ R)
    (ha : |a| ≤ R) (hb : |b| ≤ R) (hc : |c| ≤ R) (hd : |d| ≤ R) :
    |a*b*c*d-val H a*val H b*val H c*val H d| ≤ 4*R^3*(1/2^H) :=
  four hr ha hb hc ((bounds H b).1.trans hb) ((bounds H c).1.trans hc)
    ((bounds H d).1.trans hd) (bounds H a).2 (bounds H b).2 (bounds H c).2 (bounds H d).2

end Round

end CycleComparison.Diamond
end
