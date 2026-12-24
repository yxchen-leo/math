module

public import Mathlib

/-!
# The diagonal comparison and the rank-one calculation

The diagonal comparison uses the same quantifiers as the formulation of
MO 431996 by Genbox on Left to Solve. It is separate from the proof for
general positive semidefinite matrices. The rank-one calculation concerns
the exact scalar inequality obtained in Section 5 of the paper.
-/

@[expose] public section

namespace TraceExamples

theorem diagonal (n : ℕ) (a b c : Fin n → ℝ) (s : ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hc : ∀ i, 0 ≤ c i)
    (hab : ∀ i, a i + b i = 1) (hs : 0 < s) (hs' : s < 1) :
    ∑ i, (c i * a i * c i) ^ (1 + s) * b i ≤
      ∑ i, (c i * b i * c i) ^ s * (c i * a i * c i) := by
  apply Finset.sum_le_sum
  intro i _
  have ai : a i ≤ 1 := by linarith [hb i, hab i]
  have bi : b i ≤ 1 := by linarith [ha i, hab i]
  have hi := mul_nonneg (mul_nonneg (hc i) (ha i)) (hc i)
  have bound : (c i * a i * c i) ^ s * b i ≤ (c i * b i * c i) ^ s := by
    have left : c i * a i * c i ≤ c i * c i := by
      calc
        _ ≤ c i * 1 * c i := by gcongr <;> exact hc i
        _ = _ := by rw [mul_one]
    calc
      _ ≤ (c i * c i) ^ s * (b i) ^ s :=
        mul_le_mul (Real.rpow_le_rpow hi left hs.le)
          (Real.self_le_rpow_of_le_one (hb i) bi hs'.le) (hb i)
          (Real.rpow_nonneg (mul_self_nonneg _) _)
      _ = _ := by
        rw [← Real.mul_rpow (mul_self_nonneg _) (hb i)]
        congr 1
        ring
  rw [Real.rpow_add_of_nonneg hi (by norm_num : (0:ℝ) ≤ 1) hs.le,
    Real.rpow_one, mul_assoc, mul_comm ((c i * b i * c i) ^ s)]
  exact mul_le_mul_of_nonneg_left bound hi

theorem rank_one (p q : ℝ) (hp : 0 < p) (hq : 0 ≤ q) (hle : q ≤ p) :
    let r := p^2 + q^2
    let d := 2*p*q
    let M := r + d
    let lhs := r*q^2 + r*d^2*(r^2-d^2)/(12*M^3)
    lhs ≤ d^2/2 ∧ (lhs = d^2/2 ↔ q = 0 ∨ q = p) := by
  let r := p^2 + q^2
  let d := 2*p*q
  let M := r+d
  let g := p^2-q^2
  have hr : 0 < r := by dsimp [r]; positivity
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hM : 0 < M := add_pos_of_pos_of_nonneg hr hd
  have hg : 0 ≤ g := sub_nonneg.mpr (by gcongr)
  have hrM : r ≤ M := le_add_of_nonneg_right hd
  have hpM : p^2 ≤ M := le_trans (le_add_of_nonneg_right (sq_nonneg q)) hrM
  have hgM : g ≤ M := by dsimp [g]; linarith [sq_nonneg q]
  have hprod : p^2*r*g ≤ M^3 := by
    rw [show M^3 = M*M*M by ring]
    gcongr
  have hk : 0 < 3*M^3-p^2*r*g := by linarith [pow_pos hM 3]
  have diff :
      d^2/2 - (r*q^2 + r*d^2*(r^2-d^2)/(12*M^3)) =
      q^2*g*(3*M^3-p^2*r*g)/(3*M^3) := by
    field_simp
    dsimp [r,d,g]
    ring
  change r*q^2 + r*d^2*(r^2-d^2)/(12*M^3) ≤ d^2/2 ∧
    (r*q^2 + r*d^2*(r^2-d^2)/(12*M^3) = d^2/2 ↔ q = 0 ∨ q = p)
  refine ⟨sub_nonneg.mp (diff.symm ▸ (by positivity : 0 ≤ q^2*g*(3*M^3-p^2*r*g)/(3*M^3))), ?_⟩
  constructor
  · intro h
    by_cases hz : q = 0
    · exact Or.inl hz
    right
    by_contra hn
    have hy : 0 < g := sub_pos.mpr (by gcongr; exact lt_of_le_of_ne hle hn)
    have ht : 0 < q^2*g*(3*M^3-p^2*r*g)/(3*M^3) := by positivity
    rw [← diff, h, sub_self] at ht
    exact lt_irrefl _ ht
  · intro h
    apply (sub_eq_zero.mp _).symm
    rw [diff]
    rcases h with h|h
    · simp [h]
    · have h0 : g = 0 := by simp [g,h]
      simp [h0]

end TraceExamples
