module

public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
/-!
# A one-slot capacity inequality

The conditional inequality used for a matching pair, including zero coefficients.
The stable-polynomial contraction is from Left to Solve MO198423, notes 2386522
and 2502968. This proof gives a finite test point plus a perturbation argument.
It does not prove real stability or the matrix conjecture.
-/

set_option autoImplicit false
noncomputable section
namespace MatchingSlot

theorem slotRayleigh (A B C D x y : ℝ) (h : A * D ≤ B * C) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    4 * (A * (D * x * y)) ≤ 4 * (B * x) * (C * y) := by
  linarith only [mul_le_mul_of_nonneg_right h (mul_nonneg hx hy)]

theorem slotYoung (p q U V : ℝ) (hp : 0 < p) (hq : 0 < q) (hpq : p + q = 1) :
    (U + V)^2 ≤ U^2 / p + V^2 / q := by
  have h : U^2 / p + V^2 / q - (U + V)^2 =
      (q*U - p*V)^2 / (p*q) := by
    field_simp
    linear_combination -(U^2*q + V^2*p) * hpq
  exact sub_nonneg.mp (h.symm ▸ div_nonneg (sq_nonneg _) (mul_pos hp hq).le)

theorem witness (p q A B C D : ℝ) (hp : 0 < p) (hq : 0 < q) (hpq : p + q = 1)
    (ha : 0 < A) (hb : 0 < B) (hc : 0 < C) (h : A * D ≤ B * C) :
    ∃ x y : ℝ, 0 < x ∧ 0 < y ∧
      A + B * x + C * y + D * x * y ≤ (B / p + C / q) * (x ^ p * y ^ q) := by
  let t := A / (p*q)
  let u := B / p^2
  let v := C / q^2
  have ht : 0 < t := by unfold t; positivity
  have hu : 0 < u := by unfold u; positivity
  have hv : 0 < v := by unfold v; positivity
  refine ⟨t/u, t/v, div_pos ht hu, div_pos ht hv, ?_⟩
  have hxy : D * (t / u) * (t / v) ≤ A := by
    unfold t u v
    field_simp
    simpa only [mul_comm D A] using h
  have ham := Real.geom_mean_le_arith_mean2_weighted hp.le hq.le hu.le hv.le hpq
  have htt : A + B * (t/u) + C * (t/v) + A = t := by
    calc
      _ = (p+q)^2 * t := by unfold t u v; field_simp; ring
      _ = t := by rw [hpq]; ring
  calc
    _ ≤ t := by linarith only [hxy, htt]
    _ = (u^p * v^q) * ((t/u)^p * (t/v)^q) := by
        rw [Real.div_rpow ht.le hu.le, Real.div_rpow ht.le hv.le]
        have hh : t^p * t^q = t := by rw [← Real.rpow_add ht, hpq, Real.rpow_one]
        have hx : 0 < u^p := Real.rpow_pos_of_pos hu _
        have hy : 0 < v^q := Real.rpow_pos_of_pos hv _
        field_simp
        exact hh.symm
    _ ≤ (B / p + C / q) * ((t/u)^p * (t/v)^q) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact ham.trans_eq (by unfold u v; field_simp)

theorem contract (p q A B C D L : ℝ) (hp : 0 < p) (hq : 0 < q) (hpq : p + q = 1)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C) (hd : 0 ≤ D) (h : A * D ≤ B * C)
    (bound : ∀ x y : ℝ, 0 < x → 0 < y →
      L * (x ^ p * y ^ q) ≤ A + B*x + C*y + D*x*y) :
    L ≤ B/p + C/q := by
  by_contra! hlt
  let e := (L - (B/p + C/q)) * p * q / 2
  have he : 0 < e := by
    unfold e
    exact div_pos (mul_pos (mul_pos (sub_pos.mpr hlt) hp) hq) (by norm_num)
  let a := A + e^2 / (1 + D)
  have ha' : 0 < a := add_pos_of_nonneg_of_pos ha (by positivity)
  have haa : A ≤ a := le_add_of_nonneg_right (by positivity)
  have h' : a * D ≤ (B + e) * (C + e) := by
    have aux : e^2 / (1 + D) * D ≤ e^2 := by
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ (by positivity : (0:ℝ) < 1 + D)).2
      nlinarith only [sq_nonneg e]
    unfold a
    nlinarith only [h, aux, mul_nonneg hb he.le, mul_nonneg hc he.le]
  obtain ⟨x, y, hx, hy, hw⟩ := witness p q a (B+e) (C+e) D hp hq hpq ha'
    (add_pos_of_nonneg_of_pos hb he) (add_pos_of_nonneg_of_pos hc he) h'
  have hj : L ≤ (B+e)/p + (C+e)/q := by
    apply le_of_mul_le_mul_right _ (show 0 < x^p * y^q by positivity)
    apply (bound x y hx hy).trans
    apply le_trans _ hw
    nlinarith only [haa, mul_pos he hx, mul_pos he hy]
  have hi : (B+e)/p + (C+e)/q = (L + (B/p+C/q))/2 := by
    rw [add_div, add_div C e q]
    have hsum : e / p + e / q = (L - (B/p + C/q))/2 := by
      calc
        _ = (L - (B/p + C/q))/2 * (p+q) := by unfold e; field_simp; ring
        _ = _ := by rw [hpq, mul_one]
    linarith only [hsum]
  linarith only [hlt, hj, hi]

end MatchingSlot
