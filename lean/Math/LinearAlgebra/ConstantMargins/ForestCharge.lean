module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.LinearAlgebra.ConstantMargins.MatchingSlot
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.GCongr

@[expose] public section
/-!
# Fractional estimate for a weighted forest

Numerical ingredients for the forest choice and the subsequent reduction
to a row bound. The graph-to-prefix-rank correspondence is used on paper.
-/

namespace ForestCharge
open Finset
set_option autoImplicit false

theorem square_sum {I : Type*} (s : Finset I) (x : I → ℝ) (a : ℝ)
    (ha : 1 ≤ a) (hc : (s.card : ℝ) ≤ a ^ 2)
    (hs : ∑ i ∈ s, x i ≤ a) :
    ∑ i ∈ s, (2*x i - (x i)^2) ≤ 2*a-1 := by
  have ha0 : 0 < a := by linarith
  have nonneg : 0 ≤ 2 - 2/a := by
    rw [sub_nonneg, div_le_iff₀ ha0]
    linarith
  have aux (u : ℝ) : 2*u - u^2 ≤ (2-2/a)*u + (1/a)^2 := by
    rw [show 2/a = 2*(1/a) by ring]
    nlinarith only [sq_nonneg (u-1/a)]
  calc
    _ ≤ ∑ i ∈ s, ((2-2/a)*x i + (1/a)^2) :=
      sum_le_sum fun i _ => aux (x i)
    _ = (2-2/a)*(∑ i ∈ s, x i) + (s.card : ℝ)*(1/a)^2 := by
      rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
    _ ≤ (2-2/a)*a + a^2*(1/a)^2 :=
      add_le_add (mul_le_mul_of_nonneg_left hs nonneg)
        (mul_le_mul_of_nonneg_right hc (sq_nonneg _))
    _ = 2*a-1 := by field_simp; ring

theorem component {I : Type*} (s : Finset I) (x : I → ℝ) (a b : ℕ)
    (ha : 0 < a) (hc : s.card ≤ a*b)
    (hs : ∑ i ∈ s, x i ≤ (a : ℝ)) (ht : ∑ i ∈ s, x i ≤ (b : ℝ)) :
    ∑ i ∈ s, (2*x i - (x i)^2) ≤ (a : ℝ)+b-1 := by
  by_cases h : a=b
  · subst b
    rw [← two_mul]
    apply square_sum s x _ _ _ hs
    · exact_mod_cast (show 1 ≤ a from ha)
    · rw [sq]
      exact_mod_cast hc
  have h₁ : ∑ i ∈ s, (2*x i - (x i)^2) ≤ 2*∑ i ∈ s, x i := by
    rw [mul_sum]
    exact sum_le_sum fun i _ => sub_le_self _ (sq_nonneg _)
  rcases lt_or_gt_of_ne h with hlt | hgt
  · have hh : (a:ℝ)+1 ≤ b := by exact_mod_cast (Nat.succ_le_of_lt hlt)
    linarith only [h₁, hs, hh]
  · have hh : (b:ℝ)+1 ≤ a := by exact_mod_cast (Nat.succ_le_of_lt hgt)
    linarith only [h₁, ht, hh]

theorem abel_bound (w z : ℕ → ℝ) (hw : Antitone w)
    (n : ℕ) (hp : ∀ t ≤ n, 0 ≤ ∑ i ∈ range t, z i) :
    w n * (∑ i ∈ range n, z i) ≤ ∑ i ∈ range n, w i * z i := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ ≤ w n * (∑ i ∈ range (n+1), z i) :=
        mul_le_mul_of_nonneg_right (hw (Nat.le_succ n)) (hp _ le_rfl)
      _ ≤ ∑ i ∈ range (n+1), w i * z i := by
        rw [sum_range_succ, sum_range_succ, mul_add]
        exact add_le_add_left (ih fun t ht => hp t (Nat.le_succ_of_le ht)) _

theorem prefix_gain (w selected y : ℕ → ℝ) (hw : Antitone w) (n : ℕ)
    (hw₀ : 0 ≤ w n) (hp : ∀ t ≤ n,
      (∑ i ∈ range t, y i) ≤ ∑ i ∈ range t, selected i) :
    (∑ i ∈ range n, w i*y i) ≤ ∑ i ∈ range n, w i*selected i := by
  have ha (t) (ht : t ≤ n) : 0 ≤ ∑ i ∈ range t, (selected i-y i) := by
    rw [sum_sub_distrib]
    exact sub_nonneg.mpr (hp t ht)
  have h := (mul_nonneg hw₀ (ha n le_rfl)).trans
    (abel_bound w (fun i => selected i-y i) hw n ha)
  simp only [mul_sub, sum_sub_distrib] at h
  exact sub_nonneg.mp h

theorem residual (w selected x : ℕ → ℝ) (hw : Antitone w) (n : ℕ)
    (hw₀ : 0 ≤ w n) (hp : ∀ t ≤ n,
      (∑ i ∈ range t, (2*x i - (x i)^2)) ≤ ∑ i ∈ range t, selected i) :
    (∑ i ∈ range n, w i*(1-selected i)) ≤
      ∑ i ∈ range n, w i*(1-x i)^2 := by
  have h := prefix_gain w selected (fun i => 2*x i - (x i)^2) hw n hw₀ hp
  have he (i : ℕ) : (1-x i)^2 = 1-(2*x i - (x i)^2) := by ring
  simp only [he, mul_sub, mul_one, sum_sub_distrib]
  simp only [mul_sub, sum_sub_distrib] at h
  exact sub_le_sub_left h _

theorem four_rows (L u : ℝ) (A B : Fin 4 → ℝ)
    (h : ∀ r, L ≤ u + A r + ((∑ i, B i)-B r)) :
    4*L ≤ ∑ i, (u + A i + 3*B i) := by
  have aux := Finset.sum_le_sum (s := Finset.univ) (fun r _ => h r)
  simp only [sum_add_distrib, sum_sub_distrib, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, ← mul_sum] at aux ⊢
  linarith only [aux]

theorem curvature (r m t l : ℝ) (hm : r ≤ m) (ht : 0 < t) (hl : l ≤ 7/10) :
    0 < -3*r + (15-18*l)*t + m^2 / t := by
  apply pos_of_mul_pos_left _ ht.le
  rw [add_mul, div_mul_cancel₀ _ ht.ne']
  have hr := mul_le_mul_of_nonneg_right hm ht.le
  have hh := mul_le_mul_of_nonneg_right hl (sq_nonneg t)
  nlinarith only [sq_nonneg (m-3*t/2), sq_pos_of_pos ht, hr, hh]

end ForestCharge
