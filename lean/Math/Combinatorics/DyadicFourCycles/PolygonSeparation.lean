module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Combinatorics.DyadicFourCycles.PolygonCompare
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval

/-!
# Excluding a tie between the two placements

The conjugate below sends the first sine to a negative number and the
other sine to a number at most one. Thus a positive rational multiple
of the first sine plus the second sine cannot be one.
-/

@[expose] public section
noncomputable section
open scoped CycleComparison.Numerals
open Polynomial
namespace CycleComparison.Polygon
set_option autoImplicit false

variable {m r : ℕ}

private theorem exponent (hm : 4 ≤ m) :
    ∃ a : ℕ, a % 4 = 3 ∧ a < 2*m ∧ a.Coprime (4*m) := by
  obtain ⟨a,ha,hl,h⟩ : ∃ a : ℕ, a % 4 = 3 ∧ a < 2*m ∧
      (a = 2*m-1 ∨ (a ≤ m ∧ (m-a = 2 ∨ m-a = 4))) := by
    by_cases h : m % 2 = 0
    · exact ⟨2*m-1, by omega⟩
    by_cases h' : m % 4 = 1
    · exact ⟨m-2, by omega⟩
    · exact ⟨m-4, by omega⟩
  have h2 : a.Coprime 2 := Nat.coprime_two_right.mpr ⟨a/2,by omega⟩
  have h4 : a.Coprime 4 := (Nat.coprime_mul_iff_right.mpr
    (show a.Coprime 2 ∧ a.Coprime 2 from ⟨h2,h2⟩))
  refine ⟨a,ha,hl,Nat.coprime_mul_iff_right.mpr ⟨h4,?_⟩⟩
  rcases h with h|⟨h,h'⟩
  · have h1 : a.Coprime (2*m-a) := by rw [show 2*m-a = 1 by omega]; simp
    exact (Nat.coprime_mul_iff_right.mp ((Nat.coprime_sub_self_right hl.le).mp h1)).2
  · apply (Nat.coprime_sub_self_right h).mp
    rcases h' with h'|h' <;> rw [h'] <;> assumption

private theorem transfer {n : ℕ} (hn : 0 < n) {z : ℂ} (hz : IsPrimitiveRoot z n)
    {a : ℕ} (ha : a.Coprime n) (p : ℚ[X]) (hp : aeval z p = 0) :
    aeval (z^a) p = 0 := by
  let _ : NeZero n := ⟨hn.ne'⟩
  have hir := cyclotomic.irreducible_rat hn
  obtain ⟨f,hf⟩ := minpoly.dvd ℚ z hp
  rw [hf, ← hz.minpoly_eq_cyclotomic_of_irreducible hir,
    (hz.pow_of_coprime a ha).minpoly_eq_cyclotomic_of_irreducible hir,
    map_mul, minpoly.aeval, zero_mul]

open Complex in
private theorem sin_difference {t : ℝ} {j : ℕ} (hj : j ≤ m) :
    let z := Complex.exp (t * I)
    z^(m-j) - z^(m+j) = z^m * (-2 * I) * (Real.sin (j*t) : ℂ) := by
  dsimp only
  rw [← exp_nat_mul, ← exp_nat_mul, ← exp_nat_mul, Nat.cast_sub hj, Nat.cast_add,
    sub_mul, add_mul, exp_sub, exp_add, div_eq_mul_inv, ← exp_neg]
  simp only [← mul_assoc, ← neg_mul, exp_mul_I, ofReal_sin, ofReal_mul,
    ofReal_natCast]
  simp only [neg_mul,cos_neg,sin_neg]
  ring

open Complex in
private theorem points {a : ℕ} (hm : 4 ≤ m) (ha : a % 4 = 3) :
    let x := Real.pi/(2*m)
    let z := Complex.exp (x * I)
    IsPrimitiveRoot z (4*m) ∧ z^m = I ∧ (z^a)^m = -I := by
  have hp : (m:ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  let x := Real.pi/(2*m)
  let z := Complex.exp (x * I)
  have h : z^m = I := by
    unfold z x
    refine Eq.trans ?_ exp_pi_div_two_mul_I
    rw [← exp_nat_mul]
    congr 1
    push_cast
    field_simp
  refine ⟨?_,h,?_⟩
  · convert isPrimitiveRoot_exp (4*m) (by omega) using 2
    push_cast
    field_simp
    ring
  · change (z^a)^m = -I
    rw [← pow_mul, Nat.mul_comm, pow_mul, h]
    nth_rw 1 [show a = 4*(a/4)+3 by omega]
    rw [pow_add, pow_mul, I_pow_four, one_pow, one_mul, pow_succ, I_sq]
    ring

private def relation (m r : ℕ) (q : ℚ) : ℚ[X] :=
  C q * (X^(m-1) - X^(m+1)) + (X^(m-r) - X^(m+r)) - 2

open Complex in
private theorem eval_relation (hm : 1 ≤ m) (hr : r ≤ m) (q : ℚ) (t : ℝ) :
    let z := Complex.exp (t * I)
    aeval z (relation m r q) =
      z^m * (-2 * I) * ↑((q:ℝ) * Real.sin t + Real.sin (r*t)) - 2 := by
  dsimp only [relation]
  simp only [map_sub, map_add, map_mul, map_pow, aeval_X, aeval_C, map_ofNat,
    eq_ratCast, ofReal_add, ofReal_mul, ofReal_ratCast]
  rw [sin_difference (t := t) hm, sin_difference (t := t) hr]
  simp only [Nat.cast_one, one_mul]
  ring

open Complex in
private theorem transformed (hm : 4 ≤ m) (hr : r ≤ m) (q : ℚ)
    (he : (q:ℝ) * Real.sin (Real.pi/(2*m)) + Real.sin (r*(Real.pi/(2*m))) = 1) :
    ∃ t : ℝ, 0 < t ∧ t < Real.pi ∧ (q:ℝ) * Real.sin t + Real.sin (r*t) = -1 := by
  obtain ⟨a,ha,hlt,hcop⟩ := exponent hm
  obtain ⟨hz,hzm,hw⟩ := points hm ha
  let x := Real.pi/(2*m)
  let z := Complex.exp (x * I)
  have h₁ : 1 ≤ m := by omega
  have heval : aeval z (relation m r q) = 0 := by
    rw [eval_relation h₁ hr q x]
    dsimp only [x]
    rw [he,hzm,ofReal_one]
    linear_combination (-2) * I_sq
  have h := transfer (by omega) hz hcop _ heval
  have hw' : z^a = Complex.exp (↑(a*x : ℝ) * I) := by
    unfold z
    rw [← exp_nat_mul, ofReal_mul, ofReal_natCast, mul_assoc]
  have hm' : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have ha' : (0:ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  have ha2 : (a:ℝ) < 2*m := by exact_mod_cast hlt
  refine ⟨a*x, by unfold x; positivity,?_,?_⟩
  · unfold x
    rw [← mul_div_assoc,div_lt_iff₀ (by positivity : (0:ℝ) < 2*m)]
    nlinarith only [mul_lt_mul_of_pos_right ha2 Real.pi_pos]
  · change aeval (z^a) (relation m r q) = 0 at h
    rw [hw', eval_relation h₁ hr q (a*x), ← hw', hw] at h
    rw [show -I * (-2 * I) = -2 by linear_combination 2 * I_sq] at h
    apply Complex.ofReal_injective
    rw [ofReal_neg, ofReal_one]
    linear_combination (-1/2:ℂ) * h

/-- The polygon coefficient is irrational as soon as m ≥ 4 and r < m. -/
theorem coefficient_ne_rat (hm : 4 ≤ m) (hr : r < m) (q : ℚ) :
    coefficient m r ≠ (q:ℝ) := by
  let x := Real.pi/(2*m)
  have hm' : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hr' : (r:ℝ) < m := by exact_mod_cast hr
  have hx : 0 < x := by unfold x; positivity
  have hx' : x < Real.pi := by
    have h : (4:ℝ) ≤ m := by exact_mod_cast hm
    apply (div_lt_iff₀ (by positivity : (0:ℝ) < 2*m)).2
    nlinarith only [Real.pi_pos, mul_le_mul_of_nonneg_left h Real.pi_pos.le]
  have hs := Real.sin_pos_of_pos_of_lt_pi hx hx'
  have hlt : (r:ℝ)*x < Real.pi/2 := by
    unfold x
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity : (0:ℝ) < 2*m)]
    nlinarith only [mul_lt_mul_of_pos_right hr' Real.pi_pos]
  have he := Real.sin_lt_sin_of_lt_of_le_pi_div_two
    ((neg_nonpos.mpr (by positivity : 0 ≤ Real.pi/2)).trans (by positivity)) le_rfl hlt
  rw [Real.sin_pi_div_two] at he
  intro h
  rw [coefficient, mul_div_assoc] at h
  have hq : (0:ℝ) < q := h ▸ div_pos (sub_pos.mpr he) hs
  have hh := (div_eq_iff hs.ne').mp h
  obtain ⟨t,ht,ht',heq⟩ := transformed hm hr.le q (by
    change (q:ℝ) * Real.sin x + Real.sin (r*x) = 1
    dsimp only [x] at *
    linarith only [hh])
  have hp := mul_pos hq (Real.sin_pos_of_pos_of_lt_pi ht ht')
  linarith only [hp,Real.neg_one_le_sin (r*t),heq]

end CycleComparison.Polygon
