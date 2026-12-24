module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Analysis.DyadicSeries.Series

-- Reorganized for Lean 4.35.0. See NOTICE for sources and credits.

@[expose] public section

/-!
# The literal integer domain of MathOverflow 94143
For negative exponents we give a lower bound using the odd terms of the series
for sinh. The positive-exponent logarithmic bound is in MO94143.lean.
Source: https://mathoverflow.net/questions/94143
-/

noncomputable section
open Real Finset
namespace MO94143

def zterm (s : ℤ) (k : ℕ) : ℝ :=
  ∏ l ∈ Icc 1 k, (1 - (1 - (2 : ℝ)⁻¹ ^ l)^s)

def base (k : ℕ) : ℝ := ∏ l ∈ Icc 1 k, (1 - (2 : ℝ)⁻¹ ^ l)

lemma base_next (k : ℕ) : base (k+1) = base k * (1 - (2:ℝ)⁻¹ ^ (k+1)) := by
  exact Finset.prod_Icc_succ_top (by omega : 1 ≤ k+1) (fun l => 1 - (2:ℝ)⁻¹ ^ l)

lemma base_lower (k : ℕ) : 1/4 + (2:ℝ)⁻¹ ^ (k+1) ≤ base k := by
  induction k with
  | zero => norm_num [base]
  | succ k ih =>
    rw [base_next]
    by_cases hk : k = 0
    · subst k
      norm_num [base]
    have hu : (2:ℝ)⁻¹ ^ (k+1) ≤ 1/4 := by
      calc
        _ ≤ (2:ℝ)⁻¹ ^ 2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        _ = _ := by norm_num
    have hn : 0 ≤ (2:ℝ)⁻¹ ^ (k+1) := by positivity
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ 1 - (2:ℝ)⁻¹ ^ (k+1)))
    rw [pow_succ _ (k+1)]
    nlinarith [mul_nonneg hn (sub_nonneg.mpr hu)]

lemma base_four (k : ℕ) : 1/4 ≤ base k :=
  le_trans (le_add_of_nonneg_right (by positivity)) (base_lower k)

lemma term_factorial (m k : ℕ) : term m k ≤ (m:ℝ)^k / (k.factorial:ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hu : (2:ℝ)⁻¹ ^ (k+1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h₂ := one_add_mul_le_pow (show -2 ≤ -((2:ℝ)⁻¹ ^ (k+1)) by linarith) m
    have h : 1 - defect m (k+1) ≤ (m:ℝ)/((k:ℝ)+1) := by
      apply le_trans (b := (m:ℝ) * (2:ℝ)⁻¹ ^ (k+1))
      · unfold defect
        rw [sub_eq_add_neg 1 ((2:ℝ)⁻¹ ^ (k+1))]
        linarith
      rw [inv_pow, ← div_eq_mul_inv]
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact_mod_cast (Nat.lt_two_pow_self (n := k+1)).le
    rw [term_next]
    refine (mul_le_mul ih h (sub_nonneg.mpr (defect_unit m (k+1)).2) (by positivity)).trans_eq ?_
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
    rw [div_mul_div_comm, mul_comm (k.factorial:ℝ)]

lemma zterm_neg (m k : ℕ) :
    zterm (-(m:ℤ)) k = (-1:ℝ)^k * term m k / (base k)^m := by
  induction k with
  | zero => simp [zterm, base]
  | succ k ih =>
    have ht : zterm (-(m:ℤ)) (k+1) =
        zterm (-(m:ℤ)) k * (1 - (1 - (2:ℝ)⁻¹ ^ (k+1))^(-(m:ℤ))) :=
      Finset.prod_Icc_succ_top (by omega : 1 ≤ k+1)
        (fun l => 1 - (1 - (2:ℝ)⁻¹ ^ l)^(-(m:ℤ)))
    have hu : 0 < 1 - (2:ℝ)⁻¹ ^ (k+1) :=
      sub_pos.mpr (pow_lt_one₀ (by norm_num) (by norm_num) (by omega))
    have hb : 0 < base k := by linarith [base_four k]
    rw [ht, ih, zpow_neg, zpow_natCast, term_next, base_next, mul_pow, pow_succ (-1:ℝ)]
    unfold defect
    have aux (c : ℝ) (hc : 0 < c) : 1 - c⁻¹ = -(1-c)/c := by
      field_simp
      ring
    rw [aux _ (pow_pos hu m), div_mul_div_comm]
    ring

lemma ratio_bound (m k : ℕ) :
    term m k / base k ^ m ≤ (4:ℝ)^m * ((m:ℝ)^k / (k.factorial:ℝ)) := by
  have h : (1/4:ℝ)^m ≤ base k ^ m := pow_le_pow_left₀ (by norm_num) (base_four k) _
  refine (div_le_div_of_nonneg_left (term_unit m k).1 (by positivity) h).trans ?_
  rw [one_div, inv_pow, div_inv_eq_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left (term_factorial m k) (by positivity)

lemma ratio_nn (m k : ℕ) : 0 ≤ term m k / base k ^ m :=
  div_nonneg (term_unit m k).1 (pow_nonneg (by linarith [base_four k]) m)

theorem negative_exponents (m : ℕ) :
    Summable (zterm (-(m:ℤ))) ∧
    1 - 4^m * Real.sinh m ≤ ∑' k, zterm (-(m:ℤ)) k := by
  have hs : Summable (zterm (-(m:ℤ))) := by
    apply Summable.of_norm_bounded ((Real.summable_pow_div_factorial (m:ℝ)).mul_left ((4:ℝ)^m))
    intro k
    rw [Real.norm_eq_abs, zterm_neg, mul_div_assoc, abs_mul, abs_pow, abs_neg, abs_one,
      one_pow, one_mul, abs_of_nonneg (ratio_nn m k)]
    exact ratio_bound m k
  refine ⟨hs, ?_⟩
  have he : Summable (fun k : ℕ => zterm (-(m:ℤ)) (2*k)) :=
    hs.comp_injective (i := fun k => 2*k) (by intro a b h; dsimp at h; omega)
  have ho : Summable (fun k : ℕ => zterm (-(m:ℤ)) (2*k+1)) :=
    hs.comp_injective (i := fun k => 2*k+1) (by intro a b h; dsimp at h; omega)
  rw [← tsum_even_add_odd he ho]
  rw [sub_eq_add_neg]
  apply add_le_add
  · have hh (k : ℕ) : 0 ≤ zterm (-(m:ℤ)) (2*k) := by
      rw [zterm_neg, (even_two_mul k).neg_one_pow, one_mul]
      exact ratio_nn _ _
    simpa [zterm] using he.le_tsum 0 (fun k _ => hh k)
  · have h := ((Real.hasSum_sinh (m:ℝ)).mul_left ((4:ℝ)^m)).neg
    rw [← h.tsum_eq]
    apply h.summable.tsum_le_tsum _ ho
    intro k
    rw [zterm_neg, (odd_two_mul_add_one k).neg_one_pow, neg_one_mul, neg_div]
    exact neg_le_neg (ratio_bound m _)

theorem zero_exponent : Summable (zterm 0) ∧ ∑' k, zterm 0 k = 1 := by
  have h (k : ℕ) (hk : k ≠ 0) : zterm 0 k = 0 := by
    unfold zterm
    exact prod_eq_zero (show 1 ∈ Icc 1 k by simp; omega) (by simp)
  have h0 := hasSum_single 0 h
  exact ⟨h0.summable, by rw [h0.tsum_eq]; simp [zterm]⟩

/-- A single closed-form lower bound on the whole integer domain. -/
theorem all_integers (s : ℤ) :
    Summable (fun k : ℕ => ∏ l ∈ Finset.Icc 1 k, (1 - (1 - (2:ℝ)⁻¹ ^ l)^s)) ∧
    (if 0 < s then Real.log s / Real.log 2 + 1/2
     else 1 - 4^s.natAbs * Real.sinh s.natAbs) ≤
       ∑' k : ℕ, ∏ l ∈ Finset.Icc 1 k, (1 - (1 - (2:ℝ)⁻¹ ^ l)^s) := by
  split_ifs with h
  · have he : s = (s.natAbs:ℤ) := by omega
    have hm : 1 ≤ s.natAbs := by omega
    obtain ⟨hs,hb⟩ := mo94143 _ hm
    rw [he]
    simp only [zpow_natCast, Int.cast_natCast]
    exact ⟨hs,hb⟩
  · have he : s = -(s.natAbs:ℤ) := by omega
    have hx := negative_exponents s.natAbs
    rw [← he] at hx
    exact hx

end MO94143
