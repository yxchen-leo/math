module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.NumberTheory.OEISA279609.Reverse

@[expose] public section

/-!
# Proposition 5. Large negative values on colossally abundant numbers

Let a be the exponent of the Nicolas–Landau oscillation and choose
a < t < β < 1/2. The concave majorant K log(s + s^(1-t)) absorbs
both the harmonic error and log(s)/s^β. Its own excess above K log s
is too small to dominate the excursions at the least common multiples.
-/

namespace A279609Converse
open Real Filter Set Robin1984 OMA.S_oeis_a279609
open ArithmeticFunction (sigma)

private theorem power_shift {s t K : ℝ} (hs : 1 ≤ s) (ht : 0 < t) (hK : 1 ≤ K) :
    K * log s + (1/2) / s^t ≤ K * log (s + s^(1-t)) ∧
    K * log (s + s^(1-t)) ≤ K * log s + K / s^t := by
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have hp : s^(1-t) ≤ s := by
    simpa using Real.rpow_le_rpow_of_exponent_le hs (show 1-t ≤ 1 by linarith)
  have h := shift_bounds (s := s) (b := s^(1-t)/2) (by positivity) (by linarith) hK
  rw [show 2 * (s^(1-t)/2) = s^(1-t) by ring,
    show s^(1-t)/2/s = (1/2)/s^t by rw [Real.rpow_sub hs0, Real.rpow_one]; field_simp,
    show K * s^(1-t)/s = K/s^t by rw [Real.rpow_sub hs0, Real.rpow_one]; field_simp] at h
  exact h

private theorem small_errors {t β : ℝ} (ht : t < β) (hb : β < 1/2) :
    ∀ᶠ s : ℝ in atTop, 24/s + log s / s^β ≤ (1/2) / s^t := by
  have hpow := (tendsto_rpow_atTop (show 0 < 1-t by linarith)).eventually
    (eventually_ge_atTop 96)
  have hlog := (isLittleO_log_rpow_atTop (sub_pos.mpr ht)).bound
    (show (0 : ℝ) < 1/4 by norm_num)
  filter_upwards [eventually_ge_atTop (1 : ℝ), hpow, hlog] with s hs hp hl
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have ht0 := Real.rpow_pos_of_pos hs0 t
  have hb0 := Real.rpow_pos_of_pos hs0 β
  change 96 ≤ s^(1-t) at hp
  rw [Real.rpow_sub hs0, Real.rpow_one, le_div_iff₀ ht0] at hp
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (log_nonneg hs),
    abs_of_pos (Real.rpow_pos_of_pos hs0 (β-t)), Real.rpow_sub hs0] at hl
  have h₁ : 24/s ≤ (1/4) / s^t := by
    rw [div_le_div_iff₀ hs0 ht0]
    linarith only [hp]
  have h₂ : log s / s^β ≤ (1/4) / s^t := by
    rw [div_le_div_iff₀ hb0 ht0]
    rw [← mul_div_assoc, le_div_iff₀ ht0] at hl
    exact hl
  exact (add_le_add h₁ h₂).trans_eq (by ring)

/-- The scale change from a real frontier to the height of its lcm. -/
private theorem lcm_height :
    ∀ᶠ x : ℝ in atTop, x/8 ≤ log (Nat.lcmUpto ⌊x⌋₊ : ℝ) := by
  filter_upwards [eventually_ge_atTop (2 : ℝ),
    tendsto_nat_floor_atTop.eventually eventually_log_two_div_two_mul_le_chebyshevTheta_nat]
    with x hx hθ
  rw [← Chebyshev.psi_eq_log_lcmUpto]
  apply le_trans _ (hθ.trans (Chebyshev.theta_le_psi _))
  have hp : (0 : ℝ) ≤ ⌊x⌋₊ := by positivity
  nlinarith only [hx, Nat.lt_floor_add_one x,
    mul_le_mul_of_nonneg_right (show (1:ℝ)/2 ≤ log 2 by linarith [log_two_gt_d9]) hp]

/-- An eventual O(s^(-t)) upper error is impossible for t above the
oscillation exponent a, where s denotes log n. -/
private theorem exclude_upper {a t K : ℝ} (hat : a < t) (ht : 0 < t) (hK : 0 < K)
    (hΩ : Robin1984.AtTopOmegaPlus lcmRobinLogMarginFloor (fun x : ℝ => x^(-a)))
    (upper : ∀ᶠ n : ℕ in atTop,
      abundancy n ≤ robinBoundRatio n + K / (log n)^t) : False := by
  obtain ⟨c, hc, hlarge⟩ := hΩ
  obtain ⟨N, hN⟩ := eventually_atTop.mp upper
  have hratio := (tendsto_rpow_atTop (sub_pos.mpr hat)).eventually
    (eventually_gt_atTop (K * 8^t / c))
  obtain ⟨X, hX⟩ := eventually_atTop.mp (lcm_height.and hratio)
  obtain ⟨x, hx, hmargin⟩ := hlarge (max X (max 5041 (N : ℝ)))
  obtain ⟨hxX, hxcut, hxN⟩ := show X ≤ x ∧ 5041 ≤ x ∧ (N : ℝ) ≤ x by
    simpa only [max_le_iff] using hx
  have hx0 : 0 < x := by linarith
  let P := ⌊x⌋₊
  let n := Nat.lcmUpto P
  have hP : 5041 ≤ P := (Nat.le_floor_iff hx0.le).2 hxcut
  have hNP : N ≤ P := (Nat.le_floor_iff hx0.le).2 hxN
  have hPn : P ≤ n := frontier_le_lcmUpto (by omega : 1 ≤ P)
  obtain ⟨hs, hbig⟩ := hX x hxX
  change K * 8^t / c < x^(t-a) at hbig
  rw [Real.rpow_sub hx0, div_lt_div_iff₀ hc (Real.rpow_pos_of_pos hx0 a)] at hbig
  change c * x^(-a) ≤ lcmRobinLogMargin P at hmargin
  have hm := lcmRobinLogMargin_le_abundancy_sub_robinBoundRatio
    (P := P) (by change 5040 < n; omega) (le_trans (by positivity) hmargin)
  have hupper := hN n (hNP.trans hPn)
  have hsmall : K / (log n)^t < c * x^(-a) := calc
    _ ≤ K / (x/8)^t := div_le_div_of_nonneg_left hK.le (by positivity)
      (Real.rpow_le_rpow (by positivity) hs ht.le)
    _ = K * 8^t / x^t := by
      rw [Real.div_rpow hx0.le (by norm_num), div_div_eq_mul_div]
    _ < _ := by
      rw [Real.rpow_neg hx0.le, ← div_eq_mul_inv,
        div_lt_div_iff₀ (Real.rpow_pos_of_pos hx0 t) (Real.rpow_pos_of_pos hx0 a)]
      linarith only [hbig]
  exact (not_lt_of_ge (hmargin.trans hm)) ((sub_le_iff_le_add'.mpr hupper).trans_lt hsmall)

/-- Proposition 5 with the original strict inequality and exponent range.
The two intermediate exponents allow us to take b = 1. -/
theorem proposition5 (hNotRH : ¬ RiemannHypothesis) :
    ∃ b β : ℝ, 0 < b ∧ 0 < β ∧ β < 1/2 ∧
      Set.Infinite {n : ℕ | IsCA n ∧
        D n < -b * (n : ℝ) * log (log n) / (log n)^β} := by
  obtain ⟨a, ha, haHalf, hΩ⟩ := lcm_omega hNotRH
  obtain ⟨t, hat, htHalf⟩ := exists_between haHalf
  obtain ⟨β, htβ, hβ⟩ := exists_between htHalf
  have ht := ha.trans hat
  refine ⟨1, β, one_pos, ht.trans htβ, hβ, Set.infinite_of_not_bddAbove ?_⟩
  rintro ⟨N, hN⟩
  let K := exp eulerMascheroniConstant
  have hK : 1 ≤ K := Real.one_le_exp
    (by linarith [one_half_lt_eulerMascheroniConstant])
  have hK0 : 0 < K := exp_pos _
  let f (s : ℝ) := s + s^(1-t)
  have hc : ConcaveOn ℝ (Ioi 0) f :=
    (concaveOn_id (convex_Ioi _)).add
      ((Real.concaveOn_rpow (by linarith : 0 ≤ 1-t) (by linarith)).subset
        Ioi_subset_Ici_self (convex_Ioi _))
  have hq := concave_log_height hc (fun s hs => by unfold f; positivity) hK0.le
  have height : Tendsto (fun n : ℕ => log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlarge := height.eventually (eventually_ge_atTop 1)
  have hca : ∀ᶠ n : ℕ in atTop, IsCA n →
      (sigma 1 n : ℝ) / n ≤ K * log (f (log n)) := by
    filter_upwards [eventually_gt_atTop N, eventually_ge_atTop (20 : ℕ),
      hlarge, height.eventually (small_errors htβ hβ)] with n hn h20 hs herr hca
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hd : -(1:ℝ) * n * log (log n) / (log n)^β ≤ D n :=
      le_of_not_gt (fun h => hn.not_ge (hN (a := n) ⟨hca, h⟩))
    unfold D at hd
    have hu := lagarias n h20
    calc
      _ ≤ (K * n * log (log n) + 24 * n / log n +
          n * log (log n) / (log n)^β) / n := by
            apply div_le_div_of_nonneg_right _ hn0.le
            unfold K
            rw [neg_one_mul, neg_mul, neg_div] at hd
            linarith only [hd, hu]
      _ = K * log (log n) + (24 / log n + log (log n) / (log n)^β) := by
            rw [div_eq_iff hn0.ne']
            ring
      _ ≤ K * log (log n) + (1/2) / (log n)^t := add_le_add_right herr _
      _ ≤ _ := (power_shift hs ht hK).1
  apply exclude_upper hat ht hK0 hΩ
  filter_upwards [hlarge, transfer_concave maximizers hq hca] with n hs hn
  exact hn.trans (power_shift hs ht hK).2

end A279609Converse

#check A279609Converse.proposition5
#print axioms A279609Converse.proposition5
