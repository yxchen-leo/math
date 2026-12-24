module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.NumberTheory.OEISA279609.ReverseCore

@[expose] public section

/-!
# A concave majorant for the CA endpoint errors

For large s one can sandwich K log(s+2b) between K log(s)+b/s and
K log(s)+2Kb/s. This avoids differentiating the oscillatory comparison
function in the quantitative version of the paper's argument.
-/
namespace A279609Converse

open Real Filter OMA.S_oeis_a279609
open ArithmeticFunction (sigma)

noncomputable section

theorem shift_bounds {s K b : ℝ} (hb : 0 < b) (hs : 2*b ≤ s) (hK : 1 ≤ K) :
    K * log s + b/s ≤ K * log (s + 2*b) ∧
    K * log (s + 2*b) ≤ K * log s + (K*(2*b))/s := by
  have hs' : 0 < s := by linarith
  have hx : 0 < s + 2*b := by positivity
  have hy : 0 < (s+2*b)/s := by positivity
  have hlow := one_sub_inv_le_log_of_pos hy
  have hhi := log_le_sub_one_of_pos hy
  rw [log_div hx.ne' hs'.ne', inv_div] at hlow
  rw [log_div hx.ne' hs'.ne'] at hhi
  have hstep : b/s ≤ 1 - s/(s+2*b) := by
    rw [le_sub_iff_add_le]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left hs hb.le]
  have hstep' : (s+2*b)/s-1 = 2*b/s := by field_simp; ring
  rw [hstep'] at hhi
  have hpos : 0 ≤ K := by linarith
  constructor
  · have h₁ := mul_le_mul_of_nonneg_left (hstep.trans hlow) hpos
    have h₂ := mul_le_mul_of_nonneg_right hK (show 0 ≤ b/s by positivity)
    linarith
  · rw [mul_div_assoc]
    linarith [mul_le_mul_of_nonneg_left hhi hpos]

theorem ca_bound (hB : LagariasBound) {A : ℝ} (hA : 0 ≤ A) {n : ℕ}
    (hn : 20 ≤ n) (hD : -A ≤ D n) :
    (sigma 1 n : ℝ) / n ≤ exp eulerMascheroniConstant * log (log n) + (24+A) / log n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog : 0 < log n := log_pos (by exact_mod_cast (by omega : 1 < n))
  have hln : log n ≤ (n : ℝ) := by linarith [log_le_sub_one_of_pos hn']
  have hadd := div_le_div_of_nonneg_left hA hlog hln
  have upper := hB n hn
  unfold D at hD
  calc
    _ ≤ (exp eulerMascheroniConstant * (n : ℝ) * log (log n) +
        24 * (n : ℝ) / log n + A) / n := by
          apply div_le_div_of_nonneg_right _ hn'.le
          linarith only [hD, upper]
    _ = exp eulerMascheroniConstant * log (log n) + 24 / log n + A / n := by
          field_simp
    _ ≤ _ := by rw [add_div 24 A]; linarith

/-- A lower bound on the Lagarias difference just at CA numbers forces
a uniform asymptotic upper bound for abundancy at all integers. -/
theorem uniform_upper (hmax : HaveMax) (hB : LagariasBound) (hD : BoundedBelow) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, (sigma 1 n : ℝ) / n ≤
      exp eulerMascheroniConstant * log (log n) + C / log n := by
  obtain ⟨L,hL⟩ := hD
  let b : ℝ := 24 + |L|
  let K := exp eulerMascheroniConstant
  have hb : 0 < b := by unfold b; positivity
  have hK : 1 ≤ K := by
    unfold K
    rw [← exp_zero]
    exact exp_le_exp.mpr (by linarith [one_half_lt_eulerMascheroniConstant])
  have hK' : 0 < K := exp_pos _
  have large : ∀ᶠ n : ℕ in atTop, 2*b ≤ log n :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (2*b))
  have hca : ∀ᶠ n : ℕ in atTop, IsCA n →
      (sigma 1 n : ℝ) / n ≤ K * log (log n + 2*b) := by
    filter_upwards [large, eventually_ge_atTop (20 : ℕ)] with n hn hn' hca
    have hbound := ca_bound hB (abs_nonneg L) hn' ((neg_abs_le L).trans (hL n hca))
    exact hbound.trans (shift_bounds hb hn hK).1
  refine ⟨K*(2*b), by positivity, ?_⟩
  filter_upwards [large, transfer hmax hK'.le (by positivity : 0 < 2*b) hca] with n hn h
  exact h.trans (shift_bounds hb hn hK).2

end
end A279609Converse
