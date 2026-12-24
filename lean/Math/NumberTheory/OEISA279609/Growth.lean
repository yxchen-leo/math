module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.NumberTheory.OEISA279609.ReverseCore

@[expose] public section

/-!
# Quantitative growth of the Lagarias difference

Work in the coordinate s = log x. Subtracting a linear function of x
from the interpolated difference leaves a strictly increasing function
of s. This keeps the strict inequality when we compare the endpoints.
-/

namespace A279609Growth
open Real Set OMA.S_oeis_a279609 A279609Converse
open ArithmeticFunction (sigma)

private theorem slope_gap {a b e C : ℝ}
    (ha : 100 ≤ a) (hab : a < b) (he : 0 < e) (hC : 0 < C)
    (hl : C * exp (e*a) ≤ exp eulerMascheroniConstant * log a)
    (hr : C * exp (e*b) ≤ exp eulerMascheroniConstant * log b)
    (hcap : ∀ s ∈ Icc a b, e * s * log s ≤ 3/2) :
    let r := exp eulerMascheroniConstant / (100*b)
    A279609.witness a - exp a * (C * exp (e*a) + r) <
    A279609.witness b - exp b * (C * exp (e*b) + r) := by
  let K := exp eulerMascheroniConstant
  have hK : 0 < K := exp_pos _
  let r := K / (100*b)
  let f (s : ℝ) := A279609.witness s - exp s * (C * exp (e*s) + r)
  have hcont : Continuous f :=
    A279609.witness_continuous.sub (continuous_exp.mul (by fun_prop))
  have hmono : StrictMonoOn f (Icc a b) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc a b) hcont.continuousOn
    rw [interior_Icc]
    intro s hs
    have hs100 := ha.trans hs.1.le
    have hs0 : 0 < s := by linarith
    have hsI : s ∈ Icc a b := ⟨hs.1.le, hs.2.le⟩
    have hq : ConcaveOn ℝ (Ioi 0) (fun t => K * log t) :=
      strictConcaveOn_log_Ioi.concaveOn.smul hK.le
    have hi := interpolate_concave hq (by linarith : 0 < a) (by linarith : 0 < b)
      hC.le hsI hl hr
    have hc : e * log s ≤ (3/2)/s := by
      apply (le_div_iff₀ hs0).mpr
      simpa only [mul_right_comm] using hcap s hsI
    have hrate : r ≤ K / (100*s) :=
      div_le_div_of_nonneg_left hK.le (by positivity) (by linarith [hs.2])
    have bound : (1+e) * (C * exp (e*s)) + r ≤ K * (log s + (151/100)/s) := calc
      _ ≤ (1+e) * (K * log s) + K / (100*s) :=
        add_le_add (mul_le_mul_of_nonneg_left hi (by linarith)) hrate
      _ = K * (log s + e * log s) + K / (100*s) := by ring
      _ ≤ K * (log s + (3/2)/s) + K / (100*s) := by gcongr
      _ = _ := by ring
    obtain ⟨d, hd, hdgt⟩ := A279609.witness_slope_strict hs100
    have hlin : HasDerivAt (fun x : ℝ => e*x) e s := hasDerivAt_const_mul e
    have hp : HasDerivAt (fun x : ℝ => exp x * (C * exp (e*x) + r))
        (exp s * ((1+e) * (C * exp (e*s)) + r)) s := by
      rw [show exp s * ((1+e) * (C * exp (e*s)) + r) =
        exp s * (C * exp (e*s) + r) + exp s * (C * (exp (e*s) * e)) by ring]
      exact (hasDerivAt_exp s).mul ((hlin.exp.const_mul C).add_const r)
    have hf : HasDerivAt f _ s := hd.sub hp
    rw [hf.deriv]
    exact sub_pos.mpr ((mul_le_mul_of_nonneg_left bound (exp_pos s).le).trans_lt hdgt)
  exact hmono (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab

/-- It suffices to know Robin's bound at the two endpoints. -/
theorem growth_of_endpoints {m n : ℕ} (hm : IsCA m) (hn : IsCA n) (hmn : m < n)
    (hadj : ∀ k : ℕ, m < k → k < n → ¬ IsCA k)
    (hm100 : 100 ≤ log m) (hn65536 : 65536 ≤ log n)
    (hl : (sigma 1 m : ℝ) / m ≤ exp eulerMascheroniConstant * log (log m))
    (hr : (sigma 1 n : ℝ) / n ≤ exp eulerMascheroniConstant * log (log n)) :
    exp eulerMascheroniConstant * ((n : ℝ) - m) / (100 * log n) < D n - D m := by
  obtain ⟨_, _, e, C, he, hC, hleft, hright, hcap⟩ :=
    CA279609.support_at_height hm hn hmn hadj hn65536
  have hm0 : 0 < m := Nat.zero_lt_of_lt hm.1
  have hn0 : 0 < n := hm0.trans hmn
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm0
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hlog := log_lt_log hm' (show (m : ℝ) < n by exact_mod_cast hmn)
  have h := slope_gap hm100 hlog he hC (hleft.trans_le hl) (hright.trans_le hr) hcap
  dsimp only at h
  rw [A279609.witness_interp m hm0, A279609.witness_interp n hn0, exp_log hm', exp_log hn',
    hleft, hright, mul_add, mul_add (n : ℝ), mul_div_cancel₀ _ hm'.ne',
    mul_div_cancel₀ _ hn'.ne'] at h
  unfold D B
  simp only [div_eq_mul_inv] at h ⊢
  linarith only [h]

/-- Equation (12) under the weak form (4) of Robin's inequality. -/
theorem equation12 (robin : OMA.R_oeis_a279609_R1.H3)
    {m n : ℕ} (hm : IsCA m) (hn : IsCA n) (hmn : m < n)
    (hadj : ∀ k : ℕ, m < k → k < n → ¬ IsCA k)
    (hm100 : 100 ≤ log m) (hn65536 : 65536 ≤ log n) :
    exp eulerMascheroniConstant * ((n : ℝ) - m) / (100 * log n) < D n - D m := by
  have hm5040 := (CA279609.support_at_height hm hn hmn hadj hn65536).1
  exact growth_of_endpoints hm hn hmn hadj hm100 hn65536
    (robin m hm5040) (robin n (hm5040.trans hmn))

end A279609Growth

#check A279609Growth.equation12
#print axioms A279609Growth.equation12
