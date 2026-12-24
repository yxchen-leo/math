module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.NumberTheory.OEISA279609.PaperLemmas
public import Math.NumberTheory.OEISA279609.Intervals

@[expose] public section

/-! # Supporting calculations for Sections 3 to 5 -/
namespace A279609Details
open Real Set Filter Finset A279609 A279609PaperReview
open scoped Topology

theorem harmonic_limits :
    StrictAntiOn (fun n : ℕ => (harmonic n:ℝ) - log n) (Set.Ici 1) ∧
    StrictMono (fun n : ℕ => (harmonic n:ℝ) - log (n+1:ℝ)) ∧
    Tendsto (fun n : ℕ => (harmonic n:ℝ) - log n) atTop (𝓝 eulerMascheroniConstant) ∧
    Tendsto (fun n : ℕ => (harmonic n:ℝ) - log (n+1:ℝ)) atTop (𝓝 eulerMascheroniConstant) := by
  refine ⟨?_,strictMono_eulerMascheroniSeq,tendsto_harmonic_sub_log,
    tendsto_harmonic_sub_log_add_one⟩
  intro n hn m hm h
  have hn' : 1 ≤ n := hn
  simpa [eulerMascheroniSeq',show n ≠ 0 by omega,show m ≠ 0 by omega] using
    strictAnti_eulerMascheroniSeq' h

theorem central (j : ℕ) :
    (∏ p ∈ Finset.Ioc (j+1) (2*j+1) with p.Prime, p) ∣ (2*j+1).choose j ∧
    (2*j+1).choose j ≤ 4^j := by
  refine ⟨?_,Nat.choose_middle_le_pow j⟩
  apply prod_primes_dvd _ (fun _ hk => (mem_filter.mp hk).2.prime)
  intro p hp
  obtain ⟨h,hp⟩ := mem_filter.mp hp
  obtain ⟨h₁,h₂⟩ := Finset.mem_Ioc.mp h
  rw [show 2*j+1 = j+(j+1) by omega]
  exact hp.dvd_choose_add (by omega) h₁ (by omega)

theorem prime_estimates (n : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    primorial n ≤ 4^n ∧ Chebyshev.theta x ≤ x * log 4 ∧
    (139:ℝ)/100 * (7/10 + 6/(5*256)) + 2/5 * (3/64) = 998265625/1000000000 := by
  refine ⟨primorial_le_four_pow n,?_,by norm_num⟩
  rw [mul_comm]
  exact Chebyshev.theta_le_log4_mul_x (by linarith)

theorem compact_bounds {x v : ℝ} (hx : 0 < x) (hv : x ≤ v) (n : ℕ) :
    |harmonicTerm n x| ≤ v/(n+1:ℝ)^2 ∧
    |deriv (harmonicTerm n) x| ≤ 1/(n+1:ℝ)^2 := by
  have hn : 0 < (n:ℝ)+1 := by positivity
  have hp : 0 < (n:ℝ)+1+x := by positivity
  have h₁ : harmonicTerm n x = x/((n+1:ℝ)*(n+1+x)) := by
    unfold harmonicTerm
    field_simp
    ring
  have h₂ : HasDerivAt (harmonicTerm n) (1/(n+1+x:ℝ)^2) x := by
    have h := (((hasDerivAt_id' x).const_add (n+1:ℝ)).inv hp.ne').const_sub
      (1/(n+1:ℝ))
    unfold harmonicTerm
    simpa only [one_div,neg_div,neg_neg,Pi.inv_def] using h
  rw [h₁,h₂.deriv,abs_of_pos (by positivity),abs_of_pos (by positivity)]
  constructor
  · exact div_le_div₀ (hx.le.trans hv) hv (by positivity) (by nlinarith)
  · exact one_div_le_one_div_of_le (by positivity) (by nlinarith)

theorem hprime {x : ℝ} (hx : 0 < x) :
    deriv harmonicExtension x = ∑' n : ℕ, 1/(n+1+x:ℝ)^2 ∧
    1/(x+1) ≤ deriv harmonicExtension x ∧ deriv harmonicExtension x ≤ 1/x := by
  rw [(extension_hasDerivAt hx).deriv]
  exact ⟨rfl,extension_slope_bounds hx⟩

theorem offset_monotone : AntitoneOn (fun t => harmonicExtension t - log t) (Set.Ioi 0) := by
  have hd {t : ℝ} (ht : 0 < t) := (extension_hasDerivAt ht).sub (hasDerivAt_log ht.ne')
  apply antitoneOn_of_deriv_nonpos (convex_Ioi _)
  · exact fun t ht => (hd ht).continuousAt.continuousWithinAt
  · rw [isOpen_Ioi.interior_eq]
    exact fun t ht => (hd ht).differentiableAt.differentiableWithinAt
  · rw [isOpen_Ioi.interior_eq]
    intro t ht
    change deriv (harmonicExtension - log) t ≤ 0
    rw [(hd ht).deriv]
    simpa [one_div] using sub_nonpos.mpr (extension_slope_bounds ht).2

theorem lower_extension {x : ℝ} (hx : 0 < x) :
    log x + eulerMascheroniConstant ≤ harmonicExtension x := by
  obtain ⟨n,hn⟩ := exists_nat_gt x
  have hn' := hx.trans hn
  have hh : harmonicExtension n - log n ≤ harmonicExtension x - log x :=
    offset_monotone hx hn' hn.le
  rw [show harmonicExtension n = _ from (extension_harmonic n).tsum_eq] at hh
  have hg := (eulerMascheroniConstant_lt_eulerMascheroniSeq' n).le
  simp [eulerMascheroniSeq',show n ≠ 0 by exact_mod_cast hn'.ne'] at hg
  linarith

theorem log_plus_reciprocal {v u : ℝ} (hv : 1 ≤ v) (hu : v ≤ u) :
    log v + 1/v ≤ log u + 1/u := by
  have vp : 0 < v := by linarith
  have up : 0 < u := vp.trans_le hu
  have h := one_sub_inv_le_log_of_pos (div_pos up vp)
  rw [log_div up.ne' vp.ne',inv_div] at h
  have hr : 1/v - 1/u ≤ 1 - v/u := by
    field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr hu)]
  linarith

theorem intermediate_bound {s u : ℝ} (hs : 100 ≤ s) (hu : s + eulerMascheroniConstant ≤ u) :
    log s + 152/(100*s) < log s + (1+eulerMascheroniConstant)/(s+eulerMascheroniConstant) ∧
    log s + (1+eulerMascheroniConstant)/(s+eulerMascheroniConstant) ≤ log u + 1/u := by
  obtain ⟨_,_,hg,hg',_⟩ := A279609Intervals.constants
  have hp : 0 < s := by linarith
  have hsp : 0 < s + eulerMascheroniConstant := by linarith
  constructor
  · apply add_lt_add_right
    rw [div_lt_div_iff₀ (by positivity) hsp]
    nlinarith
  · refine le_trans ?_ (log_plus_reciprocal (by linarith) hu)
    have hl := one_sub_inv_le_log_of_pos (div_pos hsp hp)
    rw [log_div hsp.ne' hp.ne',inv_div] at hl
    rw [show (1+eulerMascheroniConstant)/(s+eulerMascheroniConstant) =
      1-s/(s+eulerMascheroniConstant)+1/(s+eulerMascheroniConstant) by field_simp; ring]
    linarith

theorem power_derivative {x C e : ℝ} (hx : 0 < x) :
    deriv (fun t : ℝ => C * t^(1+e)) x = (1+e)*(C * exp (e*log x)) := by
  have hd := (hasDerivAt_rpow_const (p:=1+e) (Or.inl hx.ne')).const_mul C
  rw [hd.deriv,show (1+e)-1 = e by ring,Real.rpow_def_of_pos hx,mul_comm (log x)]
  ring

theorem derivative_gap {x C e : ℝ} (hx : 0 < x) (hs : 100 ≤ log x) (he : 0 < e)
    (hcap : e*log x*log (log x) < 3/2)
    (hbound : C * exp (e * log x) ≤ exp eulerMascheroniConstant * log (log x)) :
    exp eulerMascheroniConstant / (100*log x) <
      deriv G x - deriv (fun t : ℝ => C * t^(1+e)) x := by
  have h₁ := lemma8 hx hs
  have h₂ := mul_le_mul_of_nonneg_left hbound (by linarith : 0 ≤ 1+e)
  have h₃ : e * log (log x) < (3/2)/log x :=
    (lt_div_iff₀ (by linarith : 0 < log x)).mpr (by rw [mul_right_comm]; exact hcap)
  have h₄ := mul_lt_mul_of_pos_left h₃ (exp_pos eulerMascheroniConstant)
  rw [power_derivative hx]
  simp only [div_eq_mul_inv,mul_inv_rev] at h₁ h₄ ⊢
  linarith only [h₁,h₂,h₄]

end A279609Details

#print axioms A279609Details.hprime
#print axioms A279609Details.derivative_gap
