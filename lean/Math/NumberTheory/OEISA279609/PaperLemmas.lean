module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.NumberTheory.OEISA279609.ReverseEndpoints

@[expose] public section

/-!
# Statements in the coordinates of the paper

Lemmas 2 and 8 translate the score and derivative bounds. Lemmas 3 and 4
and Corollary 7 preserve the interval, constants and strict sign used in
the text.
-/

namespace A279609PaperReview
open Real Set Filter CA279609 OMA.S_oeis_a279609 A279609Converse
open ArithmeticFunction (sigma)

/-- Lemma 2 in the coordinates of equation (3). -/
theorem lemma2 {m n : ℕ} (hm : IsCA m) (hn : IsCA n) (hmn : m < n)
    (hadj : ∀ k : ℕ, m < k → k < n → ¬ IsCA k) :
    ∃ C e : ℝ, 0 < C ∧ 0 < e ∧
      (∀ k : ℕ, 1 < k → (sigma 1 k : ℝ) / k ≤ C * exp (e * log k)) ∧
      (sigma 1 m : ℝ) / m = C * exp (e * log m) ∧
      (sigma 1 n : ℝ) / n = C * exp (e * log n) := by
  obtain ⟨e,he,hsm,_,heq⟩ := common_support hm hn hmn hadj
  have H {k : ℕ} (hk : 1 < k) :
      exp (score e k) * exp (e*log k) = (sigma 1 k : ℝ) / k := by
    rw [← exp_add]
    simp [score, height, exp_sub, exp_log, show (0:ℝ) < k by exact_mod_cast (by omega : 0<k),
      show 0 < (sigma 1 k : ℝ) by positivity]
  refine ⟨exp (score e m), e, exp_pos _, he, ?_, (H hm.1).symm, ?_⟩
  · intro k hk
    rw [← H hk]
    exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (hsm k hk)) (exp_pos _).le
  · rw [heq]
    exact (H hn.1).symm

/-- Lemma 3 only assumes concavity on the closed interval in question. -/
theorem lemma3 {q : ℝ → ℝ} {a b e C : ℝ}
    (hq : ConcaveOn ℝ (Icc a b) q) (hC : 0 ≤ C)
    (hl : C * exp (e*a) ≤ q a) (hr : C * exp (e*b) ≤ q b) :
    ∀ s ∈ Icc a b, C * exp (e*s) ≤ q s := by
  intro s hs
  have hab := hs.1.trans hs.2
  have hExp : ConvexOn ℝ (Icc a b) (fun x : ℝ => exp (e*x)) := by
    refine ⟨convex_Icc _ _, ?_⟩
    intro x hx y hy u v hu hv huv
    have h := convexOn_exp.2 (mem_univ (e*x)) (mem_univ (e*y)) hu hv huv
    simpa only [smul_eq_mul, mul_add, mul_left_comm e] using h
  have hfun : ConvexOn ℝ (Icc a b) (fun x : ℝ => C * exp (e*x) - q x) :=
    (hExp.smul hC).sub hq
  have hmax := hfun.le_max_of_mem_Icc (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hs
  exact sub_nonpos.mp (hmax.trans (max_le (sub_nonpos.mpr hl) (sub_nonpos.mpr hr)))

theorem lemma3_integer {q : ℝ → ℝ} {m n : ℕ}
    (hm : IsCA m) (hn : IsCA n) (hmn : m < n)
    (hadj : ∀ k : ℕ, m < k → k < n → ¬ IsCA k)
    (hq : ConcaveOn ℝ (Icc (log m) (log n)) q)
    (hl : (sigma 1 m : ℝ) / m ≤ q (log m)) (hr : (sigma 1 n : ℝ) / n ≤ q (log n))
    (k : ℕ) (hmk : m ≤ k) (hkn : k ≤ n) : (sigma 1 k : ℝ) / k ≤ q (log k) := by
  obtain ⟨C,e,hC,_,hu,hm',hn'⟩ := lemma2 hm hn hmn hadj
  have ht := hm.1.trans_le hmk
  have hm0 : (0:ℝ) < m := by exact_mod_cast (Nat.zero_lt_of_lt hm.1)
  have hk0 : (0:ℝ) < k := by exact_mod_cast (Nat.zero_lt_of_lt ht)
  exact (hu k ht).trans (lemma3 hq hC.le (hm'.symm.trans_le hl)
    (hn'.symm.trans_le hr) _
    ⟨log_le_log hm0 (by exact_mod_cast hmk),log_le_log hk0 (by exact_mod_cast hkn)⟩)

/-- Lemma 4 with the threshold 10 and the coefficient 2 of the manuscript. -/
theorem lemma4 {k : ℕ} (hs : 10 ≤ log (k : ℝ)) :
    B k / k ≤ exp eulerMascheroniConstant * (log (log k) + 2 / log k) := by
  have hk : 0 < k := by
    by_contra! hz
    have he : k = 0 := by omega
    norm_num [he] at hs
  let x := (k : ℝ)
  let s := log x
  let H := (harmonic k : ℝ)
  let K := exp eulerMascheroniConstant
  have hx : 0 < x := Nat.cast_pos.mpr hk
  change 10 ≤ s at hs
  have hps : 0 < s := by linarith
  have hK : 1 ≤ K := Real.one_le_exp (by linarith [one_half_lt_eulerMascheroniConstant])
  obtain ⟨hl,hu⟩ := A279609Certificate.gamma_between_harmonics hk
  change H - log (x+1) ≤ eulerMascheroniConstant at hl
  change eulerMascheroniConstant ≤ H - s at hu
  have hH : H ≤ s+1 := by
    have hh := harmonic_le_one_add_log k
    change H ≤ 1+s at hh
    linarith
  have hH1 : 1 ≤ H := by linarith [one_half_lt_eulerMascheroniConstant]
  have hexp : exp H ≤ K * (x+1) := by
    have ht : H ≤ eulerMascheroniConstant + log (x+1) := by linarith only [hl]
    refine (exp_le_exp.mpr ht).trans_eq ?_
    rw [exp_add, exp_log (by linarith : 0 < x+1)]
  have hlog : log H ≤ log s + 1/s := by
    refine (log_le_log (by linarith : 0 < H) hH).trans ?_
    have ht : 0 < 1+1/s := by positivity
    rw [show s+1=s*(1+1/s) by field_simp, log_mul hps.ne' ht.ne']
    linarith only [log_le_sub_one_of_pos ht]
  have hx4 : 4*s^2 ≤ x := by
    have ht := sum_le_exp_of_nonneg hps.le 5
    norm_num [Finset.sum_range_succ, Nat.factorial_succ] at ht
    rw [show exp s = x from exp_log hx] at ht
    have h2 : 100 ≤ s^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hs) (by linarith : 0 ≤ s+10)]
    nlinarith [mul_nonneg (sub_nonneg.mpr h2) (sq_nonneg s), pow_nonneg hps.le 3]
  have herr : s+1+log s+1/s ≤ x/s := by
    have hinv : 1/s ≤ 1 := (div_le_one hps).mpr (by linarith)
    have ht : 4*s ≤ x/s := (le_div_iff₀ hps).mpr (by linarith only [hx4])
    linarith only [hs, ht, hinv, log_le_sub_one_of_pos hps]
  change (H + exp H * log H) / x ≤ K * (log s + 2/s)
  apply (div_le_iff₀ hx).mpr
  calc
    _ ≤ K*(s+1) + K*(x+1)*(log s+1/s) :=
      add_le_add (hH.trans (le_mul_of_one_le_left (by linarith) hK))
        (mul_le_mul hexp hlog (log_nonneg hH1) (by unfold K; positivity))
    _ = K * (x*(log s+1/s) + (s+1+log s+1/s)) := by ring
    _ ≤ K * (x*(log s+1/s) + x/s) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl herr) (by linarith)
    _ = _ := by ring

/-- Corollary 7. The strict comparison follows from the two prime power estimates. -/
theorem corollary7 {n : ℕ} {e : ℝ} (hn : 1 < n) (he : 0 < e) (H : Supports e n)
    (hL : 65536 ≤ log n) : e * log n * log (log n) < 3/2 := by
  have hn2 : 2 < n := by
    have h := log_le_sub_one_of_pos (show (0:ℝ)<n by exact_mod_cast (by omega : 0<n))
    by_contra! hle
    linarith [show (n:ℝ) ≤ 2 by exact_mod_cast hle]
  obtain ⟨p,hp,hw⟩ := large_prime_power hL
  linarith only [mul_lt_mul_of_pos_left hw he, prime_weight hn2 he H hp]

/-- Lemma 8 in the original variable x. -/
noncomputable def G (x : ℝ) : ℝ :=
  A279609.harmonicExtension x + exp (A279609.harmonicExtension x) * log (A279609.harmonicExtension x)

theorem lemma8 {x : ℝ} (hx : 0 < x) (hs : 100 ≤ log x) :
    exp eulerMascheroniConstant * (log (log x) + 151 / (100 * log x)) < deriv G x := by
  obtain ⟨d,hd,hlt⟩ := A279609.witness_slope_strict hs
  rw [exp_log hx] at hlt
  have hx1 : 1 < x := (log_pos_iff hx.le).mp (by linarith)
  have hc : HasDerivAt G (d * x⁻¹) x := by
    apply (hd.comp x (hasDerivAt_log hx.ne')).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hx1] with y hy
    have hy1 : 1 ≤ y := le_of_lt hy
    simp [G, A279609.witness, A279609.envelope, A279609.profile,
      max_eq_left (log_nonneg hy1), exp_log (zero_lt_one.trans_le hy1)]
  rw [hc.deriv, ← div_eq_mul_inv, lt_div_iff₀ hx, mul_comm _ x, ← div_div]
  exact hlt

end A279609PaperReview

#print axioms A279609PaperReview.lemma2
#print axioms A279609PaperReview.lemma3
#print axioms A279609PaperReview.lemma3_integer
#print axioms A279609PaperReview.lemma4
#print axioms A279609PaperReview.corollary7
#print axioms A279609PaperReview.lemma8

-- The layer identity in (8) is also expressed in the dependency's vocabulary.
#check Robin1984.caLogObjective_eq_actualExponentEvents_eventPacketReducedWeight
#print axioms Robin1984.caLogObjective_eq_actualExponentEvents_eventPacketReducedWeight
