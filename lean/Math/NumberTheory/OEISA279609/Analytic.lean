module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.NumberTheory.OEISA279609.Oscillation
public import Math.NumberTheory.OEISA279609.Growth
public import Math.NumberTheory.OEISA279609.PaperLemmas
public import Math.External.Robin1984.Equivalence.LargeHeightRobin

@[expose] public section

/-!
# Analytic details of the converse and the tail

This file checks the calculus for the barrier in Section 3 and gives the
tail implication without using the finite prefix or a finite Robin bound.
-/
namespace A279609Analytic
open Real Filter Set A279609Converse OMA.S_oeis_a279609
open scoped Topology

noncomputable def barrier (c β s : ℝ) :=
  exp eulerMascheroniConstant * log s + c / 2 * log s / s ^ β

private noncomputable def slope (c β s : ℝ) :=
  (exp eulerMascheroniConstant + c/2 * (1 - β*log s) / s^β) / s

private theorem slope_spec (c β : ℝ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (barrier c β) (slope c β s) s := by
  have h₁ := hasDerivAt_log hs.ne'
  have h₂ := (hasDerivAt_id' s).rpow_const (p:=β) (Or.inl hs.ne')
  have hb := rpow_pos_of_pos hs β
  unfold barrier slope
  convert ((h₁.const_mul (exp eulerMascheroniConstant)).add
    ((h₁.const_mul (c/2)).fun_div h₂ hb.ne')) using 1 <;> try rfl
  rw [rpow_sub_one hs.ne']
  field_simp

set_option maxHeartbeats 800000 in
theorem second_derivative (c β : ℝ) {s : ℝ} (hs : 0 < s) :
    s^2 * deriv^[2] (barrier c β) s =
      -exp eulerMascheroniConstant + c / (2*s^β) *
        (β*(β+1)*log s - 2*β - 1) := by
  have he : deriv (barrier c β) =ᶠ[𝓝 s] slope c β := by
    filter_upwards [lt_mem_nhds hs] with y hy using (slope_spec c β hy).deriv
  have h₁ := hasDerivAt_log hs.ne'
  have h₂ := (hasDerivAt_id' s).rpow_const (p:=β) (Or.inl hs.ne')
  have hb := rpow_pos_of_pos hs β
  have h₃ := ((((h₁.const_mul β).const_sub 1).const_mul (c/2)).fun_div h₂ hb.ne').const_add
    (exp eulerMascheroniConstant)
  change s^2 * deriv (deriv (barrier c β)) s = _
  rw [he.deriv_eq]
  unfold slope
  rw [(h₃.fun_div (hasDerivAt_id' s) hs.ne').deriv, rpow_sub_one hs.ne']
  field_simp
  ring

theorem curvature_limit (c : ℝ) {β : ℝ} (hb : 0 < β) :
    Tendsto (fun s => s^2 * deriv^[2] (barrier c β) s) atTop
      (𝓝 (-exp eulerMascheroniConstant)) := by
  have h := (isLittleO_log_rpow_atTop hb).tendsto_div_nhds_zero
  have g := tendsto_rpow_neg_atTop hb
  have hh := ((h.const_mul (β*(β+1))).sub (g.const_mul (2*β+1))).const_mul (c/2)
  have hh' := hh.const_add (-exp eulerMascheroniConstant)
  simp only [mul_zero,sub_zero,add_zero] at hh'
  refine hh'.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
  rw [second_derivative c β hs, rpow_neg hs.le]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem strict_concavity (c : ℝ) {β : ℝ} (hb : 0 < β) :
    ∃ A : ℝ, 0 < A ∧ StrictConcaveOn ℝ (Ici A) (barrier c β) := by
  have h := (curvature_limit c hb).eventually (gt_mem_nhds (neg_lt_zero.mpr (exp_pos _)))
  obtain ⟨A,hA⟩ := eventually_atTop.1 (h.and (eventually_gt_atTop (0:ℝ)))
  refine ⟨A,(hA A le_rfl).2,strictConcaveOn_of_deriv2_neg' (convex_Ici _) ?_ ?_⟩
  · exact fun s hs => (slope_spec c β (hA s hs).2).continuousAt.continuousWithinAt
  · intro s hs
    exact neg_of_mul_neg_right (hA s hs).1 (sq_nonneg s)

open ArithmeticFunction (sigma)

private theorem large_bound (rh : RiemannHypothesis) {n : ℕ}
    (h : 74500 ≤ log n) :
    (sigma 1 n:ℝ) / n ≤ exp eulerMascheroniConstant * log (log n) := by
  have hn : n ≠ 0 := by
    intro hz
    norm_num [hz] at h
  apply (div_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))).mpr
  rw [mul_right_comm]
  exact (Robin1984.nativeRobinInequality_of_RH_large_log rh h).le

/-- Strict growth on the tail, using only large-height Robin at the endpoints. -/
theorem analytic_growth (rh : RiemannHypothesis) {m n : ℕ}
    (hm : IsCA m) (hn : IsCA n) (hmn : m < n) (hs : 74500 ≤ log m) : D m < D n := by
  suffices aux : ∀ d m n : ℕ, n-m ≤ d → IsCA m → IsCA n → m < n →
      74500 ≤ log m → D m < D n from aux (n-m) m n le_rfl hm hn hmn hs
  intro d
  induction d with
  | zero => intros; omega
  | succ d ih =>
    intro m n hd hm hn hmn hs
    have ht := hs.trans (log_le_log (Nat.cast_pos.mpr (Nat.zero_lt_of_lt hm.1))
      (Nat.cast_le.mpr hmn.le))
    by_cases ha : ∀ k, m < k → k < n → ¬IsCA k
    · have h := A279609Growth.growth_of_endpoints hm hn hmn ha (by linarith)
        (by linarith) (large_bound rh hs) (large_bound rh ht)
      have h₁ : (0:ℝ) < n - (m:ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hmn)
      have h₂ : 0 < log n := by linarith
      exact sub_pos.mp (lt_trans (by positivity) h)
    push Not at ha
    obtain ⟨k,hk,hkn,hc⟩ := ha
    have hs' := hs.trans (log_le_log (Nat.cast_pos.mpr (Nat.zero_lt_of_lt hm.1))
      (Nat.cast_le.mpr hk.le))
    exact (ih m k (by omega) hm hc hk hs).trans (ih k n (by omega) hc hn hkn hs')

theorem analytic_eventual (rh : RiemannHypothesis) : EventuallyNondecreasing := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    ((tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (74500:ℝ)))
  refine ⟨N,fun m n hNm hm hn hmn => ?_⟩
  rw [A279609Certificate.floor_realGap,A279609Certificate.floor_realGap]
  exact Int.floor_mono (analytic_growth rh hm hn hmn (hN m hNm)).le

/-- Compare the error in Lemma 4 with the oscillating term. -/
theorem eventual_error {c β : ℝ} (hc : 0 < c) (hb : β < 1/2) :
    ∀ᶠ s : ℝ in atTop, 2*exp eulerMascheroniConstant / s ≤
      c/4 * log s / s^β := by
  have h := (tendsto_rpow_atTop (by linarith : 0 < 1-β)).atTop_mul_atTop₀
    tendsto_log_atTop
  filter_upwards [h.eventually (eventually_ge_atTop (8*exp eulerMascheroniConstant/c)),
    eventually_gt_atTop (0:ℝ)] with s h₁ hs
  change 8*exp eulerMascheroniConstant / c ≤ s^(1-β) * log s at h₁
  rw [rpow_sub hs,rpow_one] at h₁
  have h₂ := rpow_pos_of_pos hs β
  field_simp at h₁ ⊢
  linarith only [h₁]

/-- The argument of Section 3 with the *same* exponent as in (5). -/
theorem transfer_oscillation {c β : ℝ} (hc : 0 < c) (hb : 0 < β) (hu : β < 1/2)
    (hinf : Set.Infinite {k : ℕ | 3 ≤ k ∧
        exp eulerMascheroniConstant * log (log k) + c * log (log k) / (log k)^β ≤
          (sigma 1 k:ℝ) / k}) :
    Set.Infinite {n : ℕ | IsCA n ∧
      D n < -(c/4) * n * log (log n) / (log n)^β} := by
  obtain ⟨A,_,hconc⟩ := strict_concavity c hb
  have ht : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  rw [← Nat.frequently_atTop_iff_infinite]
  by_contra hn
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((not_frequently.mp hn).and
    (ht.eventually ((eventual_error hc hu).and
      ((eventually_ge_atTop A).and (eventually_ge_atTop 10)))))
  have upper (n : ℕ) (h : N ≤ n) (hca : IsCA n) :
      (sigma 1 n:ℝ) / n ≤ barrier c β (log n) := by
    obtain ⟨hbad,he,_,hs⟩ := hN n h
    have hn0 : (0:ℝ) < n := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hca.1)
    have hd := not_lt.mp (fun hz => hbad ⟨hca,hz⟩)
    have hh := (div_le_div_of_nonneg_right hd hn0.le)
    unfold D at hh
    rw [sub_div,show -(c/4)*n*log (log n)/(log n)^β/n =
      -(c/4)*log (log n)/(log n)^β by field_simp] at hh
    unfold barrier
    have h4 := A279609PaperReview.lemma4 hs
    simp only [div_eq_mul_inv] at hh he h4 ⊢
    linarith only [hh,he,h4]
  obtain ⟨a,ha,ha'⟩ := ca_large maximizers N
  obtain ⟨k,⟨_,he⟩,hk⟩ := ((Nat.frequently_atTop_iff_infinite.mpr hinf).and_eventually
    (eventually_ge_atTop a)).exists
  have hq : (sigma 1 k:ℝ) / k ≤ barrier c β (log k) := by
    by_cases hca : IsCA k
    · exact upper k (by omega) hca
    obtain ⟨m,n,hm,hmk,hkn,hcm,hcn,hgap⟩ := bracket maximizers ha' hk hca
    exact A279609PaperReview.lemma3_integer hcm hcn (hmk.trans hkn) hgap
      (hconc.concaveOn.subset (fun _ hx => (hN m (by omega)).2.2.1.trans hx.1)
        (convex_Icc _ _)) (upper m (by omega) hcm) (upper n (by omega) hcn) k hmk.le hkn.le
  have hs := (hN k (by omega)).2.2.2
  have hs' : 1 < log k := by linarith
  have hpos : 0 < c * log (log k) / (log k)^β :=
    div_pos (mul_pos hc (log_pos hs')) (rpow_pos_of_pos (by linarith) _)
  unfold barrier at hq
  simp only [div_eq_mul_inv] at he hq hpos
  linarith only [he,hq,hpos]

end A279609Analytic

#print axioms A279609Analytic.analytic_eventual
#print axioms A279609Analytic.transfer_oscillation
