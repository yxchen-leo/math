import Mathlib

/-!
# Roughness of a differentiable function

Source: MathOverflow question 350221, https://mathoverflow.net/questions/350221

Let `f : [0, 1] → ℝ` be differentiable at `p ∈ (0, 1)` and write
`f x = f p + f' p * (x - p) + r_p (x - p)` with `r_p (h) = o(|h|)`. For `e > 0` let `t(e, f, p)` be
the supremum of the `d` with `0 < d < min p (1 - p)` such that `|r_p (x - p)| < e |x - p|` whenever
`0 < |x - p| < d`, and define the roughness of `f` at `p` as
`N(f, p) = limsup_{e → 0+} (1 / (2 e t)) ∫_{[p - t, p + t] \ {p}} |r_p (y - p) / (y - p)| dy`, where
`t = t(e, f, p)`. Then `0 ≤ N(f, p) ≤ 1`. The question asks whether there is a differentiable
function `f : [0, 1] → ℝ` with `N(f, p) = 1` for every `p ∈ (0, 1)`. `main` states that the answer
is yes. (The question also asks the same for continuously differentiable functions; that variant is
not part of `main`.)

Formalization. The question writes the condition defining `t` and the integrand with `r_p (x - p)`
and `r_p (y)`; we use the reading under which the stated bound `0 ≤ N(f, p) ≤ 1` holds: the
remainder is evaluated at the displacement `y - p`, the window condition bounds its absolute value,
and the point `x = p` itself (where the remainder vanishes) is excluded from the window condition.
The function is `f : ℝ → ℝ`, differentiable on `[0, 1]` in the sense of `DifferentiableOn`; its
values outside `[0, 1]` never enter, because every window lies inside `(0, 1)`, and at interior
points `deriv f p` is the derivative of `f`. The value of the integrand at `y = p` is irrelevant
since it is a single point. The `limsup` is taken along `𝓝[>] 0`; the quantities involved lie in
`[0, 1]`, so it is the usual upper limit.
-/

-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

namespace OMA.S_mo_350221

open MeasureTheory Filter Topology

noncomputable def rem (f : ℝ → ℝ) (p h : ℝ) : ℝ := f (p + h) - f p - deriv f p * h

noncomputable def window (f : ℝ → ℝ) (p e : ℝ) : ℝ :=
  sSup {d : ℝ | 0 < d ∧ d < min p (1 - p) ∧
    ∀ x : ℝ, 0 < |x - p| → |x - p| < d → |rem f p (x - p)| < e * |x - p|}

noncomputable def ratio (f : ℝ → ℝ) (p e : ℝ) : ℝ :=
  1 / (2 * e * window f p e) *
    ∫ y in Set.Icc (p - window f p e) (p + window f p e), |rem f p (y - p) / (y - p)|

noncomputable def roughness (f : ℝ → ℝ) (p : ℝ) : ℝ :=
  limsup (fun e : ℝ => ratio f p e) (𝓝[>] 0)

end OMA.S_mo_350221

/-!
## Finite C¹ construction with a prescribed test radius

Includes portions of the proof by @jaykobdetar in
https://github.com/lefttosolve2/open-math-agents/blob/de2e5d38d2bd96a6e72475eb857df43918d6b2b3/proofs/mo-350221.lean
(Apache-2.0). Modifications by @yxchen-leo with Codex, model gpt-6.3-astra.
We omit the original terminal existence proof. The upper bound on the test
radius is now a free parameter, and the stability budget after each wave is
given explicitly, independently of the test radius. See LICENSE for terms.
-/

open Filter Topology Set MeasureTheory OMA.S_mo_350221

noncomputable section
namespace Rough


/-! ## First crossings and the integral criterion -/

section

def sec (f : ℝ → ℝ) (p h : ℝ) := (f (p + h) - f p) / h
def err (f : ℝ → ℝ) (p h : ℝ) := rem f p h / h

variable {f g : ℝ → ℝ} {p h e t a b c r : ℝ}

@[simp] lemma err_zero (f : ℝ → ℝ) (p : ℝ) : err f p 0 = 0 := by simp [err]

lemma err_eq (f : ℝ → ℝ) (p : ℝ) (hh : h ≠ 0) :
    err f p h = sec f p h - deriv f p := by
  simp [err, rem, sec, sub_div, hh]

lemma err_cont (hf : Differentiable ℝ f) (p : ℝ) : Continuous (err f p) := by
  rw [continuous_iff_continuousAt]
  intro h
  by_cases hh : h = 0
  · subst h
    rw [← continuousWithinAt_compl_self, ContinuousWithinAt, err_zero]
    have hT := (hf p).hasDerivAt.tendsto_slope_zero.sub
      (tendsto_const_nhds (x := deriv f p))
    rw [sub_self] at hT
    refine hT.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hn : u ≠ 0 := hu
    rw [err_eq f p hn]
    simp [sec, div_eq_mul_inv, mul_comm]
  · unfold err rem
    exact (((hf.continuous.continuousAt.comp
      (continuousAt_const.add continuousAt_id)).sub continuousAt_const).sub
      (continuousAt_const.mul continuousAt_id)).div continuousAt_id hh

lemma err_add (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (p h : ℝ) :
    err (f + g) p h = err f p h + err g p h := by
  unfold err rem
  rw [deriv_add (hf p) (hg p)]
  simp only [Pi.add_apply]
  ring

/-- A level reached by radius t, with near-saturation on both sides at
every radius comparable to any crossing up to that witness. -/
def Hit (a t b : ℝ) (X : ℝ → ℝ) : Prop :=
  ∃ e : ℝ, 0 < e ∧ e < b ∧ ∃ h : ℝ, h ≠ 0 ∧ |h| ≤ t ∧ e ≤ |X h| ∧
    ∀ u : ℝ, u ≠ 0 → |u| ≤ |h| → e ≤ |X u| →
      ∀ v : ℝ, a * |u| ≤ |v| → |v| ≤ |u| → (1 - a) * e ≤ |X v|

def Robust (a t b c : ℝ) (X : ℝ → ℝ) : Prop :=
  ∀ Y : ℝ → ℝ, (∀ u : ℝ, u ≠ 0 → |u| ≤ t → |Y u - X u| ≤ c) → Hit a t b Y

lemma Robust.widen {X Y : ℝ → ℝ} {t' b' c' d : ℝ}
    (H : Robust a t b c X) (ht : t ≤ t') (hb : b ≤ b') (hc : c' + d ≤ c)
    (hd : ∀ u : ℝ, u ≠ 0 → |u| ≤ t → |Y u - X u| ≤ d) : Robust a t' b' c' Y := by
  intro Z hZ
  obtain ⟨e, he, he', h, hn, hr, hs, hw⟩ := H Z fun u hu hr =>
    (abs_sub_le (Z u) (Y u) (X u)).trans
      ((add_le_add (hZ u hu (hr.trans ht)) (hd u hu hr)).trans hc)
  exact ⟨e, he, he'.trans_le hb, h, hn, hr.trans ht, hs, hw⟩

lemma window_info (hf : Differentiable ℝ f) (hp : 0 < min p (1-p)) (he : 0 < e) :
    0 < window f p e ∧ (∀ h : ℝ, |h| ≤ window f p e → |err f p h| ≤ e) ∧
    (∀ h : ℝ, e ≤ |err f p h| → window f p e ≤ |h|) ∧
    (window f p e < min p (1-p) → ∃ h : ℝ, |h| = window f p e ∧ e ≤ |err f p h|) := by
  let A := {d : ℝ | 0 < d ∧ d < min p (1-p) ∧
    ∀ h : ℝ, |h| < d → |err f p h| < e}
  have hA : window f p e = sSup A := by
    unfold window
    congr 1
    ext d
    simp only [A, mem_ofPred_eq]
    refine and_congr_right fun _ => and_congr_right fun _ => ⟨?_, ?_⟩
    · intro H h hh
      by_cases hz : h = 0
      · simpa [hz] using he
      have := H (p+h)
      simp only [add_sub_cancel_left] at this
      rw [err, abs_div, div_lt_iff₀ (abs_pos.mpr hz)]
      exact this (abs_pos.mpr hz) hh
    · intro H x h1 h2
      have := H (x-p) h2
      rwa [err, abs_div, div_lt_iff₀ h1] at this
  rw [hA]
  let D := {y : ℝ | 0 ≤ y ∧ (min p (1-p) ≤ y ∨ e ≤ |err f p y| ∨ e ≤ |err f p (-y)|)}
  have hD : IsClosed D := by
    have hC := (err_cont hf p).abs
    exact isClosed_Ici.inter (isClosed_Ici.union ((isClosed_le continuous_const hC).union
      (isClosed_le continuous_const (hC.comp continuous_neg))))
  have hN : D.Nonempty := ⟨_, hp.le, Or.inl le_rfl⟩
  have hB : BddBelow D := ⟨0, fun _ hy => hy.1⟩
  have hL : IsLeast D (sInf D) :=
    ⟨hD.csInf_mem hN hB, fun _ hy => csInf_le hB hy⟩
  have hpos : 0 < sInf D := by
    refine hL.1.1.lt_of_ne fun h => ?_
    have h0 := hL.1.2
    simp [← h, hp.not_ge, he.not_ge] at h0
  have cap : sInf D ≤ min p (1-p) := hL.2 ⟨hp.le, .inl le_rfl⟩
  have first (u : ℝ) (hu : e ≤ |err f p u|) : sInf D ≤ |u| := by
    refine hL.2 ⟨abs_nonneg _, .inr ?_⟩
    rcases le_total 0 u with hl | hl
    · exact .inl (by rwa [abs_of_nonneg hl])
    · exact .inr (by rwa [abs_of_nonpos hl, neg_neg])
  have ok (u : ℝ) (hu : |u| < sInf D) : |err f p u| < e :=
    lt_of_not_ge fun hn => hu.not_ge (first u hn)
  have eq : sSup A = sInf D := by
    have mem (d : ℝ) (hd : 0 < d) (hd' : d < sInf D) : d ∈ A :=
      ⟨hd, hd'.trans_le cap, fun h hh => ok h (hh.trans hd')⟩
    have bound : ∀ d ∈ A, d ≤ sInf D := by
      intro d hd
      rcases hL.1.2 with h | h | h
      · exact hd.2.1.le.trans h
      · exact le_of_not_gt fun hc =>
          (hd.2.2 _ (by rwa [abs_of_pos hpos])).not_ge h
      · exact le_of_not_gt fun hc =>
          (hd.2.2 _ (by rwa [abs_neg, abs_of_pos hpos])).not_ge h
    refine le_antisymm (csSup_le ⟨_, mem _ (half_pos hpos) (half_lt_self hpos)⟩ bound) ?_
    by_contra! hcon
    obtain ⟨d, h1, h2⟩ := exists_between (max_lt hpos hcon)
    exact (max_lt_iff.mp h1).2.not_ge
      (le_csSup ⟨_, bound⟩ (mem d (max_lt_iff.mp h1).1 h2))
  rw [eq]
  refine ⟨hpos, ?_, first, fun hl => ?_⟩
  · have hcl : IsClosed {x : ℝ | |err f p x| ≤ e} :=
      isClosed_le (err_cont hf p).abs continuous_const
    have hs : Ioo (-(sInf D)) (sInf D) ⊆ {x : ℝ | |err f p x| ≤ e} :=
      fun x hx => (ok x (abs_lt.mpr hx)).le
    have := closure_minimal hs hcl
    rw [closure_Ioo (by linarith : -(sInf D) ≠ sInf D)] at this
    exact fun x hx => this (abs_le.mp hx)
  · rcases hL.1.2 with h | h | h
    · exact False.elim (hl.not_ge h)
    · exact ⟨_, abs_of_pos hpos, h⟩
    · exact ⟨_, (abs_neg _).trans (abs_of_pos hpos), h⟩

end

section

variable {f g : ℝ → ℝ} {p h e t a b c r : ℝ}

lemma span_vol (p : ℝ) (ht : 0 ≤ t) :
    volume.real (Icc (p-t) (p+t)) = 2*t := by
  rw [Real.volume_real_Icc, max_eq_left (by linarith)]
  ring

lemma ratio_bounds (hf : Differentiable ℝ f) (hp : 0 < min p (1-p)) (he : 0 < e) :
    0 ≤ ratio f p e ∧ ratio f p e ≤ 1 := by
  obtain ⟨ht, h1, _⟩ := window_info hf hp he
  set t := window f p e
  let F (y : ℝ) := |err f p (y-p)|
  have hC : Continuous F := ((err_cont hf p).comp (continuous_id.sub continuous_const)).abs
  change 0 ≤ 1 / (2 * e * t) * (∫ y in Icc (p-t) (p+t), F y) ∧
    1 / (2 * e * t) * (∫ y in Icc (p-t) (p+t), F y) ≤ 1
  have hpos : 0 ≤ ∫ y in Icc (p-t) (p+t), F y :=
    integral_nonneg (fun _ => abs_nonneg _)
  refine ⟨by positivity, ?_⟩
  have hbd : (∫ y in Icc (p-t) (p+t), F y) ≤
      ∫ _ in Icc (p-t) (p+t), e := by
    apply setIntegral_mono_on hC.continuousOn.integrableOn_Icc
      (integrableOn_const measure_Icc_lt_top.ne) measurableSet_Icc
    intro y hy
    exact h1 _ (abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩)
  rw [setIntegral_const, span_vol p ht.le, smul_eq_mul] at hbd
  rw [one_div, inv_mul_le_iff₀ (by positivity : 0 < 2*e*t)]
  linarith

lemma high_ratio (hf : Differentiable ℝ f) (hp : 0 < min p (1-p))
    (ha : 0 < a) (ha' : a < 1) (ht : t < min p (1-p)) (H : Hit a t b (err f p)) :
    ∃ e : ℝ, 0 < e ∧ e < b ∧ (1 - a)^2 ≤ ratio f p e := by
  obtain ⟨e, he, hb, h, _, hht, hbig, hqual⟩ := H
  obtain ⟨hw, _, hbd, hget⟩ := window_info hf hp he
  set w := window f p e
  have hwh := hbd h hbig
  obtain ⟨u, hu, hub⟩ := hget ((hwh.trans hht).trans_lt ht)
  have hne : u ≠ 0 := abs_pos.mp (hu.symm ▸ hw)
  have hsmall := hqual u hne (hu.le.trans hwh) hub
  rw [hu] at hsmall
  let S := Icc (p-w) (p+w)
  let T := Icc (p-a*w) (p+a*w)
  let F (y : ℝ) := |err f p (y-p)|
  have hC : Continuous F := ((err_cont hf p).comp (continuous_id.sub continuous_const)).abs
  have hi : IntegrableOn F S volume := hC.continuousOn.integrableOn_Icc
  have hsub : T ⊆ S := Icc_subset_Icc (by nlinarith) (by nlinarith)
  have hS : MeasurableSet S := measurableSet_Icc
  have hT : MeasurableSet T := measurableSet_Icc
  have hb1 : (∫ _ in S \ T, (1-a)*e) ≤ ∫ y in S \ T, F y := by
    refine setIntegral_mono_on (integrableOn_const ?_) (hi.mono_set sdiff_subset)
      (hS.diff hT) ?_
    · exact (measure_mono (sdiff_subset : S \ T ⊆ S)).trans_lt
        (measure_Icc_lt_top) |>.ne
    · intro y hy
      apply hsmall
      · by_contra! hd
        obtain ⟨hl, hr⟩ := abs_lt.mp hd
        exact hy.2 ⟨by linarith, by linarith⟩
      · exact abs_le.mpr ⟨by linarith [hy.1.1], by linarith [hy.1.2]⟩
  have hb2 : (∫ y in S \ T, F y) ≤ (∫ y in S, F y) :=
    setIntegral_mono_set hi (.of_forall (fun _ => abs_nonneg _))
      (.of_forall fun _ hy => hy.1)
  rw [setIntegral_const, measureReal_sdiff hsub hT (measure_Icc_lt_top.ne),
      span_vol p hw.le, span_vol p (mul_pos ha hw).le, smul_eq_mul] at hb1
  refine ⟨e, he, hb, ?_⟩
  change (1-a)^2 ≤ 1 / (2 * e * w) * ∫ y in S, F y
  rw [one_div, le_inv_mul_iff₀ (by positivity : 0 < 2*e*w)]
  linarith only [hb1.trans hb2]

lemma full_of_hit (hf : Differentiable ℝ f) (hp : p ∈ Ioo (0:ℝ) 1)
    (H : ∀ d : ℝ, 0 < d → ∃ a : ℝ, 0 < a ∧ a < d ∧ Hit a a a (err f p)) :
    roughness f p = 1 := by
  have hpos : 0 < min p (1-p) := lt_min hp.1 (sub_pos.mpr hp.2)
  have hr : ∀ᶠ e in 𝓝[>] (0:ℝ), 0 ≤ ratio f p e ∧ ratio f p e ≤ 1 := by
    filter_upwards [self_mem_nhdsWithin] with e he using ratio_bounds hf hpos he
  unfold roughness
  refine le_antisymm
    (limsup_le_of_le (isCoboundedUnder_le_of_eventually_le _ (hr.mono fun _ hx => hx.1))
      (hr.mono fun _ hx => hx.2))
    (le_limsup_of_le (isBoundedUnder_of_eventually_le (hr.mono fun _ hx => hx.2)) ?_)
  intro b hb
  by_contra! hlt
  obtain ⟨d, hd, hev⟩ := Metric.mem_nhdsWithin_iff.mp hb
  obtain ⟨a, ha, hbound, hhit⟩ := H (min d (min (min p (1-p)) (min 1 ((1-b)/2))))
    (by have : 0 < (1-b)/2 := by linarith
        positivity)
  simp only [lt_min_iff] at hbound
  obtain ⟨e, he, he', he''⟩ := high_ratio hf hpos ha hbound.2.2.1 (lt_min_iff.mpr hbound.2.1) hhit
  have hup : ratio f p e ≤ b := hev (show e ∈ Metric.ball (0:ℝ) d ∩ Ioi 0 from
    ⟨by simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos he] using he'.trans hbound.1, he⟩)
  nlinarith [hbound.2.2.2]

end

/-! ## The power tent -/

section

variable {f g : ℝ → ℝ} {p h e t a b c r : ℝ}

lemma sec_mvt (hf : Differentiable ℝ f) (p : ℝ) (hh : h ≠ 0) :
    ∃ x : ℝ, min p (p+h) ≤ x ∧ x ≤ max p (p+h) ∧ sec f p h = deriv f x := by
  rcases lt_or_gt_of_ne hh with hl | hl
  · obtain ⟨x, hx, hx'⟩ := exists_deriv_eq_slope f (show p+h < p by linarith)
      hf.continuous.continuousOn hf.differentiableOn
    refine ⟨x, (min_le_right _ _).trans hx.1.le, hx.2.le.trans (le_max_left _ _), ?_⟩
    rw [hx', sec, show p - (p+h) = -h by ring]
    ring
  · obtain ⟨x, hx, hx'⟩ := exists_deriv_eq_slope f (show p < p+h by linarith)
      hf.continuous.continuousOn hf.differentiableOn
    exact ⟨x, (min_le_left _ _).trans hx.1.le, hx.2.le.trans (le_max_right _ _),
      by rw [hx', sec, add_sub_cancel_left]⟩

lemma sec_bound (hf : Differentiable ℝ f) (hh : h ≠ 0)
    (hF : ∀ x, |deriv f x| ≤ b) (p : ℝ) : |sec f p h| ≤ b := by
  obtain ⟨x, _, _, hx⟩ := sec_mvt hf p hh
  exact hx.symm ▸ hF x

/-- A power of the unit tent. A very small exponent will make the sides
rise slowly when distance from the endpoint is measured logarithmically. -/
def tent (x : ℝ) := max 0 (min x (2-x))
def peak (a x : ℝ) := tent x ^ a
def prim (a x : ℝ) := ∫ u in (0:ℝ)..x, peak a u

lemma tent_nn (x : ℝ) : 0 ≤ tent x := le_max_left _ _
lemma tent_le (x : ℝ) : tent x ≤ 1 := by
  rw [tent, max_le_iff]
  refine ⟨by norm_num, min_le_iff.mpr ?_⟩
  rcases le_total x 1 with h|h
  · exact .inl h
  · exact .inr (by linarith)

lemma tent_left (hp : 0 ≤ p) (hp' : p ≤ 1) : tent p = p := by
  rw [tent, min_eq_left (by linarith : p ≤ 2-p), max_eq_right hp]

lemma peak_symm (a x : ℝ) : peak a (2-x) = peak a x := by
  simp only [peak, tent, sub_sub_cancel, min_comm]

lemma peak_nn (a x : ℝ) : 0 ≤ peak a x := Real.rpow_nonneg (tent_nn _) _

lemma peak_le (ha : 0 < a) (x : ℝ) : peak a x ≤ 1 := by
  simpa [peak] using Real.rpow_le_rpow (tent_nn x) (tent_le x) ha.le

lemma peak_eq_zero (ha : 0 < a) (hx : p ≤ 0 ∨ 2 ≤ p) : peak a p = 0 := by
  have ht : tent p = 0 :=
    max_eq_left (min_le_iff.mpr (hx.imp id fun h => sub_nonpos.mpr h))
  rw [peak, ht, Real.zero_rpow ha.ne']

lemma peak_cont (ha : 0 < a) : Continuous (peak a) := by
  have ht : Continuous tent := by unfold tent; fun_prop
  exact ht.rpow_const (fun x => Or.inr ha.le)

lemma prim_has (ha : 0 < a) (x : ℝ) : HasDerivAt (prim a) (peak a x) x :=
  intervalIntegral.integral_hasDerivAt_right ((peak_cont ha).intervalIntegrable _ _)
    (peak_cont ha).aestronglyMeasurable.stronglyMeasurableAtFilter (peak_cont ha).continuousAt

lemma prim_diff (ha : 0 < a) : Differentiable ℝ (prim a) :=
  fun x => (prim_has ha x).differentiableAt

lemma prim_sub (ha : 0 < a) (p q : ℝ) :
    prim a q - prim a p = ∫ x in p..q, peak a x := by
  unfold prim
  rw [sub_eq_iff_eq_add', intervalIntegral.integral_add_adjacent_intervals
    ((peak_cont ha).intervalIntegrable _ _) ((peak_cont ha).intervalIntegrable _ _)]

lemma prim_mono (ha : 0 < a) : Monotone (prim a) := by
  intro p q h
  rw [← sub_nonneg, prim_sub ha]
  exact intervalIntegral.integral_nonneg h fun x _ => peak_nn a x

lemma prim_lo (ha : 0 < a) (hp : p ≤ 0) : prim a p = 0 := by
  rw [prim, intervalIntegral.integral_symm]
  have : ∫ x in p..0, peak a x = ∫ _ in p..(0:ℝ), (0:ℝ) :=
    intervalIntegral.integral_congr fun x hx =>
      peak_eq_zero ha (.inl (by rw [uIcc_of_le hp] at hx; exact hx.2))
  simp [this]

lemma prim_hi (ha : 0 < a) (hp : 2 ≤ p) : prim a p = prim a 2 := by
  rw [← sub_eq_zero, prim_sub ha]
  have : ∫ x in (2:ℝ)..p, peak a x = ∫ _ in (2:ℝ)..p, (0:ℝ) :=
    intervalIntegral.integral_congr fun x hx =>
      peak_eq_zero ha (.inr (by rw [uIcc_of_le hp] at hx; exact hx.1))
  simp [this]

lemma peak_sec (ha : 0 < a) (p : ℝ) (hh : h ≠ 0) :
    ∃ y : ℝ, min p (p+h) ≤ y ∧ y ≤ max p (p+h) ∧ sec (prim a) p h = peak a y := by
  obtain ⟨y, h1, h2, h3⟩ := sec_mvt (prim_diff ha) p hh
  exact ⟨y, h1, h2, h3.trans (prim_has ha y).deriv⟩

lemma prim_cap (ha : 0 < a) : prim a 2 ≤ 2 := by
  rw [prim]
  have hh := intervalIntegral.integral_mono_on (μ := volume) (show (0:ℝ) ≤ 2 by norm_num)
    ((peak_cont ha).intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)
    (fun x _ => peak_le ha x)
  simpa using hh

lemma prim_bounds (ha : 0 < a) (p : ℝ) :
    0 ≤ prim a p ∧ prim a p ≤ prim a 2 := by
  constructor
  · rcases le_total p 0 with hl|hl
    · exact (prim_lo ha hl).ge
    · exact (prim_lo ha le_rfl).ge.trans (prim_mono ha hl)
  · rcases le_total p 2 with hl|hl
    · exact prim_mono ha hl
    · exact (prim_hi ha hl).le

lemma sec_int (ha : 0 < a) (p : ℝ) (hh : h ≠ 0) :
    sec (prim a) p h = ∫ x in (0:ℝ)..1, peak a (h*x+p) := by
  rw [intervalIntegral.integral_comp_mul_add _ hh, mul_zero, zero_add, mul_one, add_comm h,
      sec, prim_sub ha, smul_eq_mul, div_eq_inv_mul]

lemma sec_reflect (ha : 0 < a) (p : ℝ) (hh : h ≠ 0) :
    sec (prim a) (2-p) (-h) = sec (prim a) p h := by
  rw [sec_int ha _ (neg_ne_zero.mpr hh), sec_int ha _ hh]
  exact intervalIntegral.integral_congr fun x _ => by
    rw [show -h*x+(2-p) = 2 - (h*x+p) by ring, peak_symm]

lemma sec_compress (ha : 0 < a) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hh : h ≠ 0) (ht : 0 < t) (ht' : t ≤ 1) :
    t ^ a * sec (prim a) p h ≤ sec (prim a) p (t*h) := by
  rw [sec_int ha _ hh, sec_int ha _ (mul_ne_zero ht.ne' hh), ← intervalIntegral.integral_const_mul]
  have hc := peak_cont ha
  apply intervalIntegral.integral_mono_on zero_le_one (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop)
  intro x _
  have h1 : t * tent (h*x+p) ≤ tent (t*h*x+p) := by
    have h2 := mul_nonneg (sub_nonneg.mpr ht') hp
    have h3 := mul_nonneg (sub_nonneg.mpr ht') (show 0 ≤ 2-p by linarith)
    rw [tent, mul_max_of_nonneg _ _ ht.le, mul_zero, mul_min_of_nonneg _ _ ht.le,
        tent, max_le_iff]
    refine ⟨le_max_left _ _, le_max_of_le_right (le_min ?_ ?_)⟩
    · apply min_le_of_left_le
      linarith
    · apply min_le_of_right_le
      linarith
  unfold peak
  rw [← Real.mul_rpow ht.le (tent_nn _)]
  exact Real.rpow_le_rpow (mul_nonneg ht.le (tent_nn _)) h1 ha.le

end

section

variable {f g : ℝ → ℝ} {p h e t a b c r : ℝ}

variable {s u v H : ℝ}

lemma prim_floor (ha : 0 < a) (ha1 : a ≤ 1) : 1/4 ≤ prim a 1 := by
  have hx : (1/2:ℝ) ≤ 1 := by norm_num
  have hh := intervalIntegral.integral_mono_on (μ := volume) hx
    (continuous_const.intervalIntegrable _ _) ((peak_cont ha).intervalIntegrable _ _)
    (fun x hx => show 1/2 ≤ peak a x by
      rw [peak, tent_left (by linarith [hx.1]) hx.2]
      exact hx.1.trans (Real.self_le_rpow_of_le_one (by linarith [hx.1]) hx.2 ha1))
  rw [← prim_sub ha, intervalIntegral.integral_const, smul_eq_mul] at hh
  linarith [(prim_bounds ha (1/2)).1]

lemma peak_base (ha : 0 < a) (hp : 0 < p) (hp' : p ≤ 1) (hs : peak a p = s)
    {x : ℝ} (hx : x ≤ p) : peak a x ≤ s := by
  rw [← hs, peak, peak, tent_left hp.le hp']
  exact Real.rpow_le_rpow (tent_nn x) (max_le hp.le (min_le_of_left_le hx)) ha.le

lemma prim_small (ha : 0 < a) (hp : 0 < p) (hp' : p ≤ 1) (hs : peak a p = s) :
    prim a p ≤ p*s := by
  obtain ⟨y, _, hy, hy'⟩ := peak_sec ha 0 hp.ne'
  rw [zero_add, max_eq_right hp.le] at hy
  have h := hy'.trans_le (peak_base ha hp hp' hs hy)
  rwa [sec, zero_add, prim_lo ha le_rfl, sub_zero, div_le_iff₀ hp, mul_comm s] at h

lemma sec_left (ha : 0 < a) (hp : 0 < p) (hp' : p ≤ 1)
    (hs : peak a p = s) (hu : u < 0) :
    sec (prim a) p u * |u| ≤ p*s := by
  rw [sec, abs_of_neg hu, mul_neg, div_mul_cancel₀ _ hu.ne]
  linarith [(prim_bounds ha (p+u)).1, prim_small ha hp hp' hs]

lemma sec_total (ha : 0 < a) (p : ℝ) (hu : u ≠ 0) :
    sec (prim a) p u * |u| ≤ 2 := by
  obtain ⟨h1,h2⟩ := prim_bounds ha p
  obtain ⟨h3,h4⟩ := prim_bounds ha (p+u)
  rcases lt_or_gt_of_ne hu with hl|hl
  · rw [sec, abs_of_neg hl, mul_neg, div_mul_cancel₀ _ hu]
    linarith [prim_cap ha]
  · rw [sec, abs_of_pos hl, div_mul_cancel₀ _ hu]
    linarith [prim_cap ha]

lemma sec_short (ha : 0 < a) (ha1 : a ≤ 1) (hp : 0 < p) (hp' : p ≤ 1)
    (hs : peak a p = s) (hu : u ≠ 0) (hH : 1 ≤ H) (huH : |u| ≤ H) :
    p*s/(4*H) ≤ sec (prim a) p u := by
  have hs0 : 0 ≤ s := hs ▸ peak_nn a p
  let d := min 1 (p/(2*|u|))
  have hd : 0 ≤ d := le_min zero_le_one (by positivity)
  have hd' : d ≤ 1 := min_le_left _ _
  have hl : p/(2*H) ≤ d := le_min (by rw [div_le_iff₀ (by linarith)]; linarith)
    (div_le_div_of_nonneg_left hp.le (by positivity) (by linarith))
  have hpeak (x : ℝ) (hx : x ∈ Icc (0:ℝ) d) : s/2 ≤ peak a (u*x+p) := by
    have hu' : 0 < |u| := abs_pos.mpr hu
    have hux : |u*x| ≤ p/2 := by
      rw [abs_mul, abs_of_nonneg hx.1]
      have hh := (le_div_iff₀ (show 0 < 2*|u| by positivity)).mp
        (hx.2.trans (min_le_right _ _))
      linarith
    have ht : (1/2:ℝ)*p ≤ tent (u*x+p) := by
      apply le_max_of_le_right
      exact le_min (by linarith [(abs_le.mp hux).1]) (by linarith [(abs_le.mp hux).2])
    have hr := Real.rpow_le_rpow (by positivity) ht ha.le
    rw [Real.mul_rpow (by norm_num) hp.le] at hr
    have hs' : p^a = s := by rwa [peak, tent_left hp.le hp'] at hs
    rw [hs', ← peak] at hr
    linarith [mul_le_mul_of_nonneg_right
      (Real.self_le_rpow_of_le_one (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num) ha1) hs0]
  have hc : Continuous (fun x => peak a (u*x+p)) :=
    (peak_cont ha).comp (by fun_prop)
  have hi := intervalIntegral.integral_mono_on (μ := volume) hd
    (continuous_const.intervalIntegrable _ _) (hc.intervalIntegrable _ _) hpeak
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hi
  rw [sec_int ha p hu]
  apply le_trans _ (hi.trans (intervalIntegral.integral_mono_interval le_rfl hd hd'
    (.of_forall (fun _ => peak_nn _ _)) (hc.intervalIntegrable _ _)))
  convert mul_le_mul_of_nonneg_right hl (show 0 ≤ s/2 by linarith) using 1
  ring

lemma wide_right (ha : 0 < a) (hp : 0 < p) (hp' : p ≤ 1)
    (hs : peak a p = s) (hs0 : 0 < s) (hu : u ≠ 0)
    (hc : 0 < c) (hc' : (1 + c)^a < (3:ℝ)/2)
    (hbig : 3/2*s ≤ sec (prim a) p u) : c*p < u := by
  obtain ⟨x,h1,h2,h3⟩ := peak_sec ha p hu
  by_contra! h
  have hh : tent x ≤ (1+c)*p := by
    refine max_le (by positivity) (min_le_of_left_le (h2.trans (max_le ?_ ?_)))
    · nlinarith
    · linarith
  have hr := Real.rpow_le_rpow (tent_nn x) hh ha.le
  rw [Real.mul_rpow (by positivity) hp.le, ← peak, ← h3] at hr
  rw [peak, tent_left hp.le hp'] at hs
  rw [hs] at hr
  linarith [mul_lt_mul_of_pos_right hc' hs0]

end

section

variable {f g : ℝ → ℝ} {p h e t a b c r : ℝ}

/-- Scale parameters for one peak. H controls the zero padding, c the
minimum distance, relative to the endpoint, for an upward crossing. -/
structure Shape (b a H c : ℝ) : Prop where
  pos : 0 < b
  small : b < 1/100
  exp_pos : 0 < a
  exp_le : a ≤ 1
  tall : 1 ≤ H
  pad : 100 ≤ b * b * H
  pad' : 1 ≤ b * H
  wide : 0 < c
  side : 1 ≤ b * b * c
  slow : 1-b ≤ b^a
  slow' : (1+c)^a < (3:ℝ)/2

variable {s u v H w : ℝ}

lemma Shape.near (P : Shape b a H c) (hp : 0 < p) (hp' : p ≤ 1) (hs : peak a p = s)
    (hs0 : 0 < s) (hu : u ≠ 0) (hbig : (2-b)*s ≤ sec (prim a) p u)
    (hv : 10*b*|u| ≤ |v|) (hv' : |v| ≤ |u|) :
    sec (prim a) p v ≤ b*s ∨ (2-3*b)*s ≤ sec (prim a) p v := by
  have hb := P.pos
  have hb' := P.small
  have ha := P.exp_pos
  have hsep := wide_right ha hp hp' hs hs0 hu P.wide P.slow'
    ((show 3/2*s ≤ (2-b)*s by nlinarith).trans hbig)
  have hu' : 0 < u := (mul_pos P.wide hp).trans hsep
  rw [abs_of_pos hu'] at hv hv'
  have hv0 : 0 < |v| := (by positivity : 0 < 10*b*u).trans_le hv
  rcases lt_or_gt_of_ne (abs_pos.mp hv0) with hl|hl
  · left
    have hpc := mul_le_mul_of_nonneg_right P.side hp.le
    have hpc' := mul_le_mul_of_nonneg_left hsep.le (mul_self_nonneg b)
    have hpc'' := mul_le_mul_of_nonneg_left hv hb.le
    have hvp : p ≤ b * |v| := by nlinarith only [hp, hpc,hpc',hpc'']
    apply le_of_mul_le_mul_right _ hv0
    linarith only [sec_left ha hp hp' hs hl, mul_le_mul_of_nonneg_right hvp hs0.le]
  · right
    rw [abs_of_pos hl] at hv hv'
    have hr : b ≤ v/u := (le_div_iff₀ hu').mpr (by nlinarith)
    have hc := sec_compress ha hp.le hp' hu (hb.trans_le hr)
      ((div_le_one hu').mpr hv')
    rw [div_mul_cancel₀ _ hu] at hc
    have hw := P.slow.trans (Real.rpow_le_rpow hb.le hr ha.le)
    have hh := mul_le_mul hw hbig (by nlinarith) (Real.rpow_nonneg (by positivity) _)
    apply le_trans _ (hh.trans hc)
    nlinarith [mul_nonneg (sq_nonneg b) hs0.le]

lemma Shape.far (P : Shape b a H c) (hlarge : 1/16 ≤ s)
    (hv : 10*b*|u| ≤ |v|) (hl : H < |u|) (p : ℝ) :
    sec (prim a) p v ≤ b*s := by
  have hb := P.pos
  have h0 : 0 < H := lt_of_lt_of_le zero_lt_one P.tall
  have hv0 : 0 < |v| := (mul_pos (by positivity) (h0.trans hl)).trans_le hv
  have h1 : b*H ≤ |v| := by nlinarith
  have h2 := mul_le_mul_of_nonneg_left h1 hb.le
  have h3 : 100 ≤ b*|v| := by linarith [P.pad]
  apply le_of_mul_le_mul_right _ hv0
  linarith only [sec_total P.exp_pos p (abs_pos.mp hv0), h3,
    mul_le_mul_of_nonneg_right hlarge (mul_nonneg hb.le hv0.le)]

lemma Shape.trigger (P : Shape b a H c) (hp : 0 < p) (hp' : p ≤ 1)
    (hs : peak a p = s) (hs0 : 0 < s) (hw : w = p*s/(32*H))
    {X : ℝ → ℝ} (hX : ∀ u : ℝ, u ≠ 0 → |u| ≤ 32*H →
      |X u - (sec (prim a) p u - s)| ≤ w) :
    ∃ h : ℝ, h ≠ 0 ∧ |h| ≤ 32*H ∧ s-4*w ≤ |X h| ∧ (1/16 ≤ s ∨ |h| ≤ H) := by
  have ha := P.exp_pos
  have hH := P.tall
  have h0 : 0 < H := by linarith
  have hw0 : 0 < w := hw.symm ▸ (by positivity : 0 < p*s/(32*H))
  rcases le_total (1/16) s with hl|hl
  · have hn : -(32*H) < 0 := by linarith
    have hb : |-(32*H)| ≤ 32*H := by rw [abs_of_neg hn]; linarith
    refine ⟨_, hn.ne, hb, ?_, .inl hl⟩
    have hh := sec_left ha hp hp' hs hn
    rw [abs_of_neg hn, neg_neg] at hh
    have hu : sec (prim a) p (-(32*H)) ≤ w := by
      rw [hw, le_div_iff₀ (by positivity)]
      exact hh
    linarith [(abs_le.mp (hX _ hn.ne hb)).2, neg_le_abs (X (-(32*H)))]
  · have hb : |(1:ℝ)| ≤ 32*H := by rw [abs_one]; linarith
    refine ⟨1, one_ne_zero, hb, ?_, .inr (by rwa [abs_one])⟩
    have hu := prim_mono ha (show 1 ≤ p+1 by linarith)
    have hps := prim_small ha hp hp' hs
    have hps' := mul_le_mul_of_nonneg_right hp' hs0.le
    have hx := (abs_le.mp (hX 1 one_ne_zero hb)).1
    rw [sec, div_one] at hx
    linarith [prim_floor ha P.exp_le, le_abs_self (X 1)]

lemma Shape.ramp (P : Shape b a H c) (hp : 0 < p) (hp' : p ≤ 1)
    (hs : peak a p = s) (hs0 : 0 < s) :
    Robust (10*b) (32*H) 2 (p*s/(32*H)) (fun u => sec (prim a) p u - s) := by
  have ha := P.exp_pos
  have hb := P.pos
  have hb' := P.small
  have h0 : 0 < H := lt_of_lt_of_le zero_lt_one P.tall
  have hs1 := hs.symm.trans_le (peak_le ha p)
  set w := p*s/(32*H) with hw
  have hw0 : 0 < w := by unfold w; positivity
  have hw1 : 32*w ≤ b*s := by
    rw [hw, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right P.pad' hs0.le,
      mul_le_mul_of_nonneg_right hp' hs0.le]
  intro X hX
  obtain ⟨h, hn, hr, hh, hside⟩ := P.trigger hp hp' hs hs0 hw hX
  refine ⟨s-4*w, by nlinarith, by linarith, h, hn, hr, hh, ?_⟩
  intro u hu hu' hu'' v hv hv'
  have hcen := abs_le.mp (hX u hu (hu'.trans hr))
  have hv0 : 0 < |v| := (mul_pos (by positivity) (abs_pos.mpr hu)).trans_le hv
  have hh' := abs_le.mp (hX v (abs_pos.mp hv0) (hv'.trans (hu'.trans hr)))
  have hsides : sec (prim a) p v ≤ b*s ∨ (2-3*b)*s ≤ sec (prim a) p v := by
    rcases lt_or_ge H |u| with hgt|hl
    · exact .inl (P.far (hside.resolve_right (by linarith)) hv hgt p)
    · have hsh := sec_short ha P.exp_le hp hp' hs hu P.tall hl
      rw [show p*s/(4*H) = 8*w by rw [hw]; ring] at hsh
      exact P.near hp hp' hs hs0 hu (by rcases le_abs.mp hu'' with h|h <;> linarith) hv hv'
  rcases hsides with hl|hl
  · nlinarith [neg_le_abs (X v)]
  · nlinarith [le_abs_self (X v)]

end

section

variable {f g : ℝ → ℝ} {p h e t a b c r : ℝ}

lemma shape_exists (hb : 0 < b) (hb' : b < 1/100) :
    ∃ a H c : ℝ, Shape b a H c := by
  let c := 1/(b*b)
  have hc : 0 < c := by unfold c; positivity
  have hsl : ∀ᶠ a : ℝ in 𝓝[>] (0:ℝ), 1-b < b ^ a := by
    have hc' : Continuous (fun a : ℝ => b ^ a) := by fun_prop (disch := positivity)
    exact (hc'.continuousWithinAt.tendsto.eventually
      (lt_mem_nhds (by simp [hb] : 1-b < b ^ (0:ℝ))))
  have hsr : ∀ᶠ a : ℝ in 𝓝[>] (0:ℝ), (1+c) ^ a < 3/2 := by
    have hc' : Continuous (fun a : ℝ => (1+c) ^ a) := by fun_prop (disch := positivity)
    exact hc'.continuousWithinAt.tendsto.eventually
      (gt_mem_nhds (by norm_num : (1+c) ^ (0:ℝ) < 3/2))
  have hsm : ∀ᶠ a : ℝ in 𝓝[>] (0:ℝ), a < 1 :=
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one)
  obtain ⟨a, hl, hr, hle, ha⟩ := (hsl.and (hsr.and (hsm.and self_mem_nhdsWithin))).exists
  have hcc : b*b*c = 1 := by unfold c; field_simp
  have h0 : b*b ≤ b := by nlinarith
  have h1 : 1 ≤ b*c := hcc.symm.trans_le (mul_le_mul_of_nonneg_right h0 hc.le)
  have h2 : 1 ≤ c := by nlinarith
  exact ⟨a, 100*c, c, hb, hb', ha, hle.le, by linarith, by linarith, by linarith, hc,
    hcc.ge, hl.le, hr⟩

/-- Transfer across a change in width (either orientation) and height. -/
lemma Robust.rescale {X Y : ℝ → ℝ} {k d t' b' c' : ℝ}
    (H : Robust a t b c X) (hr : r ≠ 0) (hk : 0 < k)
    (ht : |r| * t ≤ t') (hb : k*b ≤ b') (hc : c' + d ≤ k*c)
    (hd : ∀ u : ℝ, u ≠ 0 → |u| ≤ t → |Y (r*u) - k*X u| ≤ d) :
    Robust a t' b' c' Y := by
  intro Z hZ
  let T (u : ℝ) := Z (r*u) / k
  have hr0 := abs_pos.mpr hr
  have sc (u : ℝ) : |T u| = |Z (r*u)| / k := by
    rw [show T u = _ from rfl, abs_div, abs_of_pos hk]
  have near (u : ℝ) (hu : u ≠ 0) (hu' : |u| ≤ t) : |T u - X u| ≤ c := by
    have hz := hZ (r*u) (mul_ne_zero hr hu)
      ((abs_mul r u).trans_le ((mul_le_mul_of_nonneg_left hu' hr0.le).trans ht))
    have h : |Z (r*u) - k*X u| ≤ k*c :=
      (abs_sub_le _ (Y (r*u)) _).trans ((add_le_add hz (hd u hu hu')).trans hc)
    unfold T
    rw [div_sub' (hk.ne'), abs_div, abs_of_pos hk, div_le_iff₀ hk, mul_comm c]
    simpa only [mul_comm k] using h
  obtain ⟨e, he, he', h, hn, h1, h2, hw⟩ := H T near
  rw [sc, le_div_iff₀ hk, mul_comm] at h2
  refine ⟨k*e, mul_pos hk he, (mul_lt_mul_of_pos_left he' hk).trans_le hb, r*h,
    mul_ne_zero hr hn, (abs_mul _ _).trans_le ((mul_le_mul_of_nonneg_left h1 hr0.le).trans ht),
    h2, ?_⟩
  intro u hu hu' hub v hv hv'
  obtain ⟨u, rfl⟩ : ∃ x, u = r*x := ⟨u/r, (mul_div_cancel₀ _ hr).symm⟩
  obtain ⟨v, rfl⟩ : ∃ x, v = r*x := ⟨v/r, (mul_div_cancel₀ _ hr).symm⟩
  rw [abs_mul, abs_mul, mul_le_mul_iff_right₀ hr0] at hu' hv'
  rw [abs_mul, abs_mul, mul_left_comm a, mul_le_mul_iff_right₀ hr0] at hv
  have hh : e ≤ |T u| := by rw [sc, le_div_iff₀ hk, mul_comm]; exact hub
  have hw' := hw u (right_ne_zero_of_mul hu) hu' hh v hv hv'
  rw [sc, le_div_iff₀ hk] at hw'
  linarith only [hw']

lemma Shape.all_peaks {H s : ℝ} (P : Shape b a H c)
    (hp : 0 < p) (hp' : p < 2) (hs : peak a p = s) (hs0 : 0 < s) :
    Robust (10*b) (32*H) 2 (tent p * s / (32*H)) (err (prim a) p) := by
  rcases le_total p 1 with hl|hl
  · rw [tent_left hp.le hl]
    exact (P.ramp hp hl hs hs0).widen le_rfl le_rfl (d := 0) (by linarith)
      fun u hu _ => by rw [err_eq _ _ hu, (prim_has P.exp_pos _).deriv, hs]; simp
  · have hsymm : tent p = 2-p := by rw [tent, min_eq_right (by linarith : 2-p ≤ p),
      max_eq_right (by linarith)]
    rw [hsymm]
    refine (P.ramp (by linarith : 0 < 2-p) (by linarith) ((peak_symm _ _).trans hs)
      hs0).rescale (r := -1) (k := 1) (d := 0) (by norm_num) zero_lt_one
        (by simp) (by norm_num) (by simp) ?_
    intro u hu _
    have href := sec_reflect P.exp_pos (2-p) hu
    rw [sub_sub_cancel] at href
    rw [err_eq _ _ (mul_ne_zero (by norm_num) hu), neg_one_mul,
      (prim_has P.exp_pos p).deriv, href, hs]
    simp

end

/-! ## A cell with affine ends -/

section

variable {f g : ℝ → ℝ} {p h e t a b c r : ℝ}

/-- A unit cell with matching affine collars. Its derivative either
supplies a negative increment or forces a good crossing inside the cell. -/
structure Cell (b μ c : ℝ) (F : ℝ → ℝ) : Prop where
  pos : 0 < μ
  upper : μ ≤ 1
  margin : 0 < c
  diff : Differentiable ℝ F
  smooth : Continuous (deriv F)
  bound : ∀ p, |deriv F p| ≤ 1
  left : ∀ p ≤ 1/10, F p = -μ*p
  right : ∀ p ≥ 9/10, F p = -μ*(p-1)
  strong : ∀ p, -μ/2 ≤ deriv F p →
    p ∈ Icc (1/3:ℝ) (2/3) ∧ Robust (10*b) (1/3) 2 c (err F p)

lemma cell_exists (hb : 0 < b) (hb' : b < 1/100) :
    ∃ μ c F, Cell b μ c F := by
  obtain ⟨a,H,C,P⟩ := shape_exists hb hb'
  have ha := P.exp_pos
  have hH := P.tall
  have hH0 : 0 < H := by linarith
  let L := 100*H
  have hL : 100 ≤ L := by unfold L; linarith
  have hL0 : 0 < L := by linarith
  let μ := prim a 2 / L
  have hμ : 0 < μ := div_pos (by
    linarith [prim_floor ha P.exp_le, prim_mono ha (show (1:ℝ) ≤ 2 by norm_num)]) hL0
  have hμ' : μ ≤ 1 := (div_le_one hL0).mpr ((prim_cap ha).trans (by linarith))
  let z (x : ℝ) := L*x - L/2 + 1
  let F (x : ℝ) := prim a (z x)/L - μ*x
  have hd (x : ℝ) : HasDerivAt F (peak a (z x) - μ) x := by
    have hz : HasDerivAt z L x := by
      simpa [z] using ((((hasDerivAt_id' x).const_mul L).sub_const (L/2)).add_const 1)
    simpa [Function.comp_def, Pi.sub_def, hL0.ne', F] using
      (((prim_has ha (z x)).comp x hz).div_const L).sub ((hasDerivAt_id' x).const_mul μ)
  have hF : deriv F = fun x => peak a (z x) - μ := funext fun x => (hd x).deriv
  have hsmall : ∀ᶠ x in 𝓝 (0:ℝ), peak a x < μ/2 :=
    (peak_cont ha).continuousAt.tendsto.eventually
      (gt_mem_nhds (by rw [peak_eq_zero ha (Or.inl le_rfl)]; exact half_pos hμ))
  obtain ⟨δ,hδ,hδ'⟩ := Metric.mem_nhds_iff.mp hsmall
  refine ⟨μ, δ*(μ/2)/(32*H), F, hμ, hμ', by positivity,
    fun x => (hd x).differentiableAt, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hF]
    have hc : Continuous z := by unfold z; fun_prop
    exact ((peak_cont ha).comp hc).sub continuous_const
  · intro p
    rw [hF]
    exact abs_le.mpr ⟨by linarith [peak_nn a (z p)], by linarith [peak_le ha (z p)]⟩
  · intro p hp
    have hz : z p ≤ 0 := by unfold z; nlinarith
    unfold F
    rw [prim_lo ha hz]; ring
  · intro p hp
    have hz : 2 ≤ z p := by unfold z; nlinarith
    unfold F μ
    rw [prim_hi ha hz]; ring
  · intro x hx
    rw [hF] at hx
    have hs : μ/2 ≤ peak a (z x) := by linarith
    have hs0 : 0 < peak a (z x) := by linarith
    have hz : 0 < z x ∧ z x < 2 := by
      by_contra! hn
      exact hs0.ne' (peak_eq_zero ha (or_iff_not_imp_left.mpr fun h => hn (not_le.mp h)))
    have ht : δ ≤ tent (z x) := by
      by_contra! ht
      have he : peak a (tent (z x)) < μ/2 :=
        hδ' (by simpa [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (tent_nn _)] using ht)
      rw [peak, tent_left (tent_nn _) (tent_le _)] at he
      exact he.not_ge hs
    constructor
    · unfold z at hz
      exact ⟨by apply le_of_mul_le_mul_left _ hL0; linarith,
        by apply le_of_mul_le_mul_left _ hL0; linarith⟩
    refine (P.all_peaks hz.1 hz.2 rfl hs0).rescale (r := 1/L) (k := 1) (d := 0)
      (by positivity) zero_lt_one ?_ (by norm_num) ?_ ?_
    · rw [abs_of_pos (by positivity : 0 < 1/L), div_mul_eq_mul_div, div_le_iff₀ hL0]
      unfold L; linarith
    · rw [add_zero, one_mul]
      exact div_le_div_of_nonneg_right
        (mul_le_mul ht hs (half_pos hμ).le (tent_nn _)) (by positivity)
    · intro u hu _
      rw [err_eq F x (mul_ne_zero (by positivity) hu), hF, err_eq _ _ hu,
        (prim_has ha _).deriv, one_mul]
      have he : z (x + 1/L*u) = z x + u := by unfold z; field_simp; ring
      unfold sec F
      rw [he]
      apply le_of_eq
      rw [abs_eq_zero]
      field_simp
      ring

end

/-! ## Uniform estimates on the unit interval -/

section

variable {f g : ℝ → ℝ} {p h e t a b c r : ℝ}

/-- Global C¹ regularity. -/
structure Smooth (f : ℝ → ℝ) : Prop where
  diff : Differentiable ℝ f
  cont : Continuous (deriv f)

lemma Smooth.add (hf : Smooth f) (hg : Smooth g) : Smooth (f+g) := by
  refine ⟨hf.diff.add hg.diff, ?_⟩
  rw [show deriv (f+g) = deriv f + deriv g from
    funext fun x => deriv_add (hf.diff x) (hg.diff x)]
  exact hf.cont.add hg.cont

lemma Smooth.mul (hf : Smooth f) (hg : Smooth g) : Smooth (f*g) := by
  refine ⟨hf.diff.mul hg.diff, ?_⟩
  rw [show deriv (f*g) = deriv f * g + f * deriv g from
    funext fun x => deriv_mul (hf.diff x) (hg.diff x)]
  exact (hf.cont.mul hg.diff.continuous).add (hf.diff.continuous.mul hg.cont)

lemma Smooth.scale (hf : Smooth f) (k : ℝ) : Smooth (fun x => k*f x) := by
  refine ⟨hf.diff.const_mul _, ?_⟩
  rw [show deriv (fun x => k*f x) = fun x => k*deriv f x from
    funext fun x => deriv_const_mul _ (hf.diff x)]
  exact hf.cont.const_mul _

lemma Smooth.zero : Smooth (fun _ : ℝ => (0:ℝ)) :=
  ⟨differentiable_const 0, by simp [continuous_const]⟩

def unitSeg := Icc (0:ℝ) 1

lemma segment_point (hp : p ∈ unitSeg) (hh : |h| ≤ 1) {x : ℝ}
    (h1 : min p (p+h) ≤ x) (h2 : x ≤ max p (p+h)) :
    x ∈ Icc (-1:ℝ) 2 ∧ dist x p ≤ |h| := by
  have hu := abs_le.mp hh
  obtain ⟨hp1,hp2⟩ := hp
  have hx : dist x p ≤ |h| := by
    rw [Real.dist_eq,abs_le]
    have hm := le_abs_self h
    have hn := neg_le_abs h
    rw [min_le_iff] at h1
    rw [le_max_iff] at h2
    constructor <;> rcases h1 with h1|h1 <;> rcases h2 with h2|h2 <;> linarith
  refine ⟨?_,hx⟩
  rw [Real.dist_eq, abs_le] at hx
  exact ⟨by linarith,by linarith⟩

lemma Smooth.small (hf : Smooth f) (he : 0 < e) :
    ∃ r > (0:ℝ), r ≤ 1 ∧ ∀ p ∈ unitSeg, ∀ h : ℝ, h ≠ 0 → |h| ≤ r → |err f p h| ≤ e := by
  have hu := isCompact_Icc.uniformContinuousOn_of_continuous
    (hf.cont.continuousOn (s := Icc (-1:ℝ) 2))
  obtain ⟨d,hd,H⟩ := Metric.uniformContinuousOn_iff.mp hu e he
  refine ⟨min 1 (d/2),by positivity,min_le_left _ _,?_⟩
  intro p hp h hn hh
  obtain ⟨x,hx,hx',heq⟩ := sec_mvt hf.diff p hn
  obtain ⟨hl,hr⟩ := le_min_iff.mp hh
  obtain ⟨h1,h2⟩ := segment_point hp hl hx hx'
  have hp' : p ∈ Icc (-1:ℝ) 2 := ⟨by linarith [hp.1],by linarith [hp.2]⟩
  rw [err_eq _ _ hn,heq,← Real.dist_eq]
  exact (H x h1 p hp' (by linarith)).le

end

/-! ## Periodization -/

section

variable {f g : ℝ → ℝ} {p h e t a b c r : ℝ}

variable {F : ℝ → ℝ} {μ x d : ℝ}

def grid (d x : ℝ) := (⌊x/d⌋ : ℝ)*d

lemma grid_mem (hd : 0 < d) (x : ℝ) : x ∈ Ico (grid d x) (grid d x+d) := by
  unfold grid
  refine ⟨(le_div_iff₀ hd).mp (Int.floor_le _), ?_⟩
  have := (div_lt_iff₀ hd).mp (Int.lt_floor_add_one (x/d))
  simpa only [add_mul, one_mul] using this

lemma grid_same (hd : 0 < d) (hy : p ∈ Ico (grid d x) (grid d x+d)) :
    grid d p = grid d x := by
  have H : ⌊p/d⌋ = ⌊x/d⌋ := by
    unfold grid at hy
    rw [Int.floor_eq_iff]
    exact ⟨(le_div_iff₀ hd).mpr hy.1,
      (div_lt_iff₀ hd).mpr (by simpa only [add_mul,one_mul] using hy.2)⟩
  unfold grid
  rw [H]

lemma near_grid (hd : 0 < d) (x : ℝ) :
    ∀ᶠ y in 𝓝 x, x ∈ Icc (grid d y) (grid d y + d) := by
  let k : ℤ := ⌊x/d⌋
  have hc : Continuous (fun y : ℝ => y / d) := continuous_id.div_const _
  have hu : ∀ᶠ y in 𝓝 x, y/d < (k : ℝ) + 1 :=
    hc.continuousAt.tendsto.eventually (gt_mem_nhds (Int.lt_floor_add_one _))
  have hl : (k : ℝ) ≤ x/d := Int.floor_le _
  rcases hl.eq_or_lt with he|he
  · have hll : ∀ᶠ y in 𝓝 x, ((k-1:ℤ) : ℝ) < y/d :=
      hc.continuousAt.tendsto.eventually (lt_mem_nhds (by
        change ((k-1:ℤ):ℝ) < x/d
        push_cast
        linarith))
    filter_upwards [hu,hll] with y hy hy'
    have hy1 : ⌊y/d⌋ < k + 1 := Int.floor_lt.mpr (by simpa using hy)
    have hy2 := Int.le_floor.mpr hy'.le
    have h1 : (⌊y/d⌋ : ℝ) ≤ (k:ℝ) := by exact_mod_cast (by omega : ⌊y/d⌋ ≤ k)
    have h2 : (k:ℝ) ≤ (⌊y/d⌋ : ℝ) + 1 :=
      by exact_mod_cast (by omega : k ≤ ⌊y/d⌋+1)
    refine ⟨(le_div_iff₀ hd).mp (h1.trans hl), ?_⟩
    have := (div_le_iff₀ hd).mp (he.ge.trans h2)
    simpa only [grid,add_mul,one_mul] using this
  · have hll : ∀ᶠ y in 𝓝 x, (k:ℝ) < y/d :=
      hc.continuousAt.tendsto.eventually (lt_mem_nhds he)
    filter_upwards [hu,hll] with y hy hy'
    have hy1 : ⌊y/d⌋ = k := Int.floor_eq_iff.mpr ⟨hy'.le,hy⟩
    have hy2 : grid d y = grid d x := by unfold grid; rw [hy1]
    rw [hy2]
    exact ⟨(grid_mem hd x).1, (grid_mem hd x).2.le⟩

def fit (F : ℝ → ℝ) (l d x : ℝ) := d * F ((x-l)/d)
def train (F : ℝ → ℝ) (d x : ℝ) := fit F (grid d x) d x

lemma Cell.fit_has (C : Cell b μ c F) (hd : 0 < d) (l x : ℝ) :
    HasDerivAt (fit F l d) (deriv F ((x-l)/d)) x := by
  have hg := (((hasDerivAt_id' x).sub_const l).div_const d)
  have hh := (((C.diff ((x-l)/d)).hasDerivAt.comp x hg).const_mul d)
  have hcancel (u : ℝ) : d * (u * (1/d)) = u := by field_simp
  rw [hcancel] at hh
  exact hh

lemma Cell.size (C : Cell b μ c F) (hx : x ∈ Icc (0:ℝ) 1) : |F x| ≤ 1 := by
  have hz : F 0 = 0 := by rw [C.left 0 (by norm_num)]; ring
  rcases hx.1.eq_or_lt with he|he
  · simp [← he, hz]
  have hh := sec_bound C.diff he.ne' C.bound 0
  rw [sec, zero_add, hz, sub_zero, abs_div, abs_of_pos he, div_le_iff₀ he, one_mul] at hh
  exact hh.trans hx.2

lemma Cell.local_eq (C : Cell b μ c F) (hd : 0 < d) (x : ℝ) :
    train F d =ᶠ[𝓝 x] fit F (grid d x) d := by
  obtain ⟨h1,h2⟩ := grid_mem hd x
  rcases h1.eq_or_lt with h|h
  · filter_upwards [near_grid hd x, Metric.ball_mem_nhds x
      (show 0 < d/10 by positivity)] with y hy hr
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hr
    rw [train]
    rcases hy.2.eq_or_lt with he|he
    · have hl : (y-grid d x)/d ≤ 1/10 := (div_le_iff₀ hd).mpr (by linarith)
      have hrr : 9/10 ≤ (y-grid d y)/d := (le_div_iff₀ hd).mpr (by linarith)
      unfold fit
      rw [C.right _ hrr,C.left _ hl,h,he]
      field_simp
      ring
    · rw [← grid_same hd (show x ∈ Ico (grid d y) (grid d y+d) from ⟨hy.1,he⟩)]
  · filter_upwards [Ioo_mem_nhds h h2] with y hy
    rw [train,grid_same hd (show y ∈ Ico (grid d x) (grid d x+d) from ⟨hy.1.le,hy.2⟩)]

end

section

variable {f g : ℝ → ℝ} {p h e t a b c r : ℝ}

variable {F : ℝ → ℝ} {μ x d : ℝ}

lemma Cell.train_der (C : Cell b μ c F) (hd : 0 < d) (x : ℝ) :
    deriv (train F d) x = deriv F ((x-grid d x)/d) :=
  (C.local_eq hd x).deriv_eq.trans (C.fit_has hd _ _).deriv

lemma Cell.train_smooth (C : Cell b μ c F) (hd : 0 < d) : Smooth (train F d) := by
  constructor
  · intro x
    exact ((C.fit_has hd _ _).congr_of_eventuallyEq (C.local_eq hd x)).differentiableAt
  · refine continuous_iff_continuousAt.mpr fun x => ?_
    have hc (l : ℝ) : Continuous (deriv (fit F l d)) := by
      rw [show deriv (fit F l d) = fun y => deriv F ((y-l)/d) from
        funext fun y => (C.fit_has hd _ _).deriv]
      exact C.smooth.comp (by fun_prop)
    exact (hc _).continuousAt.congr_of_eventuallyEq (C.local_eq hd x).deriv

lemma Cell.train_size (C : Cell b μ c F) (hd : 0 < d) (x : ℝ) : |train F d x| ≤ d := by
  have hm := grid_mem hd x
  have hy : (x-grid d x)/d ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hm.1) hd.le,(div_le_one hd).mpr (by linarith [hm.2])⟩
  rw [train,fit,abs_mul,abs_of_pos hd]
  exact mul_le_of_le_one_right hd.le (C.size hy)

lemma Cell.train_hit (C : Cell b μ c F) (hd : 0 < d)
    (hx : -μ/2 ≤ deriv (train F d) x) :
    Robust (10*b) d 2 c (err (train F d) x) := by
  let y := (x-grid d x)/d
  rw [C.train_der hd] at hx
  obtain ⟨hy,H⟩ := C.strong y hx
  refine H.rescale (r := d) (k := 1) (d := 0) hd.ne' zero_lt_one
    (by rw [abs_of_pos hd]; linarith) (by norm_num) (by simp) ?_
  intro u hu hub
  rw [err_eq _ _ (mul_ne_zero hd.ne' hu), err_eq _ _ hu, C.train_der hd, one_mul]
  have heq : x + d*u - grid d x = d * (y+u) := by unfold y; field_simp; ring
  have hin : x + d*u ∈ Icc (grid d x) (grid d x + d) := by
    have hy1 : 0 ≤ y+u := by linarith [hy.1,(abs_le.mp hub).1]
    have hy2 : y+u ≤ 1 := by linarith [hy.2,(abs_le.mp hub).2]
    have hh := mul_nonneg hd.le hy1
    have hh' := mul_le_of_le_one_right hd.le hy2
    exact ⟨by linarith,by linarith⟩
  have hfit : train F d (x+d*u) = fit F (grid d x) d (x+d*u) := by
    have hc := isClosed_eq (C.train_smooth hd).diff.continuous
      (show Continuous (fit F (grid d x) d) from
        continuous_iff_continuousAt.mpr fun y => (C.fit_has hd _ _).continuousAt)
    have hh := closure_minimal
      (show Ico (grid d x) (grid d x+d) ⊆
        {y | train F d y = fit F (grid d x) d y} from
          fun y hy => by
            change train F d y = fit F (grid d x) d y
            rw [train, grid_same hd hy]) hc
    rw [closure_Ico (by linarith : grid d x ≠ grid d x+d)] at hh
    exact hh hin
  have hs : sec (train F d) x (d*u) = sec F y u := by
    unfold sec
    rw [hfit, train, fit, fit, heq, mul_div_cancel_left₀ _ hd.ne']
    change (d*F (y+u)-d*F y)/(d*u) = _
    field_simp
  rw [hs]
  change |(sec F y u - deriv F y) - (sec F y u - deriv F y)| ≤ 0
  simp

end

/-! ## Slow variation across comparable radii -/

section

variable {f g : ℝ → ℝ} {p h e t a b c r : ℝ}

variable {Z : Set ℝ} {d ε x z : ℝ}

/-- A narrow bump with unit derivative at its center. -/
def spike (d z x : ℝ) := d * prim 1 (1+(x-z)/d)
def tip (d z x : ℝ) := peak 1 (1+(x-z)/d)

lemma spike_has (hd : 0 < d) (z x : ℝ) : HasDerivAt (spike d z) (tip d z x) x := by
  have h := ((((hasDerivAt_id' x).sub_const z).div_const d).const_add 1)
  have h' := (((prim_has one_pos _).comp x h).const_mul d)
  have hcancel (u : ℝ) : d * (u * (1/d)) = u := by field_simp
  rw [hcancel] at h'
  exact h'

lemma tip_off (hd : 0 < d) (h : d ≤ |x-z|) : tip d z x = 0 := by
  unfold tip
  apply peak_eq_zero one_pos
  rcases le_abs.mp h with h|h
  · right
    have : 1 ≤ (x-z)/d := (le_div_iff₀ hd).mpr (by linarith)
    linarith
  · left
    have : (x-z)/d ≤ -1 := (div_le_iff₀ hd).mpr (by linarith)
    linarith

/-- One layer puts a dip of depth t at every prescribed point.
Its primitive can be made uniformly as small as desired. -/
lemma layer (hZ : Z.Finite) (ht : 0 < t) (he : 0 < ε) :
    ∃ f, Smooth f ∧ (∀ x, |f x| ≤ ε) ∧ (∀ x, deriv f x ∈ Icc (-t) 0) ∧
      ∀ x ∈ Z, deriv f x = -t := by
  classical
  let s := hZ.toFinset
  have hz (x : ℝ) : x ∈ s ↔ x ∈ Z := hZ.mem_toFinset
  have sep : ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ x ∈ Z, ∀ y ∈ Z, x ≠ y → d+d ≤ |x-y| := by
    refine (eventually_all_finite hZ).mpr fun x _ => (eventually_all_finite hZ).mpr fun y _ => ?_
    by_cases h : x = y
    · simp [h]
    have ha := abs_pos.mpr (sub_ne_zero.mpr h)
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (half_pos ha))] with d hd _
    linarith
  have hs : ∀ᶠ d : ℝ in 𝓝[>] 0, (s.card:ℝ)*(t*(2*d)) ≤ ε := by
    have hc : Continuous (fun d : ℝ => (s.card:ℝ)*(t*(2*d))) := by fun_prop
    exact hc.continuousWithinAt.eventually (ge_mem_nhds (by simpa using he))
  obtain ⟨d,hsep,hsize,hd⟩ := (sep.and (hs.and self_mem_nhdsWithin)).exists
  have hd' : 0 < d := hd
  let f := fun x => ∑ z ∈ s, -t * spike d z x
  let G := fun x => ∑ z ∈ s, -t * tip d z x
  have hf (x : ℝ) : HasDerivAt f (G x) x :=
    HasDerivAt.fun_sum (A := fun z y => -t * spike d z y)
      fun z _ => (spike_has hd' z x).const_mul (-t)
  have hf' : deriv f = G := funext fun x => (hf x).deriv
  have hG (x z : ℝ) (hz' : z ∈ Z) (hx : |x-z| < d) : G x = -t*tip d z x := by
    apply Finset.sum_eq_single_of_mem z ((hz z).mpr hz')
    intro y hy hyz
    have hh := hsep y ((hz y).mp hy) z hz' hyz
    have hh' := abs_sub_le y x z
    rw [abs_sub_comm y x] at hh'
    rw [tip_off hd' (show d ≤ |x-y| by linarith),mul_zero]
  refine ⟨f,⟨fun x => (hf x).differentiableAt,?_⟩,?_,?_,?_⟩
  · rw [hf']
    apply continuous_finsetSum
    intro z _
    exact continuous_const.mul ((peak_cont one_pos).comp
      (show Continuous (fun x : ℝ => 1+(x-z)/d) by fun_prop))
  · intro x
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _z ∈ s, t*(2*d) := by
        refine Finset.sum_le_sum fun z _ => ?_
        rw [abs_mul,abs_neg,abs_of_pos ht,spike,abs_mul,abs_of_pos hd',
          abs_of_nonneg (prim_bounds one_pos _).1]
        apply mul_le_mul_of_nonneg_left _ ht.le
        rw [mul_comm 2]
        exact mul_le_mul_of_nonneg_left
          ((prim_bounds one_pos _).2.trans (prim_cap one_pos)) hd'.le
      _ ≤ ε := by simpa only [Finset.sum_const,nsmul_eq_mul] using hsize
  · intro x
    rw [hf']
    by_cases h : ∃ z ∈ Z, |x-z| < d
    · obtain ⟨z,hz',hl⟩ := h
      rw [hG x z hz' hl]
      have h₁ : 0 ≤ tip d z x := peak_nn _ _
      have h₂ : tip d z x ≤ 1 := peak_le one_pos _
      exact ⟨by nlinarith,by nlinarith⟩
    · have h0 : G x = 0 := by
        apply Finset.sum_eq_zero
        intro z hz'
        rw [tip_off hd' (le_of_not_gt fun h' => h ⟨z,(hz z).mp hz',h'⟩),mul_zero]
      rw [h0]
      exact ⟨by linarith,le_rfl⟩
  · intro x hx
    rw [hf',hG x x hx (by simpa using hd')]
    norm_num [tip,peak,tent]

end

section

variable {f g : ℝ → ℝ} {p h e t a b c r : ℝ}

variable {Z : Set ℝ} {μ δ ε q u v : ℝ}

def Calm (f : ℝ → ℝ) (b ε : ℝ) : Prop :=
  ∀ p ∈ unitSeg, ∀ u v : ℝ, u ≠ 0 → 10*b*|u| ≤ |v| → |v| ≤ |u| →
    |sec f p u - sec f p v| ≤ ε

lemma sec_sum (f g : ℝ → ℝ) (p h : ℝ) :
    sec (f+g) p h = sec f p h + sec g p h := by
  simp only [sec, Pi.add_apply]
  ring

lemma sec_tiny (hval : ∀ x, |f x| ≤ ε*q/2) (he : 0 < ε) (p : ℝ)
    (hh : h ≠ 0) (hq : q ≤ |h|) : |sec f p h| ≤ ε := by
  rw [sec,abs_div,div_le_iff₀ (abs_pos.mpr hh)]
  exact (abs_sub _ _).trans (by linarith [hval (p+h),hval p,mul_le_mul_of_nonneg_left hq he.le])

/-- Adding small layers at sufficiently separated scales allows a large total
change of the derivative but little change of secants at comparable radii. -/
lemma calm_layer (hf : Smooth f) (hcalm : Calm f b a)
    (hb : 0 < b) (he : 0 < ε) (hval : 0 < q) (hZ : Z.Finite)
    (ht : 0 < t) (ht' : t ≤ a/4) (ha : 0 < a) :
    ∃ g, Smooth g ∧ (∀ x, |g x| ≤ q) ∧ (∀ x, deriv g x ∈ Icc (-t) 0) ∧
      (∀ x ∈ Z, deriv g x = -t) ∧ Calm (f+g) b (a+ε) := by
  obtain ⟨r,hr,_,hsmall⟩ := hf.small (show 0 < a/4 by positivity)
  obtain ⟨g,hg,H,B,E⟩ := layer hZ ht (show 0 < min q (ε/2*(b*r)/2) by positivity)
  have bound (x : ℝ) : |deriv g x| ≤ t := by
    have hx := B x
    exact abs_le.mpr ⟨hx.1,hx.2.trans ht.le⟩
  refine ⟨g,hg,fun x => (H x).trans (min_le_left _ _),B,E,?_⟩
  intro p hp u v hn hv hv'
  have hv0 : v ≠ 0 :=
    abs_pos.mp ((mul_pos (by positivity) (abs_pos.mpr hn)).trans_le hv)
  rw [sec_sum,sec_sum,add_sub_add_comm]
  apply (abs_add_le _ _).trans
  rcases le_total |u| r with hu|hu
  · have h1 := abs_le.mp (hsmall p hp u hn hu)
    have h2 := abs_le.mp (hsmall p hp v hv0 (hv'.trans hu))
    rw [err_eq f p hn] at h1
    rw [err_eq f p hv0] at h2
    apply (add_le_add (show |sec f p u-sec f p v| ≤ a/2 from
      abs_le.mpr ⟨by linarith,by linarith⟩) (abs_sub _ _)).trans
    linarith [sec_bound hg.diff hn bound p,sec_bound hg.diff hv0 bound p]
  · have hr' : b*r ≤ |v| := by nlinarith [abs_pos.mpr hn]
    have aux {h : ℝ} := sec_tiny (h := h) (q := b*r) (ε := ε/2)
      (fun x => (H x).trans (min_le_right _ _)) (half_pos he) p
    have h1 := aux hn (hr'.trans hv')
    have h2 := aux hv0 hr'
    exact add_le_add (hcalm p hp u v hn hv hv') ((abs_sub _ _).trans (by linarith))

lemma background (hb : 0 < b) (hZ : Z.Finite) (hm : 0 < μ) (he : 0 < ε) (hq : 0 < q) :
    ∃ f, Smooth f ∧ (∀ x, |f x| ≤ q) ∧ (∀ x, deriv f x ∈ Icc (-μ) 0) ∧
      (∀ x ∈ Z, deriv f x = -μ) ∧ Calm f b ε := by
  obtain ⟨n,hn⟩ := exists_nat_gt (8*μ/ε)
  have h0 : (0:ℝ) < n := lt_trans (by positivity) hn
  let t := μ/n
  let v := q/n
  let w := ε/(2*n)
  have ht : 0 < t := by unfold t; positivity
  have hv : 0 < v := by unfold v; positivity
  have hw : 0 < w := by unfold w; positivity
  have ht' : t ≤ ε/8 := by
    unfold t
    rw [div_le_iff₀ h0]
    linarith [(div_lt_iff₀ he).mp hn]
  have aux (j : ℕ) : ∃ f, Smooth f ∧ (∀ x, |f x| ≤ j*v) ∧
      (∀ x, deriv f x ∈ Icc (-(j*t)) 0) ∧ (∀ x ∈ Z, deriv f x = -(j*t)) ∧
      Calm f b (ε/2+j*w) := by
    induction j with
    | zero =>
      refine ⟨_,Smooth.zero,by simp,by simp,by simp,?_⟩
      intro p _ u v _ _ _
      simpa [sec] using (half_pos he).le
    | succ j ih =>
      obtain ⟨f,hf,h1,h2,h3,h4⟩ := ih
      have hnn := mul_nonneg (Nat.cast_nonneg (α := ℝ) j) hw.le
      obtain ⟨g,hg,hg1,hg2,hg3,hg4⟩ := calm_layer hf h4 hb hw hv hZ ht
        (by linarith) (by linarith)
      refine ⟨_,hf.add hg,?_,?_,?_,?_⟩
      · intro x
        rw [Pi.add_apply]
        push_cast
        exact (abs_add_le _ _).trans (by linarith [h1 x,hg1 x])
      · intro x
        rw [deriv_add (hf.diff x) (hg.diff x)]
        push_cast
        exact ⟨by linarith [(h2 x).1,(hg2 x).1],by linarith [(h2 x).2,(hg2 x).2]⟩
      · intro x hx
        rw [deriv_add (hf.diff x) (hg.diff x),h3 x hx,hg3 x hx]
        push_cast
        ring
      · convert hg4 using 1
        push_cast
        ring
  have hh := aux n
  rw [show (n:ℝ)*v = q by unfold v; field_simp,
    show (n:ℝ)*t = μ by unfold t; field_simp,
    show ε/2+(n:ℝ)*w = ε by unfold w; field_simp; ring] at hh
  exact hh

end

/-! ## Switching between active and settled regions -/

section

variable {f g : ℝ → ℝ} {p h e t a b c r : ℝ}

variable {K V U : Set ℝ} {M : ℝ → ℝ} {μ : ℝ}

/-- A finite set of boundary points suffices between the compact set
where work is needed and the open set where accumulated bounds are valid. -/
lemma between (hK : IsCompact K) (hV : IsOpen V) (h : K ⊆ V) :
    ∃ U : Set ℝ, K ⊆ U ∧ closure U ⊆ V ∧ (frontier U).Finite := by
  classical
  have hn (x : K) : ∃ r > (0:ℝ), Icc (x.val-r) (x.val+r) ⊆ V := by
    obtain ⟨d,hd,hB⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds (h x.property))
    refine ⟨d/2,by positivity,fun y hy => hB ?_⟩
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    exact ⟨by linarith [hy.1],by linarith [hy.2]⟩
  choose r hr hcv using hn
  let D := fun x : K => Ioo (x.val-r x) (x.val+r x)
  have hD (x : K) : closure (D x) = Icc (x.val-r x) (x.val+r x) :=
    closure_Ioo (by linarith [hr x])
  obtain ⟨s,hs⟩ := hK.elim_finite_subcover D (fun _ => isOpen_Ioo) (by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,sub_lt_self _ (hr _),lt_add_of_pos_right _ (hr _)⟩)
  let U := ⋃ x ∈ s, D x
  have ho : IsOpen U := isOpen_biUnion (fun _ _ => isOpen_Ioo)
  have heq : closure U = ⋃ x ∈ s, closure (D x) := s.finite_toSet.closure_biUnion D
  refine ⟨U,hs,?_,?_⟩
  · rw [heq]
    exact iUnion₂_subset fun x _ => (hD x).subset.trans (hcv x)
  · have hf : Set.Finite (⋃ x ∈ s, frontier (D x)) := by
      apply s.finite_toSet.biUnion
      intro x _
      rw [show D x = Ioo (x.val-r x) (x.val+r x) from rfl,frontier_Ioo (by linarith [hr x])]
      exact (finite_singleton _).insert _
    apply Set.Finite.subset hf
    intro y hy
    rw [frontier,ho.interior_eq,heq] at hy
    obtain ⟨x,hx,hxy⟩ := mem_iUnion₂.mp hy.1
    exact mem_iUnion₂.mpr ⟨x,hx,hxy,fun hi =>
      hy.2 (mem_iUnion₂.mpr ⟨x,hx,interior_subset hi⟩)⟩

/-- The envelope is zero outside U. Inside, the trough of the sum of
the slow derivative and the modulated cell is fixed at minus μ. -/
lemma mask (hm : 0 < μ) (hM : Smooth M) (hr : ∀ x, deriv M x ∈ Icc (-μ) 0)
    (hf : ∀ x ∈ frontier U, deriv M x = -μ) :
    ∃ A : ℝ → ℝ, Continuous A ∧ (∀ x, A x ∈ Icc (0:ℝ) 1) ∧
      (∀ x ∈ U, deriv M x = μ*A x - μ) ∧ (∀ x ∉ U, A x = 0) := by
  classical
  let A (x : ℝ) := if x ∈ U then (deriv M x + μ)/μ else 0
  refine ⟨A,?_,?_,?_,?_⟩
  · exact continuous_if (fun x hx => by simp [hf x hx])
      ((hM.cont.add continuous_const).div_const _).continuousOn continuousOn_const
  · intro x
    unfold A
    split
    · exact ⟨div_nonneg (by linarith [(hr x).1]) hm.le,
        (div_le_one hm).mpr (by linarith [(hr x).2])⟩
    · exact ⟨le_rfl,zero_le_one⟩
  · intro x hx
    simp [A,hx]
    field_simp
    ring
  · exact fun x hx => by simp [A,hx]

end

section

variable {f g : ℝ → ℝ} {p h e t a b c r : ℝ}

variable {A B M P : ℝ → ℝ} {ε z L : ℝ}

/-- Use an average of a continuous envelope, so the multiplier is C¹
with bounded derivative, while staying close to the envelope on [0,1]. -/
lemma average (hA : Continuous A) (hA' : ∀ x, A x ∈ Icc (0:ℝ) 1)
    (hz : 0 < z) :
    ∃ B L, Smooth B ∧ 0 < L ∧ (∀ x, |B x| ≤ 1) ∧
      (∀ x, |deriv B x| ≤ L) ∧ ∀ x ∈ unitSeg, |B x - A x| ≤ z := by
  let G (x : ℝ) := ∫ u in (0:ℝ)..x, A u
  have H (x : ℝ) : HasDerivAt G (A x) x :=
    intervalIntegral.integral_hasDerivAt_right (hA.intervalIntegrable _ _)
      hA.aestronglyMeasurable.stronglyMeasurableAtFilter hA.continuousAt
  have hG : deriv G = A := funext fun x => (H x).deriv
  have hG' : Smooth G :=
    ⟨fun x => (H x).differentiableAt,by rw [hG]; exact hA⟩
  obtain ⟨d,hd,_,hs⟩ := hG'.small hz
  let B (x : ℝ) := (G (x+d) - G x)/d
  have hb (x : ℝ) : HasDerivAt B ((A (x+d)-A x)/d) x := by
    have hh := (((H (x+d)).comp x ((hasDerivAt_id' x).add_const d)).sub (H x)).div_const d
    rw [mul_one] at hh
    exact hh
  have hB : deriv B = fun x => (A (x+d)-A x)/d := funext fun x => (hb x).deriv
  refine ⟨B,1/d,⟨fun x => (hb x).differentiableAt,?_⟩,by positivity,?_,?_,?_⟩
  · rw [hB]
    exact ((hA.comp (continuous_id.add continuous_const)).sub hA).div_const _
  · intro x
    apply sec_bound hG'.diff hd.ne' _ x
    intro y
    rw [hG,abs_of_nonneg (hA' y).1]
    exact (hA' y).2
  · intro x
    rw [hB,abs_div,abs_of_pos hd]
    exact div_le_div_of_nonneg_right
      (abs_le.mpr ⟨by linarith [(hA' (x+d)).1,(hA' x).2],
        by linarith [(hA' (x+d)).2,(hA' x).1]⟩) hd.le
  · intro x hx
    have ht := hs x hx d hd.ne' (abs_of_pos hd).le
    rw [err_eq _ _ hd.ne',hG] at ht
    exact ht

lemma mod_der (hM : Smooth M) (hB : Smooth B) (hP : Smooth P)
    (hL : 0 < L) (hL' : ∀ x, |deriv B x| ≤ L) (hp : ∀ x, |P x| ≤ r)
    (hp' : ∀ x, |deriv P x| ≤ 1) (hx : |B p - a| ≤ z) (hr : L*r ≤ z) :
    |deriv (M+B*P) p - (deriv M p + a*deriv P p)| ≤ 2*z := by
  rw [deriv_add (hM.diff p) ((hB.mul hP).diff p),deriv_mul (hB.diff p) (hP.diff p),
    add_sub_add_left_eq_sub,add_sub_assoc,← sub_mul]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,two_mul]
  exact add_le_add ((mul_le_mul (hL' p) (hp p) (abs_nonneg _) hL.le).trans hr)
    ((mul_le_of_le_one_right (abs_nonneg _) (hp' p)).trans hx)

lemma mod_sec (hB : Smooth B) (hP : Smooth P)
    (hL : 0 < L) (hL' : ∀ x, |deriv B x| ≤ L) (hp : ∀ x, |P x| ≤ r)
    (hp' : ∀ x, |deriv P x| ≤ 1) (hx : |B p - a| ≤ z) (hr : L*r ≤ z)
    (hh : h ≠ 0) :
    |sec (M+B*P) p h - (sec M p h + a*sec P p h)| ≤ 2*z := by
  rw [sec_sum, add_sub_add_left_eq_sub,
    show sec (B*P) p h - a*sec P p h =
      sec B p h * P (p+h) + (B p-a)*sec P p h by simp only [sec,Pi.mul_apply]; ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,two_mul]
  exact add_le_add ((mul_le_mul (sec_bound hB.diff hh hL' p) (hp _) (abs_nonneg _) hL.le).trans hr)
    ((mul_le_of_le_one_right (abs_nonneg _) (sec_bound hP.diff hh hp' p)).trans hx)

end

/-! ## The continuously differentiable wave -/

section

variable {f g : ℝ → ℝ} {p h e t a b c r : ℝ}

variable {U : Set ℝ} {W F : ℝ → ℝ} {μ τ q : ℝ}

/-- On the chosen region the derivative either drops or produces a
crossing. Outside it, the new secant slopes change slowly at comparable
radii. The long secants are small everywhere. -/
structure Wave (U : Set ℝ) (b μ c q τ : ℝ) (W : ℝ → ℝ) : Prop where
  smooth : Smooth W
  size : ∀ x, |W x| ≤ τ*q/2
  bound : ∀ x, |deriv W x| ≤ 4
  side : ∀ p ∈ unitSeg, p ∉ U → ∀ u v : ℝ, u ≠ 0 → 10*b*|u| ≤ |v| → |v| ≤ |u| →
    |sec W p u - sec W p v| ≤ τ
  core : ∀ p ∈ unitSeg, p ∈ U → -μ/4 ≤ deriv W p →
    Robust (10*b) q 2 (c*μ/8) (err W p)

/-- The slow background reaches the full negative offset on the finite
boundary. This lets the multiplier of a much faster wave go to zero
continuously while keeping the bottom of the derivative fixed inside. -/
lemma shape_wave (C : Cell b μ c F) (hb : 0 < b) (hf : (frontier U).Finite)
    (hq : 0 < q) (ht : 0 < τ) : ∃ W, Wave U b μ c q τ W := by
  have hm := C.pos
  have hc := C.margin
  let z := min (τ/16) (min (μ/32) (c*μ/64))
  have hz : 0 < z := by unfold z; positivity
  have hz1 : z ≤ τ/16 := min_le_left _ _
  have hz2 : z ≤ μ/32 ∧ z ≤ c*μ/64 := le_min_iff.mp (min_le_right _ _)
  obtain ⟨M,hM,hM0,hM1,hM2,hM3⟩ :=
    background hb hf hm (half_pos ht) (show 0 < τ*q/4 by positivity)
  obtain ⟨A,hA,hA1,hA2,hA3⟩ := mask hm hM hM1 hM2
  obtain ⟨B,L,hB,hL,hB0,hB1,hB2⟩ := average hA hA1 hz
  obtain ⟨s,hs,_,hsmall⟩ := hM.small hz
  let d := min (min s q) (min (z/L) (τ*q/4))
  have hd : 0 < d := by unfold d; positivity
  have hd1 : d ≤ s ∧ d ≤ q := le_min_iff.mp (min_le_left _ _)
  have hd2 : d ≤ z/L ∧ d ≤ τ*q/4 := le_min_iff.mp (min_le_right _ _)
  have hL2 : L*d ≤ z := by rw [mul_comm]; exact (le_div_iff₀ hL).mp hd2.1
  let P := train F d
  have hP : Smooth P := C.train_smooth hd
  have hP0 : ∀ x, |P x| ≤ d := C.train_size hd
  have hP1 (x : ℝ) : |deriv P x| ≤ 1 := by
    unfold P
    rw [C.train_der hd]
    exact C.bound _
  let W := M+B*P
  have hder (x : ℝ) (hx : x ∈ unitSeg) :
      |deriv W x - (deriv M x+A x*deriv P x)| ≤ 2*z :=
    mod_der hM hB hP hL hB1 hP0 hP1 (hB2 x hx) hL2
  have hsec (x : ℝ) (hx : x ∈ unitSeg) (u : ℝ) (hu : u ≠ 0) :
      |sec W x u - (sec M x u + A x*sec P x u)| ≤ 2*z :=
    mod_sec hB hP hL hB1 hP0 hP1 (hB2 x hx) hL2 hu
  refine ⟨W,hM.add (hB.mul hP),?_,?_,?_,?_⟩
  · intro x
    apply (abs_add_le (M x) (B x*P x)).trans
    rw [abs_mul]
    have h1 := mul_le_of_le_one_left (abs_nonneg (P x)) (hB0 x)
    linarith [hM0 x,hP0 x,hd2.2]
  · intro x
    unfold W
    rw [deriv_add (hM.diff x) ((hB.mul hP).diff x),deriv_mul (hB.diff x) (hP.diff x)]
    apply (abs_add_le _ _).trans
    apply (add_le_add le_rfl (abs_add_le _ _)).trans
    rw [abs_mul,abs_mul,abs_of_nonpos (hM1 x).2]
    have h1 := mul_le_mul (hB1 x) (hP0 x) (abs_nonneg _) hL.le
    have h2 := mul_le_of_le_one_left (abs_nonneg (deriv P x)) (hB0 x)
    linarith [hP1 x,(hM1 x).1,hz2.1,C.upper]
  · intro p hp ho u v hu hv hv'
    have hv0 : v ≠ 0 := abs_pos.mp
      ((mul_pos (by positivity) (abs_pos.mpr hu)).trans_le hv)
    have h1 := hsec p hp u hu
    have h2 := hsec p hp v hv0
    rw [hA3 p ho,zero_mul,add_zero] at h1 h2
    have h3 := abs_le.mp (hM3 p hp u v hu hv hv')
    exact abs_le.mpr ⟨by linarith [abs_le.mp h1,abs_le.mp h2],
      by linarith [abs_le.mp h1,abs_le.mp h2]⟩
  · intro p hp hi hw
    have h1 := hder p hp
    have h2 := hA2 p hi
    have h3 := hA1 p
    have h4 : 2*μ/3 ≤ A p*(deriv P p + μ) := by
      linarith [(abs_le.mp h1).1,(abs_le.mp h1).2,hz2.1]
    have hA4 : μ/4 ≤ A p := by
      have hle : deriv P p + μ ≤ 2 := by linarith [(abs_le.mp (hP1 p)).2,C.upper]
      linarith [mul_le_mul_of_nonneg_left hle h3.1]
    have ha : 0 < A p := by linarith
    have hp' : -μ/2 ≤ deriv P p := by
      by_contra! hh
      have hle := mul_le_mul_of_nonneg_left (show deriv P p + μ ≤ μ/2 by linarith) ha.le
      linarith [mul_le_of_le_one_left (half_pos hm).le h3.2]
    apply (C.train_hit hd hp').rescale (r := 1) (k := A p) (d := 5*z)
      one_ne_zero ha (by simpa using hd1.2) (by linarith [h3.2])
      (by linarith [hz2.2,mul_le_mul_of_nonneg_left hA4 hc.le,mul_pos hc hm])
    intro u hu hur
    have h5 := hsmall p hp u hu (hur.trans hd1.1)
    rw [err_eq M p hu] at h5
    rw [one_mul,err_eq _ _ hu,err_eq _ _ hu]
    have h6 := abs_le.mp (hsec p hp u hu)
    exact abs_le.mpr ⟨by linarith only [h6,abs_le.mp h1,abs_le.mp h5],
      by linarith only [h6,abs_le.mp h1,abs_le.mp h5]⟩

end

section

variable {f g : ℝ → ℝ} {p h e t a b c r : ℝ}

variable {U : Set ℝ} {Q W : ℝ → ℝ} {μ τ q m : ℝ}

/-- Away from the active region, even a transition layer is harmless.
If the new error is large somewhere, slow variation forces a crossing.
If it is small, the previous crossing survives. -/
lemma Wave.preserve {R : ℝ} (H : Wave U b μ c q τ W)
    (hb : 0 < b) (hq : 0 < q) (hq' : q ≤ R)
    (ht : 0 < τ) (ht' : 4*τ ≤ e) (he : 0 < e) (he' : e < 1)
    (hsep : 10*τ ≤ b*e) (hm : 8*e ≤ m)
    (hp : p ∈ unitSeg) (ho : p ∉ U) (hQ : Smooth Q)
    (hs : ∀ h : ℝ, h ≠ 0 → |h| ≤ q → |err Q p h| ≤ τ)
    (hr : Robust (10*b) R 2 m (err Q p)) :
    Robust (10*b) R 2 τ (err (Q+W) p) := by
  by_cases h : ∀ u : ℝ, u ≠ 0 → |u| ≤ q → |err W p u| ≤ 2*e
  · apply hr.widen le_rfl le_rfl (d := 4*e) (by linarith)
    intro u hu _
    rw [err_add hQ.diff H.smooth.diff,add_sub_cancel_left]
    rcases le_total |u| q with hl|hl
    · exact (h u hu hl).trans (by linarith)
    · have h1 := h q hq.ne' (abs_of_pos hq).le
      rw [err_eq W p hq.ne'] at h1
      have h2 := sec_tiny H.size ht p hu hl
      have h3 := sec_tiny H.size ht p hq.ne' (abs_of_pos hq).ge
      rw [err_eq W p hu]
      exact abs_le.mpr ⟨by linarith [abs_le.mp h1,abs_le.mp h2,abs_le.mp h3],
        by linarith [abs_le.mp h1,abs_le.mp h2,abs_le.mp h3]⟩
  push Not at h
  obtain ⟨w,hw,hwq,hw'⟩ := h
  intro Y hY
  have near (u : ℝ) (hu : u ≠ 0) (hu' : |u| ≤ q) : |Y u - err W p u| ≤ 2*τ := by
    have h1 := hY u hu (hu'.trans hq')
    rw [err_add hQ.diff H.smooth.diff] at h1
    have h2 := hs u hu hu'
    exact abs_le.mpr ⟨by linarith [abs_le.mp h1,abs_le.mp h2],
      by linarith [abs_le.mp h1,abs_le.mp h2]⟩
  refine ⟨e,he,by linarith,w,hw,hwq.trans hq',?_,?_⟩
  · have hh := abs_sub_abs_le_abs_sub (err W p w) (Y w)
    rw [abs_sub_comm] at hh
    linarith [near w hw hwq]
  · intro u hu hu' hc v hv hv'
    have hv0 : v ≠ 0 := abs_pos.mp ((mul_pos (by positivity) (abs_pos.mpr hu)).trans_le hv)
    have h1 := near u hu (hu'.trans hwq)
    have h2 := near v hv0 (hv'.trans (hu'.trans hwq))
    have h3 : |err W p u - err W p v| ≤ τ := by
      rw [err_eq W p hu,err_eq W p hv0, sub_sub_sub_cancel_right]
      exact H.side p hp ho u v hu hv hv'
    have h4 := abs_sub_le (Y u) (err W p u) (Y v)
    have h5 := abs_sub_le (err W p u) (err W p v) (Y v)
    rw [abs_sub_comm (err W p v)] at h5
    linarith only [hc,h1,h2,h3,h4,h5,hsep,ht,abs_sub_abs_le_abs_sub (Y u) (Y v)]

end

/-! ## Finite iteration -/

section

variable {f g : ℝ → ℝ} {p h e t a b c r : ℝ}

/-- At stage j the unresolved points lie in a compact K. We keep the
bounds on an open neighborhood V of K so that the next wave can turn
off a little outside K. -/
structure Progress (f : ℝ → ℝ) (b μ R δ : ℝ) (j : ℕ)
    (K V : Set ℝ) (m : ℝ) (Q : ℝ → ℝ) : Prop where
  reg : Smooth Q
  change : ∀ x, |deriv Q x - deriv f x| ≤ 4*j
  val : |Q 0 - f 0| ≤ 4*j
  compact : IsCompact K
  openV : IsOpen V
  sub : K ⊆ V
  pos : 0 < m
  settled : ∀ p ∈ unitSeg, p ∉ K → Robust (10*b) R 2 m (err Q p)
  gain : ∀ p ∈ unitSeg, p ∈ V → j*μ/16 - 1 ≤ err Q p R
  osc : ∀ p ∈ unitSeg, p ∈ V → ∀ u v : ℝ, u ≠ 0 → 10*b*|u| ≤ |v| → |v| ≤ |u| →
    |u| ≤ R → |err Q p u - err Q p v| ≤ 10+j*δ

variable {Q F W : ℝ → ℝ} {V K U : Set ℝ} {R δ μ q m τ : ℝ} {j : ℕ}

lemma start_progress (hf : Smooth f) (hb : 0 < b)
    (hR : 0 < R) (hs : ∀ p ∈ unitSeg, ∀ u : ℝ, u ≠ 0 → |u| ≤ R → |err f p u| ≤ 1)
    (μ δ : ℝ) : Progress f b μ R δ 0 unitSeg univ 1 f := by
  refine ⟨hf,by simp,by simp,isCompact_Icc,isOpen_univ,subset_univ _,one_pos,?_,?_,?_⟩
  · exact fun p hp h => (h hp).elim
  · intro p hp _
    simpa using (abs_le.mp (hs p hp R hR.ne' (abs_of_pos hR).le)).1
  · intro p hp _ u v hu hv hv' hur
    have hv0 : v ≠ 0 := abs_pos.mp ((mul_pos (by positivity) (abs_pos.mpr hu)).trans_le hv)
    exact (abs_sub _ _).trans (by
      push_cast
      linarith [hs p hp u hu hur,hs p hp v hv0 (hv'.trans hur)])

lemma progress_push (H : Progress f b μ R δ j K V m Q) (A : Wave U b μ c q τ W)
    (hKU : K ⊆ U) (hUV : closure U ⊆ V)
    (hb : 0 < b) (hb' : b < 1/100)
    (hq : 0 < q) (hqr : q ≤ R) (hR : R ≤ b) (ht : 0 < τ) (ht1 : τ ≤ 1)
    (htm : τ ≤ μ/16) (htd : 2*τ ≤ δ) (htc : 2*τ ≤ c*μ/8)
    (he : 0 < e) (he' : e < 1) (hem : 8*e ≤ m) (hte : 4*τ ≤ e) (hsep : 10*τ ≤ b*e)
    (hs : ∀ p ∈ unitSeg, ∀ u : ℝ, u ≠ 0 → b*|u| ≤ q → |err Q p u| ≤ τ) :
    ∃ K' V' : Set ℝ, Progress f b μ R δ (j+1) K' V' τ (Q+W) := by
  let K' := (unitSeg ∩ closure U) ∩ {p | deriv W p ≤ -μ/4}
  let V' := V ∩ {p | deriv W p < -μ/8}
  have hw := A.smooth
  have hk : IsCompact K' := (isCompact_Icc.inter_right isClosed_closure).inter_right
    (isClosed_le hw.cont continuous_const)
  have hv : IsOpen V' := H.openV.inter (isOpen_lt hw.cont continuous_const)
  have hkv : K' ⊆ V' := by
    intro x hx
    have h1 : deriv W x ≤ -μ/4 := hx.2
    exact ⟨hUV hx.1.2,by change deriv W x < -μ/8; linarith⟩
  refine ⟨K',V',H.reg.add hw,?_,?_,hk,hv,hkv,ht,?_,?_,?_⟩
  · intro x
    rw [deriv_add (H.reg.diff x) (hw.diff x),add_sub_right_comm]
    push_cast
    exact (abs_add_le _ _).trans (by linarith [H.change x,A.bound x])
  · rw [Pi.add_apply,add_sub_right_comm]
    push_cast
    have hq1 : q ≤ 1 := by linarith
    exact (abs_add_le _ _).trans (by linarith [H.val,A.size 0,(mul_le_of_le_one_left hq.le ht1).trans hq1])
  · intro x hx hout
    have hq' : q ≤ R := by linarith
    have hs' (u : ℝ) (hu : u ≠ 0) (hur : |u| ≤ q) : |err Q x u| ≤ τ :=
      hs x hx u hu ((mul_le_of_le_one_left (abs_nonneg _) (by linarith : b ≤ 1)).trans hur)
    by_cases hi : x ∈ U
    · have hd : -μ/4 ≤ deriv W x := le_of_not_gt fun h =>
        hout ⟨⟨hx,subset_closure hi⟩,h.le⟩
      apply (A.core x hx hi hd).widen hq' le_rfl (d := τ) (by linarith)
      intro u hu hur
      rw [err_add H.reg.diff hw.diff,add_sub_cancel_right]
      exact hs' u hu hur
    · exact A.preserve hb hq hq' ht hte he he' hsep hem hx hi H.reg hs'
        (H.settled x hx fun h => hi (hKU h))
  · intro x hx hi
    have hR0 := hq.trans_le hqr
    have h1 := sec_tiny A.size ht x hR0.ne' (hqr.trans (abs_of_pos hR0).ge)
    have h2 : deriv W x < -μ/8 := hi.2
    rw [err_add H.reg.diff hw.diff,err_eq W x hR0.ne']
    push_cast
    linarith [H.gain x hx hi.1,(abs_le.mp h1).1]
  · intro x hx hi u v hu hv1 hv2 hu'
    have hv0 : v ≠ 0 := abs_pos.mp ((mul_pos (by positivity) (abs_pos.mpr hu)).trans_le hv1)
    rw [err_add H.reg.diff hw.diff,err_add H.reg.diff hw.diff,err_eq W x hu,
      err_eq W x hv0,add_sub_add_comm,sub_sub_sub_cancel_right]
    apply (abs_add_le _ _).trans
    push_cast
    rcases le_total q |v| with h|h
    · have h1 := sec_tiny A.size ht x hu (h.trans hv2)
      have h2 := sec_tiny A.size ht x hv0 h
      exact (add_le_add (H.osc x hx hi.1 u v hu hv1 hv2 hu') (abs_sub _ _)).trans
        (by linarith)
    · have h1 : b*|u| ≤ q := by nlinarith [abs_pos.mpr hu]
      have h2 := hs x hx v hv0 ((mul_le_mul_of_nonneg_left hv2 hb.le).trans h1)
      have h3 := sec_bound hw.diff hu A.bound x
      have h4 := sec_bound hw.diff hv0 A.bound x
      have hδ : 0 < δ := by linarith
      exact (add_le_add (abs_sub _ _) (abs_sub _ _)).trans
        (by linarith [hs x hx u hu h1, mul_nonneg (Nat.cast_nonneg (α := ℝ) j) hδ.le])

end

section

variable {f g : ℝ → ℝ} {p h e t a b c r : ℝ}

variable {Q F : ℝ → ℝ} {V K : Set ℝ} {R δ μ m : ℝ} {j : ℕ}

def budget (b μ δ c m : ℝ) : ℝ :=
  min (μ/16) (min (δ/2) (min (c*μ/16) (b*(min 1 m / 8)/10)))

lemma progress_step (C : Cell b μ c F) (H : Progress f b μ R δ j K V m Q)
    (hb : 0 < b) (hb' : b < 1/100) (hδ : 0 < δ) (hr : 0 < R) (hr' : R ≤ b) :
    ∃ K' V' Q', Progress f b μ R δ (j+1) K' V' (budget b μ δ c m) Q' := by
  obtain ⟨U,hKU,hUV,hf⟩ := between H.compact H.openV H.sub
  let e := min 1 m / 8
  have hm := H.pos
  have hu := C.pos
  have hc := C.margin
  have he : 0 < e := by unfold e; positivity
  have he' : e < 1 := by unfold e; linarith [min_le_left 1 m]
  have he'' : 8*e ≤ m := by unfold e; linarith [min_le_right 1 m]
  let τ := min (μ/16) (min (δ/2) (min (c*μ/16) (b*e/10)))
  have ht : 0 < τ := by unfold τ; positivity
  have h1 : τ ≤ μ/16 ∧ τ ≤ δ/2 ∧ τ ≤ c*μ/16 ∧ τ ≤ b*e/10 := by
    simpa only [le_min_iff] using
      (show τ ≤ min (μ/16) (min (δ/2) (min (c*μ/16) (b*e/10))) from le_rfl)
  rcases h1 with ⟨h1,h2,h3,h4⟩
  obtain ⟨s,hs,_,hh⟩ := H.reg.small ht
  let q := min R (b*s)
  have hq : 0 < q := lt_min hr (mul_pos hb hs)
  obtain ⟨W,A⟩ := shape_wave C hb hf hq ht
  obtain ⟨K',V',D⟩ := progress_push H A hKU hUV hb hb' hq (min_le_left _ _) hr' ht
    (by linarith [C.upper]) h1 (by linarith) (by linarith) he he' he'' (by nlinarith)
    (by linarith) (fun x hx u h h' =>
      hh x hx u h ((mul_le_mul_iff_right₀ hb).mp (h'.trans (min_le_right _ _))))
  exact ⟨K',V',_,D⟩

lemma progress_finish (C : Cell b μ c F) (H : Progress f b μ R δ j K V m Q)
    (hb : 0 < b) (hb' : b < 1/100) (hr : 0 < R) (_hr' : R ≤ b)
    (hbig : 1000 ≤ b*(j*μ)) (hδ : (j:ℝ)*δ ≤ 1)
    (p : ℝ) (hp : p ∈ unitSeg) :
    Robust (10*b) R (4*j+3) (min m 1) (err Q p) := by
  have hm : 1000 < (j:ℝ)*μ := by
    nlinarith [show (0:ℝ) ≤ (j:ℝ)*μ from mul_nonneg (by positivity) C.pos.le]
  have hm1 := min_le_right m (1:ℝ)
  by_cases hi : p ∈ K
  · have hi' := H.sub hi
    intro Y hY
    have he : (j:ℝ)*μ/32 < 4*j+3 := by
      linarith [mul_le_mul_of_nonneg_left C.upper (Nat.cast_nonneg (α := ℝ) j),
        Nat.cast_nonneg (α := ℝ) j]
    have hwidth : |R| ≤ R := (abs_of_pos hr).le
    refine ⟨j*μ/32, by linarith, he, R, hr.ne', hwidth, ?_, ?_⟩
    · linarith [H.gain p hp hi', (abs_le.mp (hY R hr.ne' hwidth)).1, le_abs_self (Y R)]
    · intro u hne hub hhit v hv hv'
      have hv0 : v ≠ 0 := abs_pos.mp
        ((mul_pos (by positivity) (abs_pos.mpr hne)).trans_le hv)
      have h1 := hY u hne (hub.trans hwidth)
      have h2 := hY v hv0 (hv'.trans (hub.trans hwidth))
      have h3 := H.osc p hp hi' u v hne hv hv' (hub.trans (abs_of_pos hr).le)
      have h4 := abs_sub_le (Y u) (err Q p u) (Y v)
      have h5 := abs_sub_le (err Q p u) (err Q p v) (Y v)
      rw [abs_sub_comm (err Q p v)] at h5
      have h6 := abs_sub_abs_le_abs_sub (Y u) (Y v)
      linarith only [h1,h2,h3,h4,h5,h6,hhit,hbig,hδ,hm1]
  · exact (H.settled p hp hi).widen le_rfl (by linarith [Nat.cast_nonneg (α := ℝ) j])
      (d := 0) (by linarith [min_le_left m (1:ℝ)]) (by intros; simp)


end

/-! ## Scaling and passage to the limit -/

section

variable {f g : ℝ → ℝ} {p h e t a b c r : ℝ}

/-- Control at one point and uniform control of derivatives. -/
structure Close (f g : ℝ → ℝ) (r : ℝ) : Prop where
  val : |g 0 - f 0| ≤ r
  slope : ∀ x, |deriv g x - deriv f x| ≤ r

lemma Close.trans {F : ℝ → ℝ} (H : Close f g a) (K : Close g F b)
    (hk : a+b ≤ c) : Close f F c :=
  ⟨(abs_sub_le _ (g 0) _).trans ((add_le_add K.val H.val).trans (by linarith)),
    fun x => (abs_sub_le _ (deriv g x) _).trans
      ((add_le_add (K.slope x) (H.slope x)).trans (by linarith))⟩

lemma Close.sec (H : Close f g a) (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (p : ℝ) (hh : h ≠ 0) : |Rough.sec g p h - Rough.sec f p h| ≤ a := by
  have hbound : ∀ x, |deriv (g-f) x| ≤ a := by
    intro x
    rw [deriv_sub (hg x) (hf x)]
    exact H.slope x
  rw [show Rough.sec g p h - Rough.sec f p h = Rough.sec (g-f) p h by
    simp only [Rough.sec, Pi.sub_apply]; ring]
  exact sec_bound (hg.sub hf) hh hbound p

lemma Close.err (H : Close f g a) (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (p : ℝ) (hh : h ≠ 0) : |Rough.err g p h - Rough.err f p h| ≤ 2*a := by
  rw [err_eq _ _ hh, err_eq _ _ hh,
    sub_sub_sub_comm, two_mul]
  exact (abs_sub _ _).trans (add_le_add (H.sec hf hg p hh) (H.slope p))

lemma err_scale (hf : Differentiable ℝ f) (k p u : ℝ) :
    err (fun x => k*f x) p u = k*err f p u := by
  unfold err rem
  rw [deriv_const_mul _ (hf p)]
  ring


end
end Rough
end

open Filter Topology Set MeasureTheory OMA.S_mo_350221
noncomputable section
namespace Rough

/-! ## Simultaneous perturbations on a residual set of bounded continuous slopes

An oscillation packet with independently chosen radius is enough. We use
its stability margin to absorb first a continuous background slope and
then an arbitrary differentiable perturbation with a prescribed local rate.
The successive pointwise choices can depend on the perturbation.
-/

theorem uniformPacket {b : ℝ} (hb : 0 < b) (hb' : b < 1/100) :
    ∃ n : ℕ, ∃ c > (0:ℝ), ∀ R : ℝ, 0 < R → R ≤ b →
      ∃ Q, Smooth Q ∧ (∀ x, |deriv Q x| ≤ 4*n) ∧
        ∀ x ∈ unitSeg, Robust (10*b) R (4*n+3) c (err Q x) := by
  obtain ⟨μ,c,F,C⟩ := cell_exists hb hb'
  have hm := C.pos
  obtain ⟨n,hn⟩ := exists_nat_gt (1000/(b*μ))
  have hbig : 1000 ≤ b*(n*μ) := by
    rw [div_lt_iff₀ (mul_pos hb hm)] at hn
    linarith
  let δ := 1/((n:ℝ)+1)
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ' : (n:ℝ)*δ ≤ 1 := by
    unfold δ
    field_simp
    linarith
  let m : ℕ → ℝ := Nat.rec 1 (fun _ x => budget b μ δ c x)
  have pos (j : ℕ) : 0 < m j := by
    induction j
    · exact one_pos
    rename_i j ih
    change 0 < budget b μ δ c (m j)
    have hc := C.margin
    unfold budget
    positivity
  refine ⟨n,min (m n) 1,lt_min (pos _) one_pos,fun R hr hr' => ?_⟩
  have all (j : ℕ) : ∃ K V Q, Progress 0 b μ R δ j K V (m j) Q := by
    induction j
    · refine ⟨_,_,_,start_progress Smooth.zero hb hr ?_ μ δ⟩
      intro p _ u _ _
      simp [err,rem]
    rename_i j ih
    obtain ⟨K,V,Q,H⟩ := ih
    exact progress_step C H hb hb' hδ hr hr'
  obtain ⟨K,V,Q,E⟩ := all n
  refine ⟨Q,E.reg,fun x => ?_,progress_finish C E hb hb' hr hr' hbig hδ'⟩
  simpa using E.change x

abbrev Slope := BoundedContinuousFunction ℝ ℝ

def primitive (g : Slope) (x : ℝ) := ∫ t in (0:ℝ)..x, g t

def Protected (ω : ℝ → ℝ) (a : ℝ) (g : Slope) : Prop :=
  ∀ p ∈ unitSeg, ∀ Y : ℝ → ℝ,
    (∀ u : ℝ, u ≠ 0 → |u| ≤ a → |Y u - err (primitive g) p u| ≤ ω |u|) →
      Hit a a a Y

theorem primitive_has (g : Slope) (x : ℝ) : HasDerivAt (primitive g) (g x) x := by
  exact intervalIntegral.integral_hasDerivAt_right (g.continuous.intervalIntegrable 0 x)
    (g.continuous.stronglyMeasurable.stronglyMeasurableAtFilter) g.continuous.continuousAt

theorem primitive_smooth (g : Slope) : Smooth (primitive g) := by
  refine ⟨fun x => (primitive_has g x).differentiableAt,?_⟩
  rw [show deriv (primitive g) = ⇑g from funext (fun x => (primitive_has g x).deriv)]
  exact g.continuous

theorem smallPacket {b r : ℝ} (hb : 0 < b) (hb' : b < 1/100) (hr : 0 < r) :
    ∃ c > (0:ℝ), ∀ R : ℝ, 0 < R → R ≤ b →
      ∃ Q, Smooth Q ∧ (∀ x, |deriv Q x| ≤ r) ∧
        ∀ x ∈ unitSeg, Robust (10*b) R (10*b) c (err Q x) := by
  obtain ⟨n,c,hc,H⟩ := uniformPacket hb hb'
  let k := min (10*b) r / (4*n+3)
  have hk : 0 < k := by unfold k; positivity
  have e : k*(4*n+3) = min (10*b) r := div_mul_cancel₀ _ (by positivity)
  refine ⟨k*c,mul_pos hk hc,fun R hR hR' => ?_⟩
  obtain ⟨Q,hQ,G,L⟩ := H R hR hR'
  refine ⟨_,hQ.scale k,fun x => ?_,fun x hx => ?_⟩
  · rw [deriv_const_mul _ (hQ.diff x),abs_mul,abs_of_pos hk]
    exact (mul_le_mul_of_nonneg_left (G x) hk.le).trans (by linarith [min_le_right (10*b) r])
  apply (L x hx).rescale (r := 1) (d := 0) one_ne_zero hk (by simp)
    (e.trans_le (min_le_left _ _)) (by simp)
  intro u _ _
  simp [err_scale hQ.diff]

theorem err_stability {f g : ℝ → ℝ} (hf : Smooth f) (hg : Smooth g)
    {r : ℝ} (h : ∀ x, |deriv f x - deriv g x| ≤ r)
    (p u : ℝ) (hu : u ≠ 0) : |err f p u - err g p u| ≤ 2*r := by
  have D : ∀ x, |deriv (f-g) x| ≤ r := by
    intro x
    rw [deriv_sub (hf.diff x) (hg.diff x)]
    exact h x
  have H := sec_bound (hf.diff.sub hg.diff) hu D p
  rw [err_eq _ _ hu,err_eq _ _ hu,sub_sub_sub_comm,two_mul]
  apply (abs_sub _ _).trans
  refine add_le_add ?_ (h p)
  have E : sec f p u - sec g p u = sec (f-g) p u := by
    unfold sec
    simp only [Pi.sub_apply]
    ring
  exact E.symm ▸ H

theorem derivative_as_slope {Q : ℝ → ℝ} {r : ℝ} (hq : Smooth Q)
    (h : ∀ x, |deriv Q x| ≤ r) : ∃ g : Slope, ∀ x, g x = deriv Q x := by
  refine ⟨BoundedContinuousFunction.mkOfBound ⟨deriv Q,hq.cont⟩ (r+r) ?_,fun _ => rfl⟩
  intro x y
  rw [Real.dist_eq]
  exact (abs_sub _ _).trans (add_le_add (h x) (h y))

theorem dense_protected {ω : ℝ → ℝ} (hω : Tendsto ω (𝓝[>] 0) (𝓝 0))
    {b : ℝ} (hb : 0 < b) (hb' : b < 1/100) :
    Dense (interior {g : Slope | Protected ω (10*b) g}) := by
  rw [Metric.dense_iff]
  intro g r hr
  obtain ⟨c,hc,H⟩ := smallPacket hb hb' (half_pos hr)
  have hg := primitive_smooth g
  obtain ⟨s,hs,_,L⟩ := hg.small (show 0 < c/4 by positivity)
  obtain ⟨t,ht,Z⟩ := Metric.mem_nhdsWithin_iff.mp (hω.eventually (gt_mem_nhds (show 0 < c/4 by positivity)))
  let R := min (min s b) (t/2)
  have hR : 0 < R := lt_min (lt_min hs hb) (half_pos ht)
  have Rs : R ≤ s := (min_le_left _ _).trans (min_le_left _ _)
  have Rb : R ≤ b := (min_le_left _ _).trans (min_le_right _ _)
  obtain ⟨Q,hQ,D,E⟩ := H R hR Rb
  obtain ⟨w,hw⟩ := derivative_as_slope hQ D
  refine ⟨g+w,?_,?_⟩
  · apply Metric.mem_ball.mpr
    refine lt_of_le_of_lt ((BoundedContinuousFunction.dist_le (half_pos hr).le).mpr ?_) (half_lt_self hr)
    intro x
    simp only [Real.dist_eq,BoundedContinuousFunction.add_apply,add_sub_cancel_left,hw]
    exact D x
  rw [mem_interior_iff_mem_nhds]
  refine mem_of_superset (Metric.ball_mem_nhds (g+w) (show 0 < c/8 by positivity)) ?_
  intro l hl p hp Y hY
  have r10 : R ≤ 10*b := by linarith
  have hy : Hit (10*b) R (10*b) Y := by
    apply E p hp
    intro u hu hR'
    have A := hY u hu (hR'.trans r10)
    have B : ω |u| < c/4 := by
      apply Z
      refine ⟨?_,abs_pos.mpr hu⟩
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_abs]
      exact hR'.trans_lt ((min_le_right _ _).trans_lt (half_lt_self ht))
    have C : ∀ x, |deriv (primitive l) x - deriv (primitive g + Q) x| ≤ c/8 := by
      intro x
      rw [deriv_add (hg.diff x) (hQ.diff x), (primitive_has l x).deriv,(primitive_has g x).deriv,← hw]
      have K := (BoundedContinuousFunction.dist_coe_le_dist x).trans (Metric.mem_ball.mp hl).le
      simpa only [Real.dist_eq,BoundedContinuousFunction.add_apply] using K
    have D' := err_stability (primitive_smooth l) (hg.add hQ) C p u hu
    rw [err_add hg.diff hQ.diff] at D'
    have e := L p hp u hu (hR'.trans Rs)
    exact abs_le.mpr ⟨by linarith only [abs_le.mp A,B,abs_le.mp D',abs_le.mp e,hc],
      by linarith only [abs_le.mp A,B,abs_le.mp D',abs_le.mp e,hc]⟩
  obtain ⟨a,ha,ha',x,hx,rx,F,G⟩ := hy
  exact ⟨a,ha,ha',x,hx,rx.trans r10,F,G⟩

theorem generic_protected (ω : ℕ → ℝ → ℝ)
    (hω : ∀ n, Tendsto (ω n) (𝓝[>] 0) (𝓝 0)) :
    ∃ U : ℕ → Set Slope, (∀ n, IsOpen (U n)) ∧ Dense (⋂ n, U n) ∧
      ∀ g ∈ ⋂ n, U n, ∀ p ∈ Ioo (0:ℝ) 1, ∀ f : ℝ → ℝ, Differentiable ℝ f →
        (∀ᶠ n : ℕ in atTop, ∀ u : ℝ, u ≠ 0 → |u| ≤ 10 * ((1/2:ℝ)^n/200) →
            |err f p u| ≤ ω n |u|) →
        roughness (primitive g + f) p = 1 := by
  let b : ℕ → ℝ := fun n => (1/2:ℝ)^n/200
  have hb (n : ℕ) : 0 < b n := by unfold b; positivity
  have hb' (n : ℕ) : b n < 1/100 := by
    have hu : (1/2:ℝ)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    unfold b
    linarith
  let U := fun n => interior {g : Slope | Protected (ω n) (10*b n) g}
  have ho (n) : IsOpen (U n) := isOpen_interior
  refine ⟨U,ho,dense_iInter_of_isOpen ho (fun n => dense_protected (hω n) (hb n) (hb' n)),?_⟩
  intro g hg p hp f hf h
  have hd := (primitive_smooth g).diff
  apply full_of_hit (hd.add hf) hp
  intro d hd'
  have T : Tendsto (fun n => 10*b n) atTop (𝓝 0) := by
    have A : Tendsto (fun n : ℕ => (1/2:ℝ)^n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa [b] using (A.div_const 200).const_mul 10
  obtain ⟨n,hn,hn'⟩ := ((T.eventually (gt_mem_nhds hd')).and h).exists
  have E : Protected (ω n) (10*b n) g := interior_subset (mem_iInter.mp hg n)
  refine ⟨10*b n,mul_pos (by norm_num) (hb n),hn,E p ⟨hp.1.le,hp.2.le⟩ _ ?_⟩
  intro u hu hu'
  rw [err_add hd hf,add_sub_cancel_left]
  exact hn' _ hu hu'

/-- An arbitrary countable collection of error moduli. The choice of modulus,
constant and neighborhood can depend on the perturbation and the point. -/
def LocalRate (ω : ℕ → ℝ → ℝ) (f : ℝ → ℝ) (p : ℝ) : Prop :=
  ∃ j : ℕ, ∃ C r : ℝ, 0 < r ∧ ∀ u : ℝ, u ≠ 0 → |u| < r →
    |err f p u| ≤ C * |ω j (abs u)|

def envelope (ω : ℕ → ℝ → ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  n * ∑ j ∈ Finset.range (n+1), |ω j t|

theorem LocalRate.eventual {ω : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {p : ℝ} (h : LocalRate ω f p) :
    ∀ᶠ n : ℕ in atTop, ∀ u : ℝ, u ≠ 0 → |u| ≤ 10 * ((1/2:ℝ)^n/200) →
      |err f p u| ≤ envelope ω n |u| := by
  obtain ⟨j,C,r,hr,H⟩ := h
  obtain ⟨N,hN⟩ := exists_nat_gt C
  have T : Tendsto (fun n : ℕ => 10*((1/2:ℝ)^n/200)) atTop (𝓝 0) := by
    have A : Tendsto (fun n : ℕ => (1/2:ℝ)^n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa using (A.div_const 200).const_mul 10
  filter_upwards [T.eventually (gt_mem_nhds hr),eventually_ge_atTop j,eventually_ge_atTop N] with n hn hj hN'
  intro u hu hu'
  have cn : C ≤ (n:ℝ) := hN.le.trans (by exact_mod_cast hN')
  refine (H u hu (hu'.trans_lt hn)).trans ?_
  unfold envelope
  apply mul_le_mul cn _ (abs_nonneg _) (Nat.cast_nonneg n)
  exact Finset.single_le_sum (f := fun i => |ω i (abs u)|) (fun i _ => abs_nonneg _)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))

theorem envelope_limit {ω : ℕ → ℝ → ℝ} (h : ∀ n, Tendsto (ω n) (𝓝[>] 0) (𝓝 0))
    (n : ℕ) : Tendsto (envelope ω n) (𝓝[>] 0) (𝓝 0) := by
  have A := tendsto_finsetSum (f := fun j t => |ω j t|) (a := fun _ => (0:ℝ))
    (Finset.range (n+1)) (fun j _ => (tendsto_zero_iff_abs_tendsto_zero _).mp (h j))
  simpa using! A.const_mul (n:ℝ)

theorem residual_perturbations (ω : ℕ → ℝ → ℝ) (hω : ∀ j, Tendsto (ω j) (𝓝[>] 0) (𝓝 0)) :
    ∃ U : ℕ → Set Slope, (∀ n, IsOpen (U n)) ∧ Dense (⋂ n, U n) ∧
      ∀ g ∈ ⋂ n, U n, ContDiff ℝ 1 (primitive g) ∧
      ∀ p ∈ Ioo (0:ℝ) 1, ∀ f : ℝ → ℝ, Differentiable ℝ f →
        LocalRate ω f p → roughness (primitive g + f) p = 1 := by
  obtain ⟨U,hU,D,H⟩ := generic_protected _ (envelope_limit hω)
  refine ⟨U,hU,D,fun g hg => ⟨?_,fun p hp f hf L => H g hg p hp f hf L.eventual⟩⟩
  exact contDiff_one_iff_deriv.mpr ⟨(primitive_smooth g).diff,(primitive_smooth g).cont⟩

theorem universal_C1_example (ω : ℕ → ℝ → ℝ) (hω : ∀ j, Tendsto (ω j) (𝓝[>] 0) (𝓝 0)) :
    ∃ G : ℝ → ℝ, ContDiff ℝ 1 G ∧ (∀ p ∈ Ioo (0:ℝ) 1, roughness G p = 1) ∧
      ∀ p ∈ Ioo (0:ℝ) 1, ∀ f : ℝ → ℝ, Differentiable ℝ f →
        LocalRate ω f p → roughness (G + f) p = 1 := by
  obtain ⟨U,_,D,H⟩ := residual_perturbations ω hω
  obtain ⟨g,hg⟩ := D.nonempty
  obtain ⟨hg',L⟩ := H g hg
  refine ⟨primitive g,hg',?_,L⟩
  intro p hp
  have Z : LocalRate ω 0 p := by
    refine ⟨0,0,1,zero_lt_one,fun u _ _ => ?_⟩
    simp [err,rem]
  simpa using L p hp 0 Smooth.zero.diff Z

theorem problem_350221 :
    ∃ f : ℝ → ℝ, DifferentiableOn ℝ f (Set.Icc 0 1) ∧
      ∀ p ∈ Set.Ioo (0 : ℝ) 1, roughness f p = 1 := by
  obtain ⟨f,hf,h,_⟩ := universal_C1_example (fun _ t => t) (fun _ => tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
  exact ⟨f,(contDiff_one_iff_deriv.mp hf).1.differentiableOn,h⟩

abbrev SegmentSlope := C(↥(Icc (0:ℝ) 1), ℝ)

def oscillations (K : Set SegmentSlope) (r : ℝ) : Set ℝ :=
  insert 0 {d | ∃ g ∈ K, ∃ x y : ↥(Icc (0:ℝ) 1), dist x y ≤ r ∧ d = dist (g x) (g y)}

def modulus (K : Set SegmentSlope) (r : ℝ) := sSup (oscillations K r)

theorem oscillations_bounded {K : Set SegmentSlope} (hK : IsCompact K) (r : ℝ) :
    BddAbove (oscillations K r) := by
  have C : Continuous (fun p : SegmentSlope × ↥(Icc (0:ℝ) 1) => p.1 p.2) := continuous_eval
  obtain ⟨m,hm⟩ := (hK.prod isCompact_univ).exists_bound_of_continuousOn C.continuousOn
  refine ⟨max 0 (m+m),fun d hd => ?_⟩
  rcases hd with rfl|⟨g,hg,x,y,_,rfl⟩
  · exact le_max_left _ _
  refine le_trans ?_ (le_max_right _ _)
  rw [dist_eq_norm]
  exact (norm_sub_le _ _).trans (add_le_add (hm (g,x) ⟨hg,mem_univ _⟩) (hm (g,y) ⟨hg,mem_univ _⟩))

theorem modulus_limit {K : Set SegmentSlope} (hK : IsCompact K) :
    Tendsto (modulus K) (𝓝[>] 0) (𝓝 0) := by
  have C : Continuous (fun p : SegmentSlope × ↥(Icc (0:ℝ) 1) => p.1 p.2) := continuous_eval
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨δ,hδ,H⟩ := Metric.uniformContinuousOn_iff.mp
    ((hK.prod isCompact_univ).uniformContinuousOn_of_continuous C.continuousOn) (ε/2) (half_pos he)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ)] with r hr
  have z : (0:ℝ) ∈ oscillations K r := Or.inl rfl
  have m : 0 ≤ modulus K r := le_csSup (oscillations_bounded hK r) z
  rw [Real.dist_eq,sub_zero,abs_of_nonneg m]
  apply lt_of_le_of_lt _ (half_lt_self he)
  apply csSup_le ⟨0,z⟩
  intro d hd
  rcases hd with rfl|⟨g,hg,x,y,hxy,rfl⟩
  · exact (half_pos he).le
  exact (H (g,x) ⟨hg,mem_univ _⟩ (g,y) ⟨hg,mem_univ _⟩
    (by rw [dist_prod_same_left]; exact hxy.trans_lt hr)).le

theorem rate_of_compact {K : ℕ → Set SegmentSlope} (hc : ∀ n, IsCompact (K n))
    {f : ℝ → ℝ} (hf : Differentiable ℝ f) {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1)
    {n : ℕ} {g : SegmentSlope} (hg : g ∈ K n)
    (h : ∀ x : ↥(Icc (0:ℝ) 1), deriv f x = g x) :
    LocalRate (fun j => modulus (K j)) f p := by
  refine ⟨n,1,min p (1-p),lt_min hp.1 (sub_pos.mpr hp.2),?_⟩
  intro u hu hu'
  obtain ⟨x,hx,hx',e⟩ := sec_mvt hf p hu
  have U := abs_lt.mp (hu'.trans_le (min_le_left _ _))
  have V := abs_lt.mp (hu'.trans_le (min_le_right _ _))
  have a : x ∈ Icc (0:ℝ) 1 := ⟨(le_min hp.1.le (by linarith)).trans hx,
    hx'.trans (max_le hp.2.le (by linarith))⟩
  let X : ↥(Icc (0:ℝ) 1) := ⟨x,a⟩
  let P : ↥(Icc (0:ℝ) 1) := ⟨p,hp.1.le,hp.2.le⟩
  have D : dist X P ≤ |u| := (segment_point (p := p) ⟨hp.1.le,hp.2.le⟩
    ((hu'.trans_le (min_le_left _ _)).trans hp.2).le hx hx').2
  rw [err_eq _ _ hu,e,one_mul]
  apply le_trans _ (le_abs_self _)
  apply le_csSup (oscillations_bounded (hc n) _)
  right
  refine ⟨g,hg,X,P,D,?_⟩
  rw [Real.dist_eq,← h,← h]

theorem sigmaCompact_perturbations (K : ℕ → Set SegmentSlope) (hc : ∀ n, IsCompact (K n)) :
    ∃ U : ℕ → Set Slope, (∀ n, IsOpen (U n)) ∧ Dense (⋂ n, U n) ∧
      ∀ g ∈ ⋂ n, U n, ContDiff ℝ 1 (primitive g) ∧
      ∀ f : ℝ → ℝ, Differentiable ℝ f →
        (∃ v ∈ ⋃ n, K n, ∀ x : ↥(Icc (0:ℝ) 1), deriv f x = v x) →
        ∀ p ∈ Ioo (0:ℝ) 1, roughness (primitive g + f) p = 1 := by
  obtain ⟨U,hU,D,H⟩ := residual_perturbations (fun n => modulus (K n)) (fun n => modulus_limit (hc n))
  refine ⟨U,hU,D,fun g hg => ⟨(H g hg).1,?_⟩⟩
  rintro f hf ⟨v,hv,he⟩ p hp
  obtain ⟨n,hn⟩ := mem_iUnion.mp hv
  exact (H g hg).2 p hp f hf (rate_of_compact hc hf hp hn he)

def cut (g : Slope) : SegmentSlope := ⟨fun x => g x, g.continuous.comp continuous_subtype_val⟩

def pad (l : SegmentSlope) : Slope :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x => l (Set.projIcc 0 1 zero_le_one x),l.continuous.comp continuous_projIcc⟩
    (‖l‖ + ‖l‖) (fun x y => by
      rw [dist_eq_norm]
      exact (norm_sub_le _ _).trans (add_le_add (l.norm_coe_le_norm _) (l.norm_coe_le_norm _)))

theorem pad_val (l : SegmentSlope) {x : ℝ} (h : x ∈ Icc (0:ℝ) 1) :
    pad l x = l ⟨x,h⟩ := by
  change l (Set.projIcc (0:ℝ) 1 zero_le_one x) = _
  rw [Set.projIcc_of_mem _ h]

theorem cut_open {U : Set Slope} (h : IsOpen U) : IsOpen (cut '' U) := by
  rw [Metric.isOpen_iff] at h ⊢
  rintro _ ⟨g,hg,rfl⟩
  obtain ⟨r,hr,H⟩ := h g hg
  refine ⟨r,hr,?_⟩
  intro l hl
  refine ⟨g + pad (l-cut g),H ?_,?_⟩
  · rw [Metric.mem_ball]
    refine lt_of_le_of_lt ((BoundedContinuousFunction.dist_le dist_nonneg).mpr ?_) (Metric.mem_ball.mp hl)
    intro x
    have e := ContinuousMap.dist_apply_le_dist (f := l) (g := cut g) (Set.projIcc (0:ℝ) 1 zero_le_one x)
    simp only [Real.dist_eq,BoundedContinuousFunction.add_apply,add_sub_cancel_left]
    exact (Real.dist_eq _ _).symm.le.trans e
  ext x
  change g x + pad (l-cut g) x = l x
  rw [pad_val _ x.property]
  change g x + (l x - g x) = l x
  ring

theorem cut_dense {U : Set Slope} (h : Dense U) : Dense (cut '' U) := by
  rw [Metric.dense_iff] at h ⊢
  intro l r hr
  obtain ⟨g,H,hg⟩ := h (pad l) r hr
  refine ⟨cut g,?_,mem_image_of_mem _ hg⟩
  rw [Metric.mem_ball]
  refine lt_of_le_of_lt ((ContinuousMap.dist_le dist_nonneg).mpr ?_) (Metric.mem_ball.mp H)
  intro x
  have a := BoundedContinuousFunction.dist_coe_le_dist (f := g) (g := pad l) x.val
  rw [pad_val l x.property] at a
  exact a

theorem local_eq {f g : ℝ → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (h : ∀ x ∈ Icc (0:ℝ) 1, deriv f x = deriv g x)
    {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) {u : ℝ} (hu : u ≠ 0)
    (hu' : |u| < min p (1-p)) : err f p u = err g p u := by
  obtain ⟨x,hx,hx',e⟩ := sec_mvt (hf.sub hg) p hu
  have U := abs_lt.mp (hu'.trans_le (min_le_left _ _))
  have V := abs_lt.mp (hu'.trans_le (min_le_right _ _))
  have a : x ∈ Icc (0:ℝ) 1 := ⟨(le_min hp.1.le (by linarith)).trans hx,
    hx'.trans (max_le hp.2.le (by linarith))⟩
  rw [deriv_sub (hf x) (hg x),h x a,sub_self] at e
  rw [err_eq _ _ hu,err_eq _ _ hu,h p ⟨hp.1.le,hp.2.le⟩]
  congr 1
  apply sub_eq_zero.mp
  rw [← e]
  unfold sec
  simp only [Pi.sub_apply]
  ring

theorem segment_generic (ω : ℕ → ℝ → ℝ) (hω : ∀ j, Tendsto (ω j) (𝓝[>] 0) (𝓝 0)) :
    ∃ V : ℕ → Set SegmentSlope, (∀ n, IsOpen (V n)) ∧ Dense (⋂ n, V n) ∧
      ∀ l ∈ ⋂ n, V n, ∀ G : ℝ → ℝ, Differentiable ℝ G →
        (∀ x : ↥(Icc (0:ℝ) 1), deriv G x = l x) →
        ∀ p ∈ Ioo (0:ℝ) 1, ∀ f : ℝ → ℝ, Differentiable ℝ f →
          LocalRate ω f p → roughness (G + f) p = 1 := by
  let b : ℕ → ℝ := fun n => (1/2:ℝ)^n/200
  have hb (n : ℕ) : 0 < b n := by unfold b; positivity
  have hb' (n : ℕ) : b n < 1/100 := by
    have hu : (1/2:ℝ)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    unfold b
    linarith
  let U := fun n => interior {g : Slope | Protected (envelope ω n) (10*b n) g}
  let V := fun n => cut '' U n
  have ho (n) : IsOpen (V n) := cut_open isOpen_interior
  have hd (n) : Dense (V n) := cut_dense (dense_protected (envelope_limit hω n) (hb n) (hb' n))
  refine ⟨V,ho,dense_iInter_of_isOpen ho hd,?_⟩
  intro l hl G hG H p hp f hf L
  apply full_of_hit (hG.add hf) hp
  intro d hd'
  have T : Tendsto (fun n => 10*b n) atTop (𝓝 0) := by
    have A : Tendsto (fun n : ℕ => (1/2:ℝ)^n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa [b] using (A.div_const 200).const_mul 10
  have hr : 0 < min p (1-p) := lt_min hp.1 (sub_pos.mpr hp.2)
  obtain ⟨n,hn,hn'⟩ := ((T.eventually (gt_mem_nhds (lt_min hd' hr))).and L.eventual).exists
  obtain ⟨g,hg,e⟩ := mem_iInter.mp hl n
  have E : Protected (envelope ω n) (10*b n) g := interior_subset hg
  have a : ∀ x ∈ Icc (0:ℝ) 1, deriv G x = deriv (primitive g) x := by
    intro x hx
    rw [(primitive_has g x).deriv]
    have h := H ⟨x,hx⟩
    rw [← e] at h
    exact h
  refine ⟨10*b n,mul_pos (by norm_num) (hb n),lt_min_iff.mp hn |>.1,E p ⟨hp.1.le,hp.2.le⟩ _ ?_⟩
  intro u hu hu'
  rw [err_add hG hf,local_eq hG (primitive_smooth g).diff a hp hu
    (hu'.trans_lt (lt_min_iff.mp hn).2),add_sub_cancel_left]
  exact hn' _ hu hu'

theorem segment_sigmaCompact (K : ℕ → Set SegmentSlope) (hc : ∀ n, IsCompact (K n)) :
    ∃ V : ℕ → Set SegmentSlope, (∀ n, IsOpen (V n)) ∧ Dense (⋂ n, V n) ∧
      ∀ l ∈ ⋂ n, V n, ContDiff ℝ 1 (primitive (pad l)) ∧
      (∀ x : ↥(Icc (0:ℝ) 1), deriv (primitive (pad l)) x = l x) ∧
      (∀ f : ℝ → ℝ, Differentiable ℝ f →
        (∃ v ∈ ⋃ n, K n, ∀ x : ↥(Icc (0:ℝ) 1), deriv f x = v x) →
        ∀ p ∈ Ioo (0:ℝ) 1, roughness (primitive (pad l) + f) p = 1) := by
  obtain ⟨V,hV,D,H⟩ := segment_generic (fun n => modulus (K n)) (fun n => modulus_limit (hc n))
  refine ⟨V,hV,D,fun l hl => ?_⟩
  have h := primitive_smooth (pad l)
  have G (x : ↥(Icc (0:ℝ) 1)) : deriv (primitive (pad l)) x = l x :=
    (primitive_has (pad l) x).deriv.trans (pad_val l x.property)
  refine ⟨contDiff_one_iff_deriv.mpr ⟨h.diff,h.cont⟩,G,?_⟩
  rintro f hf ⟨v,hv,he⟩ p hp
  obtain ⟨n,hn⟩ := mem_iUnion.mp hv
  exact H l hl _ h.diff G p hp f hf (rate_of_compact hc hf hp hn he)

theorem segment_residual :
    ∃ V : ℕ → Set SegmentSlope, (∀ n, IsOpen (V n)) ∧ Dense (⋂ n, V n) ∧
      ∀ l ∈ ⋂ n, V n, ContDiff ℝ 1 (primitive (pad l)) ∧
      (∀ x : ↥(Icc (0:ℝ) 1), deriv (primitive (pad l)) x = l x) ∧
      ∀ p ∈ Ioo (0:ℝ) 1, roughness (primitive (pad l)) p = 1 := by
  obtain ⟨V,hV,D,H⟩ := segment_sigmaCompact (fun _ => ({0} : Set SegmentSlope)) (fun _ => isCompact_singleton)
  refine ⟨V,hV,D,fun l hl => ?_⟩
  obtain ⟨h,G,K⟩ := H l hl
  refine ⟨h,G,?_⟩
  have e : ∃ v ∈ ⋃ _ : ℕ, ({0} : Set SegmentSlope), ∀ x : ↥(Icc (0:ℝ) 1), deriv (0 : ℝ → ℝ) x = v x := by
    refine ⟨0,mem_iUnion.mpr ⟨0,rfl⟩,?_⟩
    simp
  simpa using K 0 Smooth.zero.diff e

end Rough
end
