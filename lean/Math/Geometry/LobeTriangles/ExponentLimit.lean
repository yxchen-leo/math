module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Geometry.LobeTriangles.Stability

/-!
# Recovering the exponent of a nearly optimal polynomial

For fixed `A` and `n`, centering the triangle preserves its area. The
normalized comparison window for this centered tent is symmetric. Its
missing mass can only decrease the bound for the integrated gap.
-/

@[expose] public section
noncomputable section

namespace Lobe.Dual.Stability
open Set Real Filter Polynomial MeasureTheory Lobe.Fixed
open scoped Topology Interval Polynomial

variable {ι : Type*} {l : Filter ι}
def radius (w : ℝ) := min 1 (5*w/4)

lemma radius_bounds {w : ℝ} (hw : 0 < w) (hw' : w ≤ 1) :
    0 < radius w ∧ radius w ≤ 1 ∧ 4/5 ≤ w/radius w ∧ w/radius w ≤ 1 ∧
      (radius w ≠ 1 → w/radius w = 4/5) := by
  have h : 0 < radius w := lt_min one_pos (by positivity)
  refine ⟨h,min_le_left ..,(le_div_iff₀ h).2 ?_,(div_le_iff₀ h).2 ?_,?_⟩
  · linarith [show radius w ≤ 5*w/4 from min_le_right ..]
  · rw [one_mul]
    exact le_min hw' (by linarith : w ≤ 5*w/4)
  intro hn
  have hi : radius w = 5*w/4 := min_eq_right (le_of_not_ge fun hc => hn (min_eq_left hc))
  rw [div_eq_iff h.ne']
  linarith

lemma tent_window {A w H : ℝ} {n : ℕ} (hA : 1 < A) (hw : 0 < w) (hH : 0 < H)
    (hz : (w,H) ∈ tents A n) :
    ∃ i, Window i i (-(w/radius w)) (w/radius w) 0
      (fun x => curve A n (radius w*x)/H) := by
  classical
  obtain ⟨hr,hr',ht,ht',hl⟩ := radius_bounds hw hz.1.2
  let r := radius w
  let t := w/r
  let i := decide (r = 1)
  obtain ⟨P,hP,eP⟩ := curve_poly A n
  let Q := C H⁻¹ * P
  have eQ (x : ℝ) : Q.eval x = curve A n x / H := by
    simp only [Q,eval_mul,eval_C,eP,div_eq_mul_inv,mul_comm]
  have hp (x : ℝ) (hx : x ∈ Ioo (-1:ℝ) 1) : 0 < Q.eval x := by
    rw [eQ]
    exact div_pos (curve_pos hA n hx) hH
  obtain ⟨f,hf,he⟩ := polynomial_log (c := 0) (i:=i) (j:=i) ((Splits.C H⁻¹).mul hP)
    (by show Q.eval (-1) = 0; simp [eQ,curve]) (by show Q.eval 1 = 0; simp [eQ,curve]) hp hr
    (by linarith) (by linarith) (fun h => by linarith [show radius w = 1 from of_decide_eq_true h])
    (fun h => by linarith [show radius w = 1 from of_decide_eq_true h])
  have hi (x : ℝ) (hx : x ∈ Ioo (-1:ℝ) 1) :
      totalLog f i i x = log (curve A n (r*x)/H) := by
    have hh : totalLog f i i x = log (Q.eval (0+r*x)) := he x hx
    simpa only [zero_add,eQ] using hh
  have h0 : 0 < t := div_pos hw hr
  have hrt : r*t=w := mul_div_cancel₀ _ hr.ne'
  have cont : Continuous (fun x => curve A n (r*x)/H) :=
    ((curve_cont A n).comp (continuous_const.mul continuous_id')).div_const H
  have hpos (x : ℝ) (hx : x ∈ Ioo (-1:ℝ) 1) :
      0 < curve A n (radius w*x)/H :=
    div_pos (curve_pos hA n ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩) hH
  have side (x : ℝ) (hx : x ∈ Ioo 0 t) :
      log (t-x) - log t ≤ log (curve A n (r*x)/H) := by
    rw [← Real.log_div (sub_pos.mpr hx.2).ne' h0.ne']
    apply Real.log_le_log (div_pos (sub_pos.mpr hx.2) h0)
    rw [le_div_iff₀ hH]
    have q := hz.2.2 ((t-x)/t) ⟨(div_pos (sub_pos.mpr hx.2) h0).le,
      (div_le_iff₀ h0).2 (by linarith [hx.1])⟩
    have heq : (1-(t-x)/t)*w = r*x := by
      rw [← hrt]
      field_simp
      ring
    simpa only [heq] using q
  refine ⟨i,neg_le_neg ht',neg_le_neg ht,ht,ht',fun h => congrArg Neg.neg
    (hl (of_decide_eq_false h)),fun h => hl (of_decide_eq_false h),cont,hpos,f,hf,hi,
    ⟨by norm_num,by norm_num⟩,neg_nonpos.mpr h0.le,h0.le,?_,?_,?_⟩
  · rw [hi _ ⟨by norm_num,by norm_num⟩]
    apply Real.log_nonneg
    simpa only [mul_zero,curve,zero_pow (by decide : 2 ≠ 0),zero_div,sub_zero,one_pow,
      one_mul,one_le_div hH] using (show H ≤ 1 from hz.2.1.2)
  · intro x hx
    have hi₀ : -1 < x := (neg_le_neg ht').trans_lt hx.1
    rw [hi _ ⟨hi₀,hx.2.trans one_pos⟩,show r*x = -(r*(-x)) by ring,
      show curve A n (-(r*(-x))) = curve A n (r*(-x)) by simp [curve,neg_div],
      show x - -(w / radius w) = t - -x by dsimp [t,r]; ring,zero_sub,neg_neg]
    exact side (-x) ⟨neg_pos.mpr hx.2,neg_lt.mp hx.1⟩
  intro x hx
  rw [hi _ ⟨by linarith [hx.1],hx.2.trans_le ht'⟩, sub_zero]
  exact side x hx

def factor (w H : ℝ) := W.v * radius w / (w*H)

lemma tent_budget {A w H : ℝ} {n : ℕ} (hA : 1 < A) (hw : 0 < w) (hH : 0 < H)
    (hz : (w,H) ∈ tents A n) :
    Budget (fun x => factor w H * curve A n (radius w*x)) (W.v/score A n (w,H) - J.v) := by
  obtain ⟨i,hi⟩ := tent_window hA hw hH hz
  obtain ⟨hr,hr',_⟩ := radius_bounds hw hz.1.2
  have hn : 0 ≤ᵐ[volume.restrict (Ioc (-1:ℝ) 1)] curve A n := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx using
      curve_nonneg hA n ⟨hx.1.le,hx.2⟩
  have hu := intervalIntegral.integral_mono_interval (neg_le_neg hr')
    (neg_le_self hr.le) hr' hn ((curve_cont A n).intervalIntegrable ..)
  have he : (fun x => 2*W.v/(w/radius w - -(w/radius w))*(curve A n (radius w*x)/H)) =
      fun x => factor w H * curve A n (radius w*x) := by
    funext x
    unfold factor
    rw [sub_neg_eq_add,← two_mul]
    field_simp
  have hb := window_budget hi
  rw [he] at hb
  obtain ⟨loss,hl,hb,hl'⟩ := hb
  refine ⟨loss,hl,hb.trans ?_,hl'⟩
  refine sub_le_sub ?_ le_rfl
  rw [intervalIntegral.integral_div,intervalIntegral.integral_comp_mul_left _ hr.ne',smul_eq_mul,
    mul_neg_one,mul_one,sub_neg_eq_add,← two_mul,score,div_div_eq_mul_div]
  have hwp := wp
  change (∫ x in -radius w..radius w, curve A n x) ≤ den A n at hu
  field_simp
  exact hu

/-- Any centered tents whose scores approach the global supremum
  have the same asymptotic exponent, with no smoothness assumption
  on the selection of the tents or exponents. -/
theorem near_tents {A : ι → ℝ} {n : ι → ℕ} {z : ι → ℝ × ℝ} (hA : Tendsto A l atTop)
    (hz : ∀ᶠ k in l, 0 < (z k).1 ∧ 0 < (z k).2 ∧ z k ∈ tents (A k) (n k))
    (hs : Tendsto (fun k => score (A k) (n k) (z k)) l (𝓝 (W.v/J.v))) :
    Tendsto (fun k => (n k : ℝ)/(A k)^2) l (𝓝 D.v) := by
  let r := fun k => radius (z k).1
  let C := fun k => factor (z k).1 (z k).2
  have hp : ∀ᶠ k in l, 0 < r k ∧ r k ≤ 1 ∧ 0 < C k := by
    filter_upwards [hz] with k hk
    obtain ⟨hr,hr',_⟩ := radius_bounds hk.1 hk.2.2.1.2
    exact ⟨hr,hr',div_pos (mul_pos wp hr) (mul_pos hk.1 hk.2.1)⟩
  have he := ((tendsto_const_nhds (x:=W.v)).div hs (div_pos wp jp).ne').sub
    (tendsto_const_nhds (x:=J.v))
  rw [div_div_cancel₀ wp.ne',sub_self] at he
  apply recover hA hp
  intro x hx
  refine pointwise (f := fun k y => C k * curve (A k) (n k) (r k*y)) he ?_ ?_ hx
  · filter_upwards [hz,hA.eventually (eventually_gt_atTop 1)] with k hk ha using
      tent_budget ha hk.1 hk.2.1 hk.2.2
  filter_upwards [hp,hA.eventually (eventually_gt_atTop 1)] with k hk ha
  intro u hu v hv huv
  have hr := hk.1
  have hr' := hk.2.1
  have h₁ := mul_pos hr hu.1
  have h₂ := mul_pos hr hv.1
  refine mul_le_mul_of_nonneg_left (decreasing ha (n k) ⟨by linarith,
    (mul_le_of_le_one_right hr.le hv.2.le).trans hr'⟩ ?_) hk.2.2.le
  rw [abs_of_pos h₁,abs_of_pos h₂]
  exact mul_le_mul_of_nonneg_left huv hr.le

end Lobe.Dual.Stability

namespace Lobe.Fixed
open Set Real Filter MeasureTheory Lobe.Dual.Plane
open scoped Topology Interval

/-- For fixed exponent and outer root, a positive centered tent
realizes the supremum over all filled triangles. -/
theorem slice_maximum {A : ℝ} {n : ℕ} (hA : 1 < A) (hn : 0 < n) :
    ∃ z ∈ tents A n, 0 < z.1 ∧ 0 < z.2 ∧ IsGreatest (slice A n) (score A n z) := by
  let y := curve A n (1/2)
  have hy : 0 < y := curve_pos hA n ⟨by norm_num,by norm_num⟩
  have hy' : y ≤ 1 := by
    simpa [curve,y] using (decreasing (x := 0) (y := 1/2) hA n ⟨by norm_num,by norm_num⟩
      (by norm_num))
  have hy₀ : ((1:ℝ)/2,y) ∈ tents A n := by
    refine ⟨⟨by norm_num,by norm_num⟩,⟨hy.le,hy'⟩,?_⟩
    intro t ht
    refine (mul_le_of_le_one_left hy.le ht.2).trans (decreasing hA n ⟨by norm_num,by norm_num⟩ ?_)
    rw [abs_of_pos (by norm_num : (0:ℝ)<1/2),abs_le]
    constructor <;> linarith [ht.1,ht.2]
  obtain ⟨z,hz,hm⟩ := (compact_tents A n).exists_isMaxOn ⟨_,hy₀⟩
    (show Continuous (score A n) by unfold score; fun_prop).continuousOn
  have hp : 0 < score A n z :=
    (div_pos (mul_pos (by norm_num : (0:ℝ) < 1/2) hy) (den_pos hA n)).trans_le (hm hy₀)
  have hz' : 0 < z.1*z.2 := by
    simpa only [zero_mul] using (lt_div_iff₀ (den_pos hA n)).mp hp
  have hw := pos_of_mul_pos_left hz' hz.2.1.1
  have hh := pos_of_mul_pos_right hz' hz.1.1
  obtain ⟨hi,he⟩ := make_plane hA hn hz hw hh
  refine ⟨z,hz,hw,hh,⟨-z.1,z.1,0,z.2,neg_lt_self hw,hh.ne',hi,he⟩,?_⟩
  intro r hr
  obtain ⟨u,hu,_,_,rfl⟩ := center_member hA hn hr
  exact hm hu

variable {ι : Type*} {l : Filter ι}

/-- A nearly extremal sequence of arbitrary filled triangles. -/
theorem near_triangles {A R : ι → ℝ} {n : ι → ℕ} (hA : Tendsto A l atTop)
    (h : ∀ᶠ k in l, 0 < n k ∧ R k ∈ slice (A k) (n k))
    (hr : Tendsto R l (𝓝 (sSup ratios))) :
    Tendsto (fun k => (n k : ℝ)/(A k)^2) l (𝓝 Lobe.Dual.D.v) := by
  choose! z hz hw hh he using fun k (ha : 1 < A k) (hn : 0 < n k)
    (hm : R k ∈ slice (A k) (n k)) => center_member ha hn hm
  rw [Lobe.Dual.Plane.answer.1] at hr
  apply Lobe.Dual.Stability.near_tents (z:=z) hA
  · filter_upwards [hA.eventually (eventually_gt_atTop 1),h] with k ha hk using
      ⟨hw k ha hk.1 hk.2,hh k ha hk.1 hk.2,hz k ha hk.1 hk.2⟩
  apply hr.congr'
  filter_upwards [hA.eventually (eventually_gt_atTop 1),h] with k ha hk using
    he k ha hk.1 hk.2

/-- The asymptotic assertion in Theorem 1.3, along any filter. -/
theorem near_exponents {A : ι → ℝ} {n : ι → ℕ} (hA : Tendsto A l atTop)
    (hn : ∀ᶠ k in l, 0 < n k)
    (h : Tendsto (fun k => sSup (planeFamily (A k)) - sSup (slice (A k) (n k))) l (𝓝 0)) :
    Tendsto (fun k => (n k : ℝ)/(A k)^2) l (𝓝 Lobe.Dual.D.v) := by
  refine near_triangles (R := fun k => sSup (slice (A k) (n k))) hA ?_ ?_
  · filter_upwards [hA.eventually (eventually_gt_atTop 1),hn] with k ha hk
    obtain ⟨_,_,_,_,hm⟩ := slice_maximum ha hk
    exact ⟨hk,hm.csSup_eq.symm ▸ hm.1⟩
  have he := (Lobe.Fixed.answer.2.2.comp hA).sub h
  simpa only [Function.comp_def,sub_zero,sub_sub_cancel] using he

end Lobe.Fixed
end
