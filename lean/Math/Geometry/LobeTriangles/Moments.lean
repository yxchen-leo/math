module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Geometry.LobeTriangles.Gaussian

/-!
# The moment equation for the limiting profile

We use the integrals on the symmetric interval. The common factor of
two cancels in the quotient of successive moments.
-/

@[expose] public section
noncomputable section

namespace Lobe.Dual.Profile
open Set Real Filter MeasureTheory
open scoped Topology Interval

def weight (n : ℕ) (d x : ℝ) := x^(2*n) * exp (-d*x^2)
def M (n : ℕ) (d : ℝ) := ∫ x in (-1:ℝ)..1, weight n d x
def q (d : ℝ) := M 2 d / M 1 d
def z (d : ℝ) := d*q d
def Ψ (d : ℝ) := 1 + q d + 2*z d*(1 - q d) - exp (z d)

lemma cw (n : ℕ) (d : ℝ) : Continuous (weight n d) := by unfold weight; fun_prop

lemma weight_mul (n : ℕ) (d x : ℝ) :
    weight (n+1) d x = weight n d x * x^2 := by
  simp only [weight,mul_add,mul_one,pow_add]
  ring

lemma dM (n : ℕ) (d : ℝ) : HasDerivAt (M n) (-M (n+1) d) d := by
  let s := Icc (d-1) (d+1)
  have hs : s ∈ 𝓝 d := Icc_mem_nhds (by linarith) (by linarith)
  have hc : Continuous (fun z : ℝ × ℝ => -weight (n+1) z.1 z.2) := by
    unfold weight
    fun_prop
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_uIcc).exists_bound_of_continuousOn
    (s:=s ×ˢ [[(-1:ℝ),1]]) hc.continuousOn
  have hb : ∀ᵐ t : ℝ ∂volume, t ∈ Ι (-1:ℝ) 1 → ∀ x ∈ s, ‖-weight (n+1) x t‖ ≤ C :=
    Eventually.of_forall (fun t ht x hx => hC (x,t) ⟨hx,uIoc_subset_uIcc ht⟩)
  have hd (t x : ℝ) : HasDerivAt (fun d => weight n d t) (-weight (n+1) x t) x := by
    rw [weight_mul]
    unfold weight
    convert (((hasDerivAt_id' x).neg.mul_const (t^2)).exp.const_mul (t^(2*n))) using 1
    simp only [Pi.neg_apply]
    ring
  have hi := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := weight n) (F' := fun x t => -weight (n+1) x t) (bound := fun _ => C)
    (a := -1) (b := 1) hs (Eventually.of_forall fun x => (cw n x).aestronglyMeasurable)
    ((cw n d).intervalIntegrable ..) (cw (n+1) d).neg.aestronglyMeasurable hb
    intervalIntegrable_const (Eventually.of_forall fun t _ x _ => hd t x)).2
  rw [intervalIntegral.integral_neg] at hi
  exact hi

lemma recurrence (n : ℕ) (d : ℝ) :
    ((2:ℝ)*n+1) * M n d - 2*d*M (n+1) d = 2*exp (-d) := by
  let f := fun x : ℝ => x^(2*n+1)*exp (-d*x^2)
  let g := fun x : ℝ => ((2:ℝ)*n+1)*weight n d x - 2*d*weight (n+1) d x
  have hd (x : ℝ) : HasDerivAt f (g x) x := by
    unfold f g
    rw [weight_mul]
    convert ((hasDerivAt_id' x).pow (2*n+1)).mul
      ((((hasDerivAt_id' x).pow 2).const_mul (-d)).exp) using 1
    simp only [weight, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat,
      Nat.add_sub_cancel, Pi.pow_apply]
    ring
  have hi : IntervalIntegrable g volume (-1) 1 :=
    (((cw n d).intervalIntegrable ..).const_mul _).sub (((cw (n+1) d).intervalIntegrable ..).const_mul _)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) hi
  unfold g f at he
  rw [intervalIntegral.integral_sub (((cw n d).intervalIntegrable ..).const_mul _)
    (((cw (n+1) d).intervalIntegrable ..).const_mul _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at he
  simp only [one_pow, mul_one, one_mul, neg_sq, pow_add,pow_mul,
    pow_one, neg_one_mul,sub_neg_eq_add,← two_mul] at he
  exact he

lemma weight_nonneg (n : ℕ) (d x : ℝ) : 0 ≤ weight n d x := by
  unfold weight
  rw [pow_mul]
  positivity

lemma mp (n : ℕ) (d : ℝ) : 0 < M n d := by
  refine intervalIntegral.integral_pos (by norm_num) (cw n d).continuousOn
    (fun x _ => weight_nonneg _ _ _) ⟨1/2,⟨by norm_num,by norm_num⟩,?_⟩
  unfold weight
  positivity

lemma mstep (n : ℕ) (d : ℝ) : M (n+1) d < M n d := by
  rw [← sub_pos,M,M,← intervalIntegral.integral_sub ((cw n d).intervalIntegrable ..)
    ((cw (n+1) d).intervalIntegrable ..)]
  refine intervalIntegral.integral_pos (by norm_num) ((cw n d).sub (cw (n+1) d)).continuousOn
    ?_ ⟨1/2,⟨by norm_num,by norm_num⟩,?_⟩
  · intro x hx
    rw [weight_mul]
    exact sub_nonneg.mpr (mul_le_of_le_one_right (weight_nonneg _ _ _) (by nlinarith [hx.1,hx.2]))
  rw [weight_mul]
  apply sub_pos.mpr
  exact mul_lt_of_lt_one_right (by unfold weight; positivity) (by norm_num)

lemma qp (d : ℝ) : 0 < q d := div_pos (mp _ _) (mp _ _)

lemma q1 (d : ℝ) : q d < 1 := (div_lt_one (mp 1 d)).2 (mstep 1 d)

def slope (d : ℝ) := (q d)^2 - M 3 d / M 1 d

lemma dq (d : ℝ) : HasDerivAt q (slope d) d := by
  have h := (dM 2 d).div (dM 1 d) (mp 1 d).ne'
  convert h using 1
  · rfl
  unfold slope q
  norm_num
  field_simp [(mp 1 d).ne']
  ring

lemma variance (d b : ℝ) (hb : b < 1) :
    0 < M 3 d - (2*b)*M 2 d + b^2*M 1 d := by
  let g := fun x => weight 3 d x - 2*b*weight 2 d x + b^2*weight 1 d x
  have e (x : ℝ) : g x = weight 1 d x * (x^2-b)^2 := by
    unfold g
    rw [show weight 3 d x = _ from weight_mul 2 d x,show weight 2 d x = _ from weight_mul 1 d x]
    ring
  have hi : 0 < ∫ x in (-1:ℝ)..1, g x := by
    have hc : Continuous g := by unfold g weight; fun_prop
    refine intervalIntegral.integral_pos (by norm_num) hc.continuousOn
      (fun y _ => by rw [e]; exact mul_nonneg (weight_nonneg _ _ _) (sq_nonneg _))
      ⟨1,⟨by norm_num,le_rfl⟩,?_⟩
    rw [e,one_pow]
    exact mul_pos (by unfold weight; positivity) (sq_pos_of_pos (sub_pos.mpr hb))
  have hi₃ := (cw 3 d).intervalIntegrable (-1) 1 (μ:=volume)
  have hi₂ := ((cw 2 d).intervalIntegrable (-1) 1 (μ:=volume)).const_mul (2*b)
  have hi₁ := ((cw 1 d).intervalIntegrable (-1) 1 (μ:=volume)).const_mul (b^2)
  unfold g at hi
  rw [intervalIntegral.integral_add (hi₃.sub hi₂) hi₁,intervalIntegral.integral_sub hi₃ hi₂,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at hi
  exact hi

lemma times_one (d : ℝ) : q d * M 1 d = M 2 d :=
  div_mul_cancel₀ _ (mp _ _).ne'

lemma slope_bounds (d : ℝ) : -q d * (1-q d) < slope d ∧ slope d < 0 := by
  have h := mp 1 d
  have he : slope d * M 1 d = (q d)^2 * M 1 d - M 3 d := by
    rw [slope,sub_mul,div_mul_cancel₀ _ h.ne']
  constructor
  · apply lt_of_mul_lt_mul_right _ h.le
    rw [he]
    linarith [times_one d,show M 3 d < M 2 d from mstep 2 d]
  apply lt_of_mul_lt_mul_right _ h.le
  rw [he,zero_mul]
  have hv := variance d _ (q1 d)
  rw [← times_one d] at hv
  linarith

lemma q0 : q 0 = 3/5 := by
  have h₁ := recurrence 1 0
  have h₂ := recurrence 2 0
  norm_num at h₁ h₂
  rw [q, div_eq_iff (mp _ _).ne']
  linarith

lemma q_anti : StrictAnti q :=
  strictAnti_of_hasDerivAt_neg dq fun d => (slope_bounds d).2

lemma z_cap (d : ℝ) : z d < 3/2 := by
  have h := recurrence 1 d
  norm_num at h
  apply lt_of_mul_lt_mul_right _ (mp 1 d).le
  rw [z,mul_assoc,times_one]
  linarith [Real.exp_pos (-d)]

def speed (d : ℝ) := (1-q d)*(3/2-z d)

lemma speed_pos (d : ℝ) : 0 < speed d := mul_pos (sub_pos.mpr (q1 d)) (sub_pos.mpr (z_cap d))

lemma dz (d : ℝ) : HasDerivAt z (speed d) d := by
  have h₁ := recurrence 1 d
  have h₂ := recurrence 2 d
  norm_num at h₁ h₂
  convert (hasDerivAt_id' d).mul (dq d) using 1
  · rfl
  unfold speed z slope
  apply mul_right_cancel₀ (mp 1 d).ne'
  rw [add_mul,mul_assoc d (_ - _),sub_mul (_^2),div_mul_cancel₀ _ (mp 1 d).ne']
  linear_combination h₁/2 - h₂/2 - (5/2+d)*times_one d

lemma small_z {d : ℝ} (hd : 0 ≤ d) (hz : z d ≤ 1/2) : 0 < Ψ d := by
  have hz' : 0 ≤ z d := mul_nonneg hd (qp d).le
  have h := Real.exp_bound' hz' (show z d ≤ 1 by linarith) (n:=2) (by norm_num)
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  unfold Ψ
  rcases hz'.eq_or_lt with h0|hp
  · rw [← h0,Real.exp_zero]
    linarith [qp d]
  nlinarith [mul_nonneg (qp d).le (show 0 ≤ 1-2*z d by linarith)]

lemma large_z {x : ℝ} (hx : 9/10 ≤ x) (hx' : x < 3/2) :
    2*x^2-2*x+5/2 < exp x := by
  have he := Real.sum_le_exp_of_nonneg (show 0 ≤ x by linarith) 4
  norm_num [Finset.sum_range_succ,Nat.factorial] at he
  have ha : 0 ≤ (x-9/10)*(3/2-x) :=
    mul_nonneg (sub_nonneg.mpr hx) (sub_pos.mpr hx').le
  have hb : 0 ≤ (33/5-x)*((x-9/10)*(3/2-x)) := mul_nonneg (by linarith) ha
  linarith

lemma at_zero {d : ℝ} (hd : 0 ≤ d) (h : Ψ d = 0) :
    1/2 < z d ∧ z d + q d < 3/2 := by
  have hz : 1/2 < z d := lt_of_not_ge fun he => (small_z hd he).ne' h
  refine ⟨hz,?_⟩
  rcases lt_or_ge (z d) (9/10) with h'|h'
  · linarith [q_anti.antitone hd,q0]
  have he := large_z h' (z_cap d)
  unfold Ψ at h
  apply lt_of_mul_lt_mul_left _ (by linarith : 0 ≤ 2*z d-1)
  linarith

def rate (d : ℝ) :=
  slope d + (2*speed d*(1-q d) + 2*z d*(-slope d)) - exp (z d)*speed d

lemma dΨ (d : ℝ) : HasDerivAt Ψ (rate d) d := by
  have e := (((dq d).const_add 1).add (((dz d).const_mul 2).mul
    ((dq d).const_sub 1))).sub (dz d).exp
  exact e

theorem crosses {d : ℝ} (hd : 0 ≤ d) (h : Ψ d = 0) : deriv Ψ d < 0 := by
  obtain ⟨hz,hs⟩ := at_zero hd h
  have hp : 0 < speed d + slope d := by
    unfold speed
    linarith [(slope_bounds d).1,mul_pos (sub_pos.mpr (q1 d)) (sub_pos.mpr hs)]
  have h₁ := mul_pos (show 0 < 2*z d-1 by linarith) hp
  have h₂ := mul_pos (mul_pos (show 0 < 3-2*z d by linarith [z_cap d]) (qp d)) (speed_pos d)
  rw [(dΨ d).deriv,rate]
  rw [Ψ, sub_eq_zero] at h
  rw [← h]
  linarith

/-- A continuous function crossing every zero with negative slope
cannot return to a nonnegative value after reaching zero. -/
theorem no_return {f : ℝ → ℝ} (hc : Continuous f)
    (hd : ∀ x : ℝ, 0 ≤ x → f x = 0 → deriv f x < 0)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (h : f a ≤ 0) : f b < 0 := by
  have hs (x : ℝ) (hx : 0 ≤ x) (hz : f x = 0) :
      ∀ᶠ y in 𝓝[≠] x, f y / (y-x) < 0 := by
    have hn := hd x hx hz
    have ht := hasDerivAt_iff_tendsto_slope.mp (differentiableAt_of_deriv_ne_zero hn.ne).hasDerivAt
    filter_upwards [ht.eventually (gt_mem_nhds hn)] with y hy
    simpa only [slope_def_field,hz,sub_zero] using hy
  have he : ∃ u ∈ Ico a b, f u < 0 := by
    rcases h.eq_or_lt with h₀|h₀
    · obtain ⟨u,hu,hu'⟩ := ((hs a ha h₀).filter_mono (nhdsGT_le_nhdsNE a) |>.and
        (eventually_mem_set.mpr (Ioo_mem_nhdsGT hab))).exists
      exact ⟨u,⟨hu'.1.le,hu'.2⟩,by
        simpa only [zero_mul] using (div_lt_iff₀ (sub_pos.mpr hu'.1)).mp hu⟩
    exact ⟨a,⟨le_rfl,hab⟩,h₀⟩
  obtain ⟨u,hu,hn⟩ := he
  by_contra! hb
  obtain ⟨t,ht,hz⟩ := intermediate_value_Icc hu.2.le hc.continuousOn
    (show 0 ∈ Icc (f u) (f b) from ⟨hn.le,hb⟩)
  obtain ⟨v,⟨hv,hv'⟩,hle⟩ := (isCompact_Icc.inter_right (isClosed_eq hc continuous_const)).exists_isLeast
    (show (Icc u b ∩ {x | f x = 0}).Nonempty from ⟨t,ht,hz⟩)
  have huv : u < v := hv.1.lt_of_ne (by rintro rfl; exact hn.ne hv')
  obtain ⟨y,hy,hy'⟩ := (((hs v ((ha.trans hu.1).trans hv.1) hv').filter_mono (nhdsLT_le_nhdsNE v)).and
    (eventually_mem_set.mpr (Ioo_mem_nhdsLT huv))).exists
  have hp : 0 < f y := by
    simpa only [zero_mul] using (div_lt_iff_of_neg (sub_neg.mpr hy'.2)).mp hy
  obtain ⟨x,hx,hx'⟩ := intermediate_value_Icc hy'.1.le hc.continuousOn
    (show 0 ∈ Icc (f u) (f y) from ⟨hn.le,hp.le⟩)
  exact (hx.2.trans_lt hy'.2).not_ge (hle ⟨⟨hx.1,hx.2.trans (hy'.2.le.trans hv.2)⟩,hx'⟩)

lemma raw_diff (n : ℕ) (d : ℝ) :
    raw d (2*n) false = M n d - M (n+1) d := by
  rw [M,M,← intervalIntegral.integral_sub ((cw n d).intervalIntegrable ..)
    ((cw (n+1) d).intervalIntegrable ..)]
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only
  rw [weight_mul]
  simp only [weight,bas,psi,Bool.false_eq_true,↓reduceIte]
  ring

lemma den_eq (d : ℝ) : normJ d = M 0 d - M 1 d := raw_diff 0 d

lemma num_eq (d : ℝ) : raw d 2 false = M 1 d - M 2 d := raw_diff 1 d

lemma den_pos (d : ℝ) : 0 < normJ d := by
  rw [den_eq]
  exact sub_pos.mpr (mstep 0 d)

lemma moment (d : ℝ) : normJ d - 2*d*raw d 2 false = 2*M 1 d := by
  have h₀ := recurrence 0 d
  have h₁ := recurrence 1 d
  norm_num at h₀ h₁
  rw [den_eq,num_eq]
  linarith

lemma xsq_eq (d : ℝ) : xsq d = q d := by
  have hm := moment d
  have hp := den_pos d
  have ht : 1-2*d*zed d = 2*M 1 d/normJ d := by
    rw [zed,← mul_div_assoc,eq_div_iff hp.ne',sub_mul,div_mul_cancel₀ _ hp.ne',one_mul]
    exact hm
  rw [xsq,ht,zed,div_div_eq_mul_div]
  have := mp 1 d
  unfold q
  field_simp
  rw [num_eq,sub_sub_cancel]

lemma contact_aux (d : ℝ) :
    1 - q d = 2 * zed d * (1 + d*(1-q d)) := by
  have hp := den_pos d
  have ht : (1-q d)*normJ d = 2*raw d 2 false*(1+d*(1-q d)) := by
    linear_combination (1-q d)*moment d - 2*times_one d - 2*num_eq d
  unfold zed
  field_simp
  linarith

lemma zed_pos (d : ℝ) : 0 < zed d := by
  unfold zed
  rw [num_eq]
  exact div_pos (sub_pos.mpr (mstep 1 d)) (den_pos d)

lemma contact (d : ℝ) : cross d = zed d * exp (-(z d)) * Ψ d := by
  rw [cross,xsq_eq,neg_mul,Ψ,← z]
  have he : exp (-(z d))*exp (z d) = 1 := by rw [← Real.exp_add,neg_add_cancel,Real.exp_zero]
  unfold z at *
  linear_combination q d * exp (-(d*q d)) * contact_aux d + zed d * he

theorem root : Ψ D.v = 0 := by
  have h := D_cross
  rw [contact] at h
  exact (mul_eq_zero.mp h).resolve_left (mul_pos (zed_pos _) (Real.exp_pos _)).ne'

lemma cont : Continuous Ψ := continuous_iff_continuousAt.mpr (fun d => (dΨ d).continuousAt)

lemma left {d : ℝ} (hd : 0 ≤ d) (h : d < D.v) : 0 < Ψ d :=
  lt_of_not_ge fun hn => (no_return cont (fun _ => crosses) hd h hn).ne root

lemma right {d : ℝ} (h : D.v < d) : Ψ d < 0 :=
  no_return cont (fun _ => crosses) dp.le h root.le

theorem unique {d : ℝ} (hd : 0 ≤ d) : Ψ d = 0 ↔ d = D.v := by
  refine ⟨fun h => ?_,fun he => he.symm ▸ root⟩
  rcases lt_trichotomy d D.v with he|he|he
  · exact False.elim ((left hd he).ne' h)
  · exact he
  exact False.elim ((right he).ne h)

lemma signs : 0 < Ψ 1 ∧ Ψ 2 < 0 :=
  ⟨left zero_le_one (by linarith [d0]),right (by linarith [d1])⟩

end Lobe.Dual.Profile
end
