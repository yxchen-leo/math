module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Geometry.LobeTriangles.Moments
public import Math.Geometry.LobeTriangles.Tent

/-!
# The contact point of a Gaussian lobe

A contact maximizing the normalized secant slope also determines
the largest tent. Its position relative to the moment quotient
gives the sign of the derivative in the parameter.
-/

@[expose] public section
noncomputable section
namespace Lobe.Dual.Profile
open Set Real Filter MeasureTheory
open scoped Topology Interval

def F (d u : ℝ) := 1 + u + 2*d*u*(1-u) - exp (d*u)
def g (d x : ℝ) := normJ d * (1 - ker d x) / x

lemma Fq (d : ℝ) : F d (q d) = Ψ d := by
  unfold F Ψ z
  ring

lemma chord_bound (d : ℝ) {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) :
    u*F d v + 2*d*u*v*(v-u) ≤ v*F d u := by
  have hv := hu.trans_le huv
  have ha : 0 ≤ u/v := (div_pos hu hv).le
  have hb : 0 ≤ 1-u/v := sub_nonneg.mpr ((div_le_one hv).2 huv)
  have he := convexOn_exp.2 (mem_univ (d*v)) (mem_univ (0:ℝ)) ha hb (by ring)
  simp only [smul_eq_mul,mul_zero,add_zero,Real.exp_zero,mul_one] at he
  rw [show u/v*(d*v)=d*u by field_simp] at he
  have hn := mul_le_mul_of_nonneg_left he hv.le
  rw [mul_add,mul_sub,←mul_assoc,mul_div_cancel₀ _ hv.ne'] at hn
  unfold F
  linarith

lemma chord {d u v : ℝ} (hd : 0 ≤ d) (hu : 0 < u) (huv : u ≤ v) :
    u*F d v ≤ v*F d u := by
  have hv := hu.trans_le huv
  exact (le_add_of_nonneg_right (mul_nonneg (by positivity) (sub_nonneg.mpr huv))).trans
    (chord_bound d hu huv)

lemma chord_strict {d u v : ℝ} (hd : 0 < d) (hu : 0 < u) (huv : u < v) :
    u*F d v < v*F d u := by
  have hv := hu.trans huv
  exact (lt_add_of_pos_right _ (mul_pos (by positivity) (sub_pos.mpr huv))).trans_le
    (chord_bound d hu huv.le)

lemma dJ (d : ℝ) : HasDerivAt normJ (-normJ d * zed d) d := by
  have eq : normJ = fun t => M 0 t - M 1 t := funext den_eq
  have hp := den_pos d
  rw [show -normJ d * zed d = -M 1 d - -M 2 d by
    unfold zed; rw [num_eq]; field_simp; ring,eq]
  exact (dM 0 d).sub (dM 1 d)

lemma continuity : Continuous (fun a : ℝ × ℝ => normJ a.1 * (1 - ker a.1 a.2)) := by
  have hc : Continuous normJ := continuous_iff_continuousAt.mpr fun x => (dJ x).continuousAt
  unfold ker
  fun_prop

lemma dgX {d x : ℝ} (hx : 0 < x) :
    HasDerivAt (g d) (normJ d * exp (-d*x^2) * F d (x^2) / x^2) x := by
  have h := (hasDerivAt_id' x).pow 2
  have he : exp (-d*x^2)*exp (d*x^2) = 1 := by rw [← Real.exp_add,neg_mul,neg_add_cancel,Real.exp_zero]
  convert (((h.const_sub 1).mul (h.const_mul (-d)).exp).const_sub 1 |>.const_mul (normJ d)).div (hasDerivAt_id' x) hx.ne' using 1
  · rfl
  simp only [Pi.pow_apply,Pi.mul_apply,F]
  congr 1
  linear_combination -normJ d * he

def par (d x : ℝ) := x^2*ker d x - zed d*(1-ker d x)

lemma dgD (d x : ℝ) :
    HasDerivAt (fun v => g v x) (normJ d * par d x / x) d := by
  have h := ((hasDerivAt_id' d).neg.mul_const (x^2)).exp.const_mul (1-x^2)
  convert ((dJ d).mul (h.const_sub 1)).div_const x using 1
  · rfl
  unfold par ker
  simp only [Pi.neg_apply]
  ring

lemma max_left {a t r : ℝ} {f : ℝ → ℝ} (h : HasDerivAt f r t)
    (ha : a < t) (hm : ∀ x ∈ Ioo a t, f x ≤ f t) : 0 ≤ r := by
  by_contra! hn
  have hh := (hasDerivAt_iff_tendsto_slope.mp h).mono_left (nhdsLT_le_nhdsNE t)
  obtain ⟨x,hx,hx'⟩ := ((hh.eventually (gt_mem_nhds hn)).and
    (eventually_mem_set.mpr (Ioo_mem_nhdsLT ha))).exists
  rw [slope_def_field,div_lt_iff_of_neg (sub_neg.mpr hx'.2),zero_mul] at hx
  exact hx.not_ge (sub_nonpos.mpr (hm x hx'))

lemma max_right {b t r : ℝ} {f : ℝ → ℝ} (h : HasDerivAt f r t)
    (hb : t < b) (hm : ∀ x ∈ Ioo t b, f x ≤ f t) : r ≤ 0 := by
  by_contra! hp
  have hh := (hasDerivAt_iff_tendsto_slope.mp h).mono_left (nhdsGT_le_nhdsNE t)
  obtain ⟨x,hx,hx'⟩ := ((hh.eventually (lt_mem_nhds hp)).and
    (eventually_mem_set.mpr (Ioo_mem_nhdsGT hb))).exists
  rw [slope_def_field,lt_div_iff₀ (sub_pos.mpr hx'.1),zero_mul] at hx
  exact hx.not_ge (sub_nonpos.mpr (hm x hx'))

def Peak (d t : ℝ) := t ∈ Ioc (0:ℝ) 1 ∧ ∀ x ∈ Ioc (0:ℝ) 1, g d x ≤ g d t

lemma Peak.rise {d t : ℝ} (h : Peak d t) : 0 ≤ F d (t^2) := by
  have he := max_left (dgX (d:=d) h.1.1) h.1.1 (fun x hx => h.2 x ⟨hx.1,(hx.2.trans_le h.1.2).le⟩)
  exact nonneg_of_mul_nonneg_right (by rwa [le_div_iff₀ (sq_pos_of_pos h.1.1),zero_mul] at he)
    (mul_pos (den_pos _) (Real.exp_pos _))

lemma Peak.contact {d t : ℝ} (h : Peak d t) (ht : t < 1) : F d (t^2) = 0 := by
  have he := max_right (dgX (d:=d) h.1.1) ht (fun x hx => h.2 x ⟨h.1.1.trans hx.1,hx.2.le⟩)
  exact le_antisymm (nonpos_of_mul_nonpos_right (by rwa [div_le_iff₀ (sq_pos_of_pos h.1.1),zero_mul] at he)
    (mul_pos (den_pos _) (Real.exp_pos _))) h.rise

lemma Peak.large {d t : ℝ} (h : Peak d t) (hd : 0 ≤ d) (hd' : d < D.v) : q d < t^2 := by
  by_contra! hu
  have h' := chord hd (sq_pos_of_pos h.1.1) hu
  rw [Fq,h.contact (by nlinarith [q1 d]),mul_zero] at h'
  exact (mul_pos (sq_pos_of_pos h.1.1) (left hd hd')).not_ge h'

lemma Peak.small {d t : ℝ} (h : Peak d t) (hd : D.v < d) : t^2 < q d := by
  by_contra! hu
  have h' := chord (dp.trans hd).le (qp d) hu
  rw [Fq] at h'
  exact (mul_neg_of_pos_of_neg (sq_pos_of_pos h.1.1) (right hd)).not_ge
    ((mul_nonneg (qp d).le h.rise).trans h')

lemma par_eq {d t : ℝ} (h : F d (t^2) = 0) :
    (1+d*(1-q d))*exp (d*t^2)*par d t = t^2*(q d-t^2) := by
  have he : exp (d*t^2)*ker d t = 1-t^2 := by
    rw [ker,←mul_assoc,mul_comm (exp _),mul_assoc,←Real.exp_add,neg_mul,add_neg_cancel,Real.exp_zero,mul_one]
  rw [F,sub_eq_zero] at h
  rw [par,mul_assoc,mul_sub (exp _),mul_left_comm (exp _),he,mul_left_comm (exp _),mul_sub (exp _),mul_one,he,← h]
  linear_combination t^2*(1+d*(1-t^2))*contact_aux d

lemma par_pos_aux {d : ℝ} (hd : 0 ≤ d) (x : ℝ) :
    0 < (1+d*(1-q d))*exp (d*x^2) := by
  exact mul_pos (add_pos_of_pos_of_nonneg one_pos (mul_nonneg hd (sub_pos.mpr (q1 d)).le))
    (Real.exp_pos _)

lemma Peak.par_neg {d t : ℝ} (h : Peak d t) (hd : 0 ≤ d) (hd' : d < D.v) : par d t < 0 := by
  rcases h.1.2.eq_or_lt with ht|ht
  · simpa only [par,ht,ker,one_pow,sub_self,zero_mul,mul_zero,sub_zero,mul_one,zero_sub,neg_neg]
      using neg_lt_zero.mpr (zed_pos d)
  have he := mul_neg_of_pos_of_neg (sq_pos_of_pos h.1.1) (sub_neg.mpr (h.large hd hd'))
  rw [← par_eq (h.contact ht)] at he
  exact neg_of_mul_neg_right he (par_pos_aux hd _).le

lemma Peak.par_pos {d t : ℝ} (h : Peak d t) (hd : D.v < d) : 0 < par d t := by
  have hu := h.small hd
  have he := mul_pos (sq_pos_of_pos h.1.1) (sub_pos.mpr hu)
  rw [← par_eq (h.contact (by nlinarith [q1 d]))] at he
  exact pos_of_mul_pos_right he (par_pos_aux (dp.trans hd).le _).le

lemma g_one (d : ℝ) : g d 1 = normJ d := by
  simp [g,ker]

lemma tiny {b d x : ℝ} (hd : 0 ≤ d) (hb : d ≤ b) (hx : x ∈ Ioc (0:ℝ) 1)
    (ht : x ≤ 1/(1+b)) : g d x ≤ g d 1 := by
  have hp : 0 < 1+b := by linarith
  have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-d*x^2))
    (show 0 ≤ 1-x^2 by nlinarith [hx.1,hx.2])
  rw [g_one,g,div_le_iff₀ hx.1]
  apply mul_le_mul_of_nonneg_left _ (den_pos d).le
  rw [ker]
  have hl := mul_le_mul_of_nonneg_right ((le_div_iff₀ hp).mp ht) hx.1.le
  linarith [show 0 ≤ d*x^4 by positivity,mul_le_mul_of_nonneg_right hb (sq_nonneg x)]

def TopAt (a b d t : ℝ) := d ∈ Icc a b ∧ t ∈ Ioc (0:ℝ) 1 ∧
  ∀ v ∈ Icc a b, ∀ x ∈ Ioc (0:ℝ) 1, g v x ≤ g d t

lemma TopAt.peak {a b d t : ℝ} (h : TopAt a b d t) : Peak d t :=
  ⟨h.2.1,h.2.2 d h.1⟩

lemma exists_top {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : ∃ d t, TopAt a b d t := by
  let s := Icc a b ×ˢ Icc (1/(1+b)) (1:ℝ)
  have hp : 0 < 1+b := by linarith
  have hx : 0 < 1/(1+b) := one_div_pos.mpr hp
  have hu : 1/(1+b) ≤ 1 := (div_le_iff₀ hp).mpr (by linarith)
  have hc : ContinuousOn (fun z : ℝ × ℝ => g z.1 z.2) s :=
    continuity.continuousOn.div continuous_snd.continuousOn fun z hz => (hx.trans_le hz.2.1).ne'
  obtain ⟨⟨d,t⟩,⟨hd,ht⟩,hm⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
    (show s.Nonempty from ⟨(a,1),⟨le_rfl,hab⟩,hu,le_rfl⟩) hc
  refine ⟨d,t,hd,⟨hx.trans_le ht.1,ht.2⟩,?_⟩
  intro v hv x h
  rcases le_total x (1/(1+b)) with hl|hl
  · exact (tiny (ha.trans hv.1) hv.2 h hl).trans (hm (a:=(v,1)) ⟨hv,hu,le_rfl⟩)
  exact hm (a:=(v,x)) ⟨hv,hl,h.2⟩

lemma TopAt.at_left {a b d t : ℝ} (h : TopAt a b d t) (ha : 0 ≤ a) (hb : b < D.v) : d = a := by
  refine h.1.1.eq_or_lt.elim Eq.symm fun ht => ?_
  have he := max_left (dgD d t) ht
    (fun x hx => h.2.2 x ⟨hx.1.le,hx.2.le.trans h.1.2⟩ t h.2.1)
  exact False.elim ((div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (den_pos _) (h.peak.par_neg (ha.trans h.1.1) (h.1.2.trans_lt hb)))
    h.2.1.1).not_ge he)

lemma TopAt.at_right {a b d t : ℝ} (h : TopAt a b d t) (ha : D.v < a) : d = b := by
  rcases h.1.2.eq_or_lt with ht|ht
  · exact ht
  have he := max_right (dgD d t) ht
    (fun x hx => h.2.2 x ⟨h.1.1.trans hx.1.le,hx.2.le⟩ t h.2.1)
  exact False.elim ((div_pos (mul_pos (den_pos _) (h.peak.par_pos (ha.trans_le h.1.1)))
    h.2.1.1).not_ge he)

lemma exists_peak {d : ℝ} (hd : 0 ≤ d) : ∃ t, Peak d t := by
  obtain ⟨v,t,h⟩ := exists_top hd le_rfl
  rw [← le_antisymm h.1.2 h.1.1]
  exact ⟨t,h.peak⟩

def gain (d : ℝ) := sSup (g d '' Ioc (0:ℝ) 1)

lemma Peak.eq {d t : ℝ} (h : Peak d t) : gain d = g d t := by
  apply IsGreatest.csSup_eq
  refine ⟨⟨t,h.1,rfl⟩,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  exact h.2 x hx

lemma gain_pos {d : ℝ} (hd : 0 ≤ d) : 0 < gain d := by
  obtain ⟨t,h⟩ := exists_peak hd
  rw [h.eq]
  exact (den_pos d).trans_le ((g_one d) ▸ h.2 1 ⟨one_pos,le_rfl⟩)

lemma gain_le {d r : ℝ} (hd : 0 ≤ d) (h : ∀ x ∈ Ioc (0:ℝ) 1, g d x ≤ r) : gain d ≤ r := by
  obtain ⟨t,ht⟩ := exists_peak hd
  rw [ht.eq]
  exact h t ht.1

lemma gain_ge {d x : ℝ} (hd : 0 ≤ d) (hx : x ∈ Ioc (0:ℝ) 1) : g d x ≤ gain d := by
  obtain ⟨t,ht⟩ := exists_peak hd
  rw [ht.eq]
  exact ht.2 x hx

lemma gain_left {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b < D.v) : gain b < gain a := by
  obtain ⟨d,t,h⟩ := exists_top ha hab.le
  have he := h.at_left ha hb
  subst d
  obtain ⟨s,hs⟩ := exists_peak (ha.trans hab.le)
  by_contra! hu
  rw [hs.eq,h.peak.eq] at hu
  have hm : TopAt a b b s := ⟨⟨hab.le,le_rfl⟩,hs.1,fun v hv x hx => (h.2.2 v hv x hx).trans hu⟩
  exact hab.ne (hm.at_left ha hb).symm

lemma gain_right {a b : ℝ} (ha : D.v < a) (hab : a < b) : gain a < gain b := by
  obtain ⟨d,t,h⟩ := exists_top (dp.trans ha).le hab.le
  have he := h.at_right ha
  subst d
  obtain ⟨s,hs⟩ := exists_peak (dp.trans ha).le
  by_contra! hu
  rw [hs.eq,h.peak.eq] at hu
  have hm : TopAt a b a s := ⟨⟨le_rfl,hab.le⟩,hs.1,fun v hv x hx => (h.2.2 v hv x hx).trans hu⟩
  exact hab.ne (hm.at_right ha)

lemma gain_left_closed {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ D.v) : gain b < gain a := by
  obtain ⟨m,hm,hm'⟩ := exists_between hab
  refine lt_of_le_of_lt (gain_le (ha.trans hab.le) ?_) (gain_left ha hm (hm'.trans_le hb))
  intro x hx
  apply le_of_tendsto ((dgD b x).continuousAt.tendsto.mono_left nhdsWithin_le_nhds :
    Tendsto (fun v => g v x) (𝓝[<] b) (𝓝 (g b x)))
  filter_upwards [Ioo_mem_nhdsLT hm'] with v hv
  have hp := (ha.trans hm.le).trans hv.1.le
  exact (gain_ge hp hx).trans (gain_left (ha.trans hm.le) hv.1 (hv.2.trans_le hb)).le

lemma gain_right_closed {a b : ℝ} (ha : D.v ≤ a) (hab : a < b) : gain a < gain b := by
  obtain ⟨m,hm,hm'⟩ := exists_between hab
  refine lt_of_le_of_lt (gain_le (dp.le.trans ha) ?_) (gain_right (ha.trans_lt hm) hm')
  intro x hx
  apply le_of_tendsto ((dgD a x).continuousAt.tendsto.mono_left nhdsWithin_le_nhds :
    Tendsto (fun v => g v x) (𝓝[>] a) (𝓝 (g a x)))
  filter_upwards [Ioo_mem_nhdsGT hm] with v hv
  have hp := ha.trans_lt hv.1
  exact (gain_ge (dp.trans hp).le hx).trans (gain_right hp hv.2).le

lemma ker_bounds {d x : ℝ} (hd : 0 ≤ d) (hx : x ∈ Ioc (0:ℝ) 1) : ker d x ∈ Ico (0:ℝ) 1 := by
  have hu : 0 ≤ 1-x^2 := by nlinarith [hx.1,hx.2]
  have he : exp (-d*x^2) ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr hd) (sq_nonneg _))
  exact ⟨mul_nonneg hu (Real.exp_pos _).le,(mul_le_of_le_one_right hu he).trans_lt
    (sub_lt_self _ (sq_pos_of_pos hx.1))⟩

lemma Peak.half {d t : ℝ} (h : Peak d t) (hd : 0 ≤ d) : ker d t < 1/2 := by
  rcases h.1.2.eq_or_lt with ht|ht
  · simp [ht,ker]
  have hu : 0 < 1-t^2 := by nlinarith [h.1.1]
  have hp : 0 < ker d t := mul_pos hu (Real.exp_pos _)
  have he := Real.log_le_sub_one_of_pos (inv_pos.mpr hu)
  rw [Real.log_inv] at he
  have hc := Real.log_lt_sub_one_of_pos hp (ker_bounds hd h.1).2.ne
  nth_rw 1 [ker,Real.log_mul hu.ne' (Real.exp_pos _).ne',Real.log_exp] at hc
  have h₁ : 2*(1-ker d t)*(1-t^2) < 2*t^2+2*d*t^2*(1-t^2) := by
    have hh := mul_lt_mul_of_pos_right (show 1-ker d t < d*t^2+(1-t^2)⁻¹-1 by linarith) hu
    rw [sub_mul,sub_mul,add_mul,inv_mul_cancel₀ hu.ne'] at hh
    linarith
  have hz := h.contact ht
  rw [F,sub_eq_zero] at hz
  have ht' : ker d t * (1+t^2+2*d*t^2*(1-t^2)) = 1-t^2 := by
    rw [hz,ker,mul_assoc,←Real.exp_add,neg_mul,neg_add_cancel,Real.exp_zero,mul_one]
  have hb := mul_lt_mul_of_pos_right h₁ hp
  have hv : 0 < 1-ker d t := sub_pos.mpr (ker_bounds hd h.1).2
  apply lt_of_mul_lt_mul_right _ (mul_pos hv hu).le
  linarith

lemma Peak.test {d t : ℝ} (h : Peak d t) (hd : 0 ≤ d) : 1 ≤ 3*t^2+2*d*t^2*(1-t^2) := by
  rcases h.1.2.eq_or_lt with ht|ht
  · norm_num [ht]
  have he := h.half hd
  rw [ker,neg_mul,Real.exp_neg,←div_eq_mul_inv,div_lt_iff₀ (Real.exp_pos _)] at he
  have hz := h.contact ht
  rw [F] at hz
  linarith

lemma Peak.falls {d t : ℝ} (h : Peak d t) (hd : 0 ≤ d) (y : ℝ) (ht : t ≤ y) (hy : y ≤ 1) :
    y*ker d y ≤ t*ker d t := by
  have he := mul_le_mul_of_nonneg_right (Tent.test_right hd h.1.1 (h.test hd) ht hy)
    (Real.exp_pos (-d*y^2)).le
  rw [ker,ker,←mul_assoc,←mul_assoc]
  refine he.trans ?_
  rw [mul_assoc (t*(1-t^2))]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg h.1.1.le (by nlinarith [h.1.1]))
  have hl := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (d*(y^2-t^2))) (Real.exp_pos (-d*y^2)).le
  rwa [add_comm _ 1,←Real.exp_add,show d*(y^2-t^2)+ -d*y^2= -d*t^2 by ring] at hl

def feasible (d : ℝ) (z : ℝ × ℝ) : Prop :=
  z.1 ∈ Icc (0:ℝ) 1 ∧ z.2 ∈ Icc (0:ℝ) 1 ∧
  ∀ v ∈ Icc (0:ℝ) 1, v*z.2 ≤ ker d ((1-v)*z.1)

def width (d : ℝ) := normJ d/gain d

def best (d : ℝ) := sSup {r | ∃ z : ℝ × ℝ, feasible d z ∧ r = z.1*z.2/normJ d}

lemma width_pos {d : ℝ} (hd : 0 ≤ d) : 0 < width d := div_pos (den_pos _) (gain_pos hd)

lemma width_one {d : ℝ} (hd : 0 ≤ d) : width d ≤ 1 := by
  apply (div_le_one (gain_pos hd)).2
  rw [←g_one]
  exact gain_ge hd ⟨one_pos,le_rfl⟩

lemma width_eq {d t : ℝ} (h : Peak d t) (hd : 0 ≤ d) :
    width d * (1-ker d t) = t := by
  have hp := den_pos d
  have ht := h.1.1
  have hc := sub_pos.mpr (ker_bounds hd h.1).2
  rw [width,h.eq,g]
  field_simp

lemma width_max {d : ℝ} (hd : 0 ≤ d) {z : ℝ × ℝ} (hz : feasible d z) :
    z.1*z.2 ≤ width d := by
  obtain ⟨t,h⟩ := exists_peak hd
  have hc := ker_bounds hd h.1
  apply le_of_mul_le_mul_right _ (sub_pos.mpr hc.2)
  rw [width_eq h hd]
  refine Tent.height hz.1 hz.2.1.2 hz.2.2 ⟨hc.1,hc.2.le⟩ ?_ (h.falls hd)
  intro ht
  exact mul_pos (by nlinarith [h.1.1]) (Real.exp_pos _)

lemma width_feasible {d : ℝ} (hd : 0 ≤ d) : feasible d (width d,1) := by
  have hw := width_pos hd
  have hu := width_one hd
  refine ⟨⟨hw.le,hu⟩,⟨zero_le_one,le_rfl⟩,?_⟩
  intro v hv
  let x := (1-v)*width d
  change v*1 ≤ ker d x
  rw [mul_one]
  have hx : 0 ≤ x := mul_nonneg (sub_nonneg.mpr hv.2) hw.le
  rcases hx.eq_or_lt with h|h
  · simpa only [←h,ker,zero_pow (by decide : 2 ≠ 0),sub_zero,mul_zero,Real.exp_zero,one_mul] using hv.2
  have hx' : x ≤ 1 := (mul_le_of_le_one_left hw.le (sub_le_self 1 hv.1)).trans hu
  have he := (div_le_iff₀ h).mp (gain_ge hd (x:=x) ⟨h,hx'⟩)
  have hi : gain d*x = normJ d*(1-v) := by
    unfold x width
    field_simp [(gain_pos hd).ne']
  rw [hi] at he
  linarith [le_of_mul_le_mul_left he (den_pos d)]

lemma best_eq {d : ℝ} (hd : 0 ≤ d) : best d = width d/normJ d := by
  apply IsGreatest.csSup_eq
  refine ⟨⟨(width d,1),width_feasible hd,by simp⟩,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  exact div_le_div_of_nonneg_right (width_max hd hz) (den_pos d).le

lemma best_inv {d : ℝ} (hd : 0 ≤ d) : best d = 1/gain d := by
  rw [best_eq hd,width]
  field_simp [(den_pos d).ne',(gain_pos hd).ne']

theorem increasing : StrictMonoOn best (Icc 0 D.v) := by
  intro a ha b hb hab
  rw [best_inv ha.1,best_inv hb.1]
  exact one_div_lt_one_div_of_lt (gain_pos hb.1) (gain_left_closed ha.1 hab hb.2)

theorem decreasing : StrictAntiOn best (Ici D.v) := by
  intro a ha b hb hab
  rw [best_inv (dp.le.trans ha),best_inv (dp.le.trans hb)]
  exact one_div_lt_one_div_of_lt (gain_pos (dp.le.trans ha)) (gain_right_closed ha hab)

theorem best_D : best D.v = W.v/J.v := by
  have ht : Peak D.v T.v := by
    refine ⟨⟨tp,(tw.trans w1).le⟩,?_⟩
    intro x hx
    rw [g,g,center1,sub_sub_cancel,div_le_div_iff₀ hx.1 tp]
    have he := tent_ge x hx.1.le
    have hc := mul_le_mul_of_nonneg_left (show 1-ker D.v x ≤ x/W.v by linarith) jp.le
    change J.v * _ * _ ≤ J.v * _ * _
    apply le_trans (mul_le_mul_of_nonneg_right hc tp.le)
    exact le_of_eq (by ring)
  rw [best_eq dp.le]
  have he := width_eq ht dp.le
  rw [center1,sub_sub_cancel] at he
  have hw : width D.v = W.v := by
    field_simp [wp.ne',tp.ne'] at he
    exact he
  rw [hw]
  rfl

def cutoff (d x : ℝ) := max x (1/(1+max d 0))

lemma cutoff_pos (d x : ℝ) : 0 < cutoff d x :=
  lt_of_lt_of_le (one_div_pos.mpr (add_pos_of_pos_of_nonneg one_pos (le_max_right d 0))) (le_max_right ..)

lemma cutoff_le (d : ℝ) {x : ℝ} (hx : x ≤ 1) : cutoff d x ≤ 1 := by
  have hi := le_max_right d 0
  exact max_le hx ((div_le_one (by linarith : 0 < 1+max d 0)).2 (by linarith))

lemma gain_cont : ContinuousOn gain (Ici (0:ℝ)) := by
  let h := fun d x => g d (cutoff d x)
  have hc : Continuous (fun z : ℝ × ℝ => cutoff z.1 z.2) := by
    unfold cutoff
    fun_prop (disch := intro p; have := le_max_right p.1 (0:ℝ); linarith)
  have hc' : Continuous (fun z : ℝ × ℝ => h z.1 z.2) :=
    (continuity.comp (continuous_fst.prodMk hc)).div hc (fun z => (cutoff_pos _ _).ne')
  have ht := (isCompact_Icc (a:=(0:ℝ)) (b:=1)).continuous_sSup (f:=h) hc'
  refine ht.continuousOn.congr ?_
  intro d hd
  obtain ⟨t,ht⟩ := exists_peak hd
  symm
  apply IsGreatest.csSup_eq
  constructor
  · rw [ht.eq]
    rcases le_total (1/(1+max d 0)) t with he|he
    · exact ⟨t,⟨ht.1.1.le,ht.1.2⟩,by simp only [h,cutoff,max_eq_left he]⟩
    rw [max_eq_left hd] at he
    refine ⟨1,⟨zero_le_one,le_rfl⟩,?_⟩
    have h1 : cutoff d 1 = 1 := le_antisymm (cutoff_le _ le_rfl) (le_max_left ..)
    unfold h
    rw [h1]
    exact le_antisymm (ht.2 _ ⟨one_pos,le_rfl⟩) (tiny hd le_rfl ht.1 he)
  rintro _ ⟨x,hx,rfl⟩
  exact gain_ge hd ⟨cutoff_pos _ _,cutoff_le _ hx.2⟩

theorem best_cont : ContinuousOn best (Ici (0:ℝ)) := by
  exact (continuousOn_const.div gain_cont (fun d hd => (gain_pos hd).ne')).congr
    (fun _ hd => best_inv hd)

lemma small_end {d t : ℝ} (hd : 0 ≤ d) (hl : d ≤ log 2) (h : Peak d t) : t = 1 := by
  by_contra ht
  have hs := h.1.2.lt_of_ne ht
  have hz := h.contact hs
  rcases hd.eq_or_lt with h0|h0
  · rw [←h0] at hz
    simp [F,h.1.1.ne'] at hz
  have he := Real.exp_le_exp.mpr hl
  rw [Real.exp_log (by norm_num : (0:ℝ)<2)] at he
  have h₁ : 0 ≤ F d 1 := by simp only [F,sub_self,mul_zero,mul_one]; linarith
  have hu := chord_strict h0 (sq_pos_of_pos h.1.1) (show t^2 < 1 by nlinarith [h.1.1])
  rw [hz,mul_zero] at hu
  exact hu.not_ge (mul_nonneg (sq_nonneg t) h₁)

theorem small_width {d : ℝ} (hd : 0 ≤ d) (hl : d ≤ log 2) : width d = 1 := by
  obtain ⟨t,ht⟩ := exists_peak hd
  have he := width_eq ht hd
  simpa only [small_end hd hl ht,ker,one_pow,sub_self,zero_mul,sub_zero,mul_one] using he

lemma interior {d t : ℝ} (hd : log 2 < d) (h : Peak d t) : t < 1 := by
  refine h.1.2.lt_of_ne fun ht => ?_
  have h₁ := h.rise
  have he := Real.exp_lt_exp.mpr hd
  rw [Real.exp_log (by norm_num : (0:ℝ)<2)] at he
  simp only [ht,one_pow,F,sub_self,mul_zero,mul_one] at h₁
  linarith

theorem unique_contact {d : ℝ} (hd : log 2 < d) :
    ∃! u : ℝ, u ∈ Ioo (0:ℝ) 1 ∧ F d u = 0 := by
  have hp := (Real.log_pos (by norm_num : (1:ℝ)<2)).trans hd
  obtain ⟨t,h⟩ := exists_peak hp.le
  have ht := interior hd h
  have hu := sq_pos_of_pos h.1.1
  have hz := h.contact ht
  refine ⟨t^2,⟨⟨hu,by nlinarith [h.1.1]⟩,hz⟩,?_⟩
  rintro u ⟨hy,he⟩
  rcases lt_trichotomy u (t^2) with hs|hs|hs
  · have ht' := chord_strict hp hy.1 hs
    simp [hz,he] at ht'
  · exact hs
  have ht' := chord_strict hp hu hs
  simp [hz,he] at ht'

end Lobe.Dual.Profile
end
