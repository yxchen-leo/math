module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Geometry.LobeTriangles.FixedExponent

@[expose] public section
noncomputable section

namespace Lobe.Dual
open Set Real Filter Polynomial MeasureTheory
open scoped Topology Interval Polynomial

namespace Stability

/-- The gap in the pointwise inequality used in the logarithm test. -/
def gap (v z : ℝ) : ℝ :=
  z - (1 + (2*v - (2/3)*v^3 - 4/3) + v^2*log z)

lemma quartic {v z : ℝ} (hv : 0 < v) (hz : 0 < z) :
    (√z-v)^2 + (v-1)^4/(3*(2*v+1)) ≤ gap v z := by
  have hp := Real.sqrt_pos.2 hz
  have h₁ := Real.log_le_sub_one_of_pos (div_pos hp hv)
  rw [Real.log_div hp.ne' hv.ne', Real.log_sqrt hz.le] at h₁
  have h₂ := Center.log_high (z := v-1) (by linarith)
  rw [show 1+(v-1)=v by ring, Center.bot] at h₂
  have he : 1/(2+4*(v-1)/3) = 3/(2*(2*v+1)) := by
    rw [div_eq_div_iff (by linarith) (by positivity)]
    ring
  rw [he] at h₂
  unfold gap
  field_simp at h₁ h₂ ⊢
  linear_combination 3*v*(2*v+1)*h₁ + 3*v^2*h₂ + 3*(2*v+1)*(Real.sq_sqrt hz.le)

lemma gap_nonpos {v z : ℝ} (hv : -1 ≤ v) (hv' : v ≤ 0) (hz : 0 < z) :
    1/3 ≤ gap v z := by
  have hs : v^2 ≤ 1 := by nlinarith
  unfold gap
  nlinarith [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hz) (sq_nonneg v),
    mul_le_mul_of_nonneg_right hs hz.le, mul_le_mul_of_nonpos_right hs hv', sq_nonneg v]

/-- A small gap forces the square root of the density ratio close to one,
uniformly over all admissible values of the test polynomial. -/
theorem gap_control {v z ε : ℝ} (hv : -1 ≤ v) (hz : 0 < z)
    (he : 0 < ε) (he' : ε ≤ 1) (h : gap v z < ε^4 / 15) :
    |√z - 1| < 2*ε := by
  have h₁ : ε^4 ≤ 1 := pow_le_one₀ he.le he'
  have hp : 0 < v := lt_of_not_ge (fun hn => by linarith [gap_nonpos hv hn hz])
  have hg := (quartic hp hz).trans_lt h
  have hh : (v-1)^4 < ε^4/15 * (3*(2*v+1)) :=
    (div_lt_iff₀ (by positivity : 0 < 3*(2*v+1))).mp (by linarith [sq_nonneg (√z-v)])
  have hv₂ : v < 2 := by
    by_contra! hv2
    have hpow := pow_le_pow_right₀ (show 1 ≤ v-1 by linarith) (show 1 ≤ (4:ℕ) by decide)
    linarith [mul_le_mul_of_nonneg_right h₁ (show 0 ≤ 3*(2*v+1) by positivity)]
  have h₄ : (v-1)^4 < ε^4 := by
    linarith [mul_lt_mul_of_pos_left hv₂ (pow_pos he 4)]
  have h₂ : ε^4 ≤ ε^2 := pow_le_pow_of_le_one he.le he' (by decide)
  have h₃ : (√z-v)^2 < ε^2 := by
    linarith [show 0 ≤ (v-1)^4/(3*(2*v+1)) by positivity, sq_pos_of_pos he]
  have h₅ : (v-1)^2 < ε^2 := by nlinarith [sq_nonneg (v-1),sq_nonneg ε]
  rw [abs_lt]
  constructor <;> nlinarith [sq_nonneg (√z-v+(v-1)),sq_nonneg (√z-v-(v-1))]

open Lobe.Fixed

variable {ι : Type*} {l : Filter ι}

/-- Logarithm of the limiting profile with the inner pair of roots divided out. -/
def residual (u j : ℝ) := log (1-j) - D.v*j - log (1-u*j)

lemma residual_rigid {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1)
    (h : residual u (1/4) - residual u (1/2) =
      residual u (1/2) - residual u (3/4)) : u = 1 := by
  have h1 : 0 < 1-u*(1/4) := by linarith [hu.2]
  have h2 : 0 < 1-u*(1/2) := by linarith [hu.2]
  have h3 : 0 < 1-u*(3/4) := by linarith [hu.2]
  have he : log ((1-u*(1/4))*(1-u*(3/4))) = log ((3/4)*(1-u*(1/2))^2) := by
    rw [Real.log_mul h1.ne' h3.ne', Real.log_mul (by norm_num)
      (pow_ne_zero 2 h2.ne'),Real.log_pow]
    unfold residual at h
    rw [show (1:ℝ)-1/4=3/4 by norm_num, show (1:ℝ)-3/4=(1-1/2)^2 by norm_num,
      Real.log_pow] at h
    push_cast at h ⊢
    linarith
  have hi := Real.log_injOn_pos (mul_pos h1 h3) (mul_pos (by norm_num : (0:ℝ) < 3/4) (sq_pos_of_pos h2)) he
  linarith only [hi]

lemma residue_limit {A r C : ι → ℝ} {n : ι → ℕ} {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1)
    (hr : Tendsto (fun k => (r k)^2) l (𝓝 u))
    (hA : Tendsto A l atTop) (hp : ∀ᶠ k in l, 0 < r k ∧ r k ≤ 1 ∧ 0 < C k)
    (h : ∀ x ∈ Ioo (0:ℝ) 1,
      Tendsto (fun k => C k * curve (A k) (n k) (r k*x)) l (𝓝 (ker D.v x)))
    {j : ℝ} (hj : j ∈ Ioo (0:ℝ) 1) :
    Tendsto (fun k => log (C k) + n k * log (1 - ((r k)^2/(A k)^2)*j)) l
      (𝓝 (residual u j)) := by
  have hsj : (√j)^2 = j := Real.sq_sqrt hj.1.le
  have hs : √j ∈ Ioo (0:ℝ) 1 := ⟨Real.sqrt_pos.2 hj.1,by nlinarith [hj.2]⟩
  have hi : 0 < ker D.v (√j) := ker_pos ⟨by linarith [hs.1], hs.2⟩
  have hq : 0 < 1-u*j := by nlinarith [hu.2,hj.1,hj.2]
  have hk := ((h _ hs).log hi.ne').sub (((tendsto_const_nhds (x:=(1:ℝ))).sub
    (hr.mul_const j)).log hq.ne')
  have hker : log (ker D.v (√j)) = log (1-j)-D.v*j := by
    rw [ker, hsj, Real.log_mul (sub_pos.mpr hj.2).ne' (Real.exp_pos _).ne', Real.log_exp,
      neg_mul, sub_eq_add_neg (log (1-j))]
  rw [hker] at hk
  apply hk.congr'
  filter_upwards [hp, hA.eventually (eventually_gt_atTop 1)] with k hk' ha
  have hu' : (r k)^2 * j < 1 :=
    (mul_le_of_le_one_left hj.1.le (pow_le_one₀ hk'.1.le hk'.2.1)).trans_lt hj.2
  have hva : 0 < (A k)^2 := by nlinarith
  have hv : 0 < 1 - ((r k)^2/(A k)^2)*j := by
    rw [sub_pos,div_mul_eq_mul_div,div_lt_iff₀ hva]
    nlinarith
  rw [curve,div_pow,mul_pow,hsj,← div_mul_eq_mul_div]
  have hne := pow_ne_zero (n k) hv.ne'
  rw [Real.log_mul hk'.2.2.ne' (mul_ne_zero (sub_pos.mpr hu').ne' hne),
    Real.log_mul (sub_pos.mpr hu').ne' hne,Real.log_pow]
  ring

lemma slope_limit (j : ℝ) :
    Tendsto (fun q : ℝ => log (1-q*j)/q) (𝓝[≠] 0) (𝓝 (-j)) := by
  have h := (((hasDerivAt_id' (0:ℝ)).mul_const j).const_sub 1).log (by simp)
  simpa [smul_eq_mul,div_eq_inv_mul] using h.tendsto_slope_zero

lemma secant {A r C : ι → ℝ} {n : ι → ℕ} {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1)
    (hr : Tendsto (fun k => (r k)^2) l (𝓝 u))
    (hA : Tendsto A l atTop) (hp : ∀ᶠ k in l, 0 < r k ∧ r k ≤ 1 ∧ 0 < C k)
    (h : ∀ x ∈ Ioo (0:ℝ) 1,
      Tendsto (fun k => C k * curve (A k) (n k) (r k*x)) l (𝓝 (ker D.v x)))
    {a b : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) (hb : b ∈ Ioo (0:ℝ) 1) (hab : a < b) :
    Tendsto (fun k => (n k : ℝ)*((r k)^2/(A k)^2)) l
      (𝓝 ((residual u a - residual u b)/(b-a))) := by
  let q (k : ι) := (r k)^2/(A k)^2
  have hq : ∀ᶠ k in l, 0 < q k := by
    filter_upwards [hp, hA.eventually (eventually_gt_atTop 0)] with k hk hk'
    exact div_pos (sq_pos_of_pos hk.1) (sq_pos_of_pos hk')
  have hq0 : Tendsto q l (𝓝[≠] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨hr.div_atTop ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hA), hq.mono fun _ hk => hk.ne'⟩
  have hd := ((slope_limit a).sub (slope_limit b)).comp hq0
  rw [show -a - -b = b-a by ring] at hd
  have he := (residue_limit hu hr hA hp h ha).sub (residue_limit hu hr hA hp h hb)
  apply (he.div hd (sub_pos.mpr hab).ne').congr'
  filter_upwards [hq, hd.eventually_ne (sub_pos.mpr hab).ne'] with k hk hn
  rw [Pi.div_apply,div_eq_iff hn,Function.comp_apply]
  change _ = (n k : ℝ)*q k * (log (1-q k*a)/q k - log (1-q k*b)/q k)
  rw [mul_sub, mul_assoc, mul_div_cancel₀ _ hk.ne', mul_assoc, mul_div_cancel₀ _ hk.ne']
  exact add_sub_add_left_eq_sub _ _ _

lemma recover_of_tendsto {A r C : ι → ℝ} {n : ι → ℕ} [l.NeBot] {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1)
    (hr : Tendsto (fun k => (r k)^2) l (𝓝 u))
    (hA : Tendsto A l atTop)
    (hp : ∀ᶠ k in l, 0 < r k ∧ r k ≤ 1 ∧ 0 < C k)
    (h : ∀ x ∈ Ioo (0:ℝ) 1,
      Tendsto (fun k => C k * curve (A k) (n k) (r k*x)) l (𝓝 (ker D.v x))) :
    Tendsto (fun k => (n k : ℝ)/(A k)^2) l (𝓝 D.v) := by
  have a : (1/4:ℝ) ∈ Ioo (0:ℝ) 1 := by norm_num
  have b : (1/2:ℝ) ∈ Ioo (0:ℝ) 1 := by norm_num
  have c : (3/4:ℝ) ∈ Ioo (0:ℝ) 1 := by norm_num
  have h₁ := secant hu hr hA hp h a b (by norm_num)
  have h₂ := secant hu hr hA hp h b c (by norm_num)
  have hh := tendsto_nhds_unique h₁ h₂
  rw [show (3:ℝ)/4-1/2=1/2-1/4 by norm_num] at hh
  have hu1 := residual_rigid hu ((div_left_inj' (by norm_num : (1:ℝ)/2-1/4 ≠ 0)).mp hh)
  subst u
  have ht := h₁.div hr one_ne_zero
  rw [show (residual 1 (1/4)-residual 1 (1/2))/(1/2-1/4)/1 = D.v by
      simp only [residual,one_mul]
      ring] at ht
  apply ht.congr'
  filter_upwards [hp] with k hk
  have hne := hk.1.ne'
  simp only [Pi.div_apply]
  field_simp

/-- Three interior observations of the rescaled profile suffice to identify
the exponent. Neither a bound on the heights nor one on the exponents is assumed. -/
theorem recover {A r C : ι → ℝ} {n : ι → ℕ} (hA : Tendsto A l atTop)
    (hp : ∀ᶠ k in l, 0 < r k ∧ r k ≤ 1 ∧ 0 < C k)
    (h : ∀ x ∈ Ioo (0:ℝ) 1,
      Tendsto (fun k => C k * curve (A k) (n k) (r k*x)) l (𝓝 (ker D.v x))) :
    Tendsto (fun k => (n k : ℝ)/(A k)^2) l (𝓝 D.v) := by
  rw [tendsto_iff_ultrafilter]
  intro F hF
  have hpr := hp.filter_mono hF
  have hc : ↑(F.map fun k => (r k)^2) ≤ 𝓟 (Icc (0 : ℝ) 1) := by
    rw [Ultrafilter.coe_map, le_principal_iff, mem_map]
    exact hpr.mono fun k hk => ⟨sq_nonneg _,pow_le_one₀ hk.1.le hk.2.1⟩
  obtain ⟨u,hu,ht⟩ := isCompact_Icc.ultrafilter_le_nhds _ hc
  rw [Ultrafilter.coe_map] at ht
  exact recover_of_tendsto hu ht (hA.mono_left hF) hpr (fun x hx => (h x hx).mono_left hF)

/-- The proof of the global bound supplies a nonnegative integrable loss at
each point of the window. Its integral is controlled by the area deficit. -/
def Budget (f : ℝ → ℝ) (e : ℝ) : Prop :=
  ∃ loss : ℝ → ℝ, IntervalIntegrable loss volume (-1) 1 ∧
    (∫ x in (-1:ℝ)..1, loss x) ≤ e ∧
    ∀ x ∈ Ioo (-1:ℝ) 1, 0 < f x ∧ 0 ≤ loss x ∧
      ∃ v : ℝ, -1 ≤ v ∧ loss x = ker D.v x * gap v (f x / ker D.v x)

lemma sample {f : ι → ℝ → ℝ} {e : ι → ℝ}
    (he : Tendsto e l (𝓝 0)) (hf : ∀ᶠ k in l, Budget (f k) (e k))
    {a b δ : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1) (hd : 0 < δ) (hδ : δ ≤ 1) :
    ∀ᶠ k in l, ∃ y ∈ Icc a b, 0 < f k y ∧ |√(f k y / ker D.v y) - 1| < 2*δ := by
  have sub : Icc a b ⊆ Ioo (-1:ℝ) 1 := fun _ hx =>
    ⟨lt_of_lt_of_le (by linarith : -1 < a) hx.1, hx.2.trans_lt hb⟩
  let f₀ := fun x => ker D.v x * (δ^4/15)
  have hc : Continuous f₀ := (ker_cont D.v).mul continuous_const
  have hpos : ∀ y ∈ Icc a b, 0 < f₀ y := fun _ hy => mul_pos (ker_pos (sub hy)) (by positivity)
  have h₀ : 0 < ∫ y in a..b, f₀ y := intervalIntegral.integral_pos hab hc.continuousOn
    (fun y hy => (hpos y ⟨hy.1.le,hy.2⟩).le) ⟨a, left_mem_Icc.mpr hab.le, hpos _ (left_mem_Icc.mpr hab.le)⟩
  filter_upwards [hf, he.eventually (gt_mem_nhds h₀)] with k hk hk'
  obtain ⟨loss,hi,hle,hg⟩ := hk
  have hn : 0 ≤ᵐ[volume.restrict (Ioc (-1:ℝ) 1)] loss := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy using (hg y hy).2.1
  have hle' := intervalIntegral.integral_mono_interval (by linarith : -1 ≤ a) hab.le hb.le hn hi
  have hsub : IntervalIntegrable loss volume a b := hi.mono_set (by
    rw [uIcc_of_le hab.le, uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)]
    exact sub.trans Ioo_subset_Icc_self)
  by_contra! hall
  apply (hle'.trans hle).not_gt
  apply lt_of_lt_of_le hk'
  refine intervalIntegral.integral_mono_on hab.le (hc.intervalIntegrable ..) hsub ?_
  intro y hy
  obtain ⟨hpos,_,v,hv,eq⟩ := hg y (sub hy)
  rw [eq]
  apply mul_le_mul_of_nonneg_left _ (ker_pos (sub hy)).le
  exact le_of_not_gt fun h => (hall y hy hpos).not_gt
    (gap_control hv (div_pos hpos (ker_pos (sub hy))) hd hδ h)

/-- Antitonicity converts the integral bound to pointwise convergence at
every interior point of the right half of the lobe. -/
lemma pointwise {f : ι → ℝ → ℝ} {e : ι → ℝ}
    (he : Tendsto e l (𝓝 0)) (hf : ∀ᶠ k in l, Budget (f k) (e k))
    (hm : ∀ᶠ k in l, AntitoneOn (f k) (Ioo 0 1)) {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    Tendsto (fun k => f k x) l (𝓝 (ker D.v x)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let g := fun p : ℝ × ℝ => ker D.v p.1 * p.2^2
  have hg : Continuous g := ((ker_cont D.v).comp continuous_fst).mul (continuous_snd.pow 2)
  obtain ⟨η,hη,hclose⟩ := Metric.continuousAt_iff.mp (hg.continuousAt (x := (x,1))) ε hε
  obtain ⟨δ,hδ,hsmall⟩ := exists_between (lt_min (lt_min hx.1 (sub_pos.mpr hx.2))
    (lt_min (by norm_num : (0:ℝ)<1) (show 0 < η/2 by positivity)))
  simp only [lt_min_iff] at hsmall
  have hleft := sample he hf (show 0 < x-δ by linarith [hsmall.1.1])
    (show x-δ < x by linarith) hx.2 hδ hsmall.2.1.le
  have hright := sample he hf hx.1 (show x < x+δ by linarith)
    (show x+δ < 1 by linarith [hsmall.1.2]) hδ hsmall.2.1.le
  filter_upwards [hleft,hright,hm] with k h₁ h₂ hmono
  have aux (y : ℝ) (dy : |y-x| ≤ δ) (hy : 0 < f k y)
      (hs : |√(f k y / ker D.v y) - 1| < 2*δ) :
      y ∈ Ioo (0:ℝ) 1 ∧ |f k y - ker D.v x| < ε := by
    have hi : y ∈ Ioo (0:ℝ) 1 :=
      ⟨by linarith [(abs_le.mp dy).1,hsmall.1.1], by linarith [(abs_le.mp dy).2,hsmall.1.2]⟩
    have hk := ker_pos (x := y) ⟨by linarith [hi.1], hi.2⟩
    have hh := hclose (x := (y,√(f k y / ker D.v y))) (by
      rw [Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq]
      exact ⟨dy.trans_lt (by linarith [hsmall.2.2]), hs.trans (by linarith [hsmall.2.2])⟩)
    refine ⟨hi, ?_⟩
    simpa only [g, Real.dist_eq, Real.sq_sqrt (div_pos hy hk).le, mul_div_cancel₀ _ hk.ne',
      one_pow,mul_one] using hh
  obtain ⟨y,hy,fy,sy⟩ := h₁
  obtain ⟨z,hz,fz,sz⟩ := h₂
  obtain ⟨yi,ay⟩ := aux y (abs_le.mpr ⟨by linarith [hy.1],by linarith [hy.2]⟩) fy sy
  obtain ⟨zi,az⟩ := aux z (abs_le.mpr ⟨by linarith [hz.1],by linarith [hz.2]⟩) fz sz
  rw [Real.dist_eq,abs_lt]
  exact ⟨by linarith [(abs_lt.mp az).1,hmono hx zi hz.1],
    by linarith [(abs_lt.mp ay).2,hmono yi hx hy.2]⟩

lemma window_budget {i j : Bool} {s t : ℝ} {g : ℝ → ℝ}
    (h : Window i j s t 0 g) :
    Budget (fun x => 2*W.v/(t-s)*g x)
      (2*W.v/(t-s) * (∫ x in (-1:ℝ)..1, g x) - J.v) := by
  obtain ⟨f,hf,he,ho⟩ := h.shape
  obtain ⟨p,hp,hg⟩ := Survey.survey Survey.complete Center.center h.s0 h.t1 h.s1 h.t0 h.sl h.tr
    le_rfl ho.yr f hf ho
  let F := totalLog f i j
  let c := 2*W.v/(t-s)
  have hst : s < t := by linarith [h.s1,h.t0]
  have hc : 0 < c := div_pos (mul_pos (by norm_num) wp) (sub_pos.mpr hst)
  have hi : IntervalIntegrable (compareF p s t F) volume (-1:ℝ) 1 := by
    have := p.cont
    apply IntervalIntegrable.add
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
    apply IntervalIntegrable.continuousOn_mul _ (p.cont.pow 2).continuousOn
    exact ((((Continuous.intervalIntegrable (u:=fun x : ℝ => D.v*x^2) (by fun_prop) _ _).sub
      (lg_int 1)).sub (lg_int (-1))).add intervalIntegrable_const).add (hf.total i j).int
  have h₁ : 1 ≤ av (compareF p s t F) := by simpa only [compare_av, le_add_iff_nonneg_right] using
    (show 1 ≤ 1 + gain p s t F from le_add_of_nonneg_right hg)
  rw [av,le_div_iff₀ jp,one_mul] at h₁
  have h₂ := hi.continuousOn_mul (ker_cont D.v).continuousOn
  have h₃ := (h.cont.intervalIntegrable (-1) 1 (μ:=volume)).const_mul c
  refine ⟨_,h₃.sub h₂,?_,?_⟩
  · rw [intervalIntegral.integral_sub h₃ h₂,intervalIntegral.integral_const_mul, ← linI_eq h₂]
    exact sub_le_sub_left h₁ _
  intro x hx
  have hn := h.pos x hx
  refine ⟨mul_pos hc hn, sub_nonneg.mpr (compare_on (hp _ hx) hst hx hn (he _ hx)),p.val x,hp _ hx,?_⟩
  have hk := ker_pos hx
  have hl : Real.log (ker D.v x) = lg 1 x+lg (-1) x - D.v*x^2 := by
    have h1 : 0 < 1+x := by linarith [hx.1]
    have h2 : 0 < 1-x := by linarith [hx.2]
    simp only [ker,lg,one_mul,neg_one_mul,← sub_eq_add_neg]
    rw [show 1-x^2 = (1+x)*(1-x) by ring,Real.log_mul (mul_pos h1 h2).ne' (Real.exp_pos _).ne',
      Real.log_mul h1.ne' h2.ne',Real.log_exp]
    ring
  rw [gap, Real.log_div (mul_pos hc hn).ne' hk.ne', Real.log_mul hc.ne' hn.ne',hl]
  unfold compareF F c
  rw [he x hx]
  field_simp
  ring

end Stability
end Lobe.Dual
end
