module

-- Math collection. Rebased project imports. See notices/sources.json.

/- Copyright 2026 Chen Yanxi. Released under Apache 2.0, see LICENSE.
   Developed with OpenAI Codex (GPT-6). See NOTICE and README.md for attribution. -/

public import Math.LinearAlgebra.TraceTilting.Strong.Cutoff

/-!
# Power moment and logarithmic form of the trace bound
-/

@[expose] public section

open Matrix MeasureTheory Set Filter Topology
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder NNReal
noncomputable section
namespace TraceStrong
variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "Mat" => Matrix n n ℂ
set_option maxHeartbeats 850000

/-- Nonnegative form of Fubini with a one-sided integrable majorant. -/
lemma product_bound {D E : Set ℝ} (hd : MeasurableSet D) (he : MeasurableSet E)
    {f : ℝ → ℝ → ℝ} {g : ℝ → ℝ}
    (hc : ContinuousOn (Function.uncurry f) (D ×ˢ E))
    (hn : ∀ x ∈ D, ∀ y ∈ E, 0 ≤ f x y)
    (hg : IntegrableOn g E)
    (hi : ∀ y ∈ E, IntegrableOn (fun x => f x y) D)
    (hb : ∀ y ∈ E, (∫ x in D, f x y) ≤ g y) :
    Integrable (Function.uncurry f) ((volume.restrict D).prod (volume.restrict E)) ∧
    (∫ p, Function.uncurry f p ∂(volume.restrict D).prod (volume.restrict E)) ≤ ∫ y in E, g y := by
  let μ : Measure ℝ := volume.restrict D
  let ν : Measure ℝ := volume.restrict E
  have hm : AEStronglyMeasurable (Function.uncurry f) (μ.prod ν) := by
    rw [show μ.prod ν = (volume.prod volume).restrict (D ×ˢ E) from Measure.prod_restrict D E]
    exact hc.aestronglyMeasurable (hd.prod he)
  have hf : Integrable (Function.uncurry f) (μ.prod ν) := by
    apply (integrable_prod_iff' hm).2
    constructor
    · filter_upwards [ae_restrict_mem (μ:=volume) he] with y hy
      exact hi y hy
    · refine Integrable.mono' hg hm.norm.prod_swap.integral_prod_right' ?_
      filter_upwards [ae_restrict_mem (μ:=volume) he] with y hy
      rw [Real.norm_of_nonneg (integral_nonneg (fun x => norm_nonneg _))]
      refine le_trans (le_of_eq ?_) (hb y hy)
      exact setIntegral_congr_fun hd fun {x} hx => Real.norm_of_nonneg (hn x hx y hy)
  refine ⟨hf,?_⟩
  rw [integral_prod_symm _ hf]
  exact setIntegral_mono_on hf.integral_prod_right hg he hb

lemma swap_bound {D E : Set ℝ} (hd : MeasurableSet D) (he : MeasurableSet E)
    {f : ℝ → ℝ → ℝ} {g : ℝ → ℝ}
    (hc : ContinuousOn (Function.uncurry f) (D ×ˢ E))
    (hn : ∀ x ∈ D, ∀ y ∈ E, 0 ≤ f x y)
    (hg : IntegrableOn g E)
    (hi : ∀ y ∈ E, IntegrableOn (fun x => f x y) D)
    (hb : ∀ y ∈ E, (∫ x in D, f x y) ≤ g y) :
    IntegrableOn (fun x => ∫ y in E, f x y) D ∧
    (∫ x in D, ∫ y in E, f x y) ≤ ∫ y in E, g y := by
  obtain ⟨hi,h⟩ := product_bound hd he hc hn hg hi hb
  rw [integral_prod _ hi] at h
  exact ⟨hi.integral_prod_left,h⟩

omit [Fintype n] [DecidableEq n] in
lemma plus_pd {P Q : Mat} (hP : P.PosSemidef) (hQ : Q.PosDef) :
    (P + Q).PosDef := add_comm P Q ▸ hQ.add_posSemidef hP

lemma rt_prod {A B : Mat} (ha : A.PosSemidef) (hb : B.PosSemidef) :
    0 ≤ rt (A*B) := by
  obtain ⟨U,x,hu,_⟩ := resolve ha.isHermitian
  rw [← rt_rot U,rot_mul,hu,dg_rt]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (ps_values ha hu i)
    (Complex.nonneg_iff.mp ((rot_ps U hb).diag_nonneg (i:=i))).1

lemma inv_drop {P Y : Mat} (hp : P.PosDef) (hy : Y.PosSemidef) :
    (P⁻¹ - (Y+P)⁻¹).PosSemidef := by
  let R := (Y+P)⁻¹
  have hi := plus_pd hy hp
  have hr : Rᴴ = R := hi.inv.isHermitian.eq
  have hs := (hp.posSemidef.conjTranspose_mul_mul_same (P⁻¹-R)).add
    (hy.conjTranspose_mul_mul_same R)
  have he : (P⁻¹-R)ᴴ * P * (P⁻¹-R) + Rᴴ * Y * R = P⁻¹ - R := by
    have hj : R * Y * R + R * P * R = R := by
      rw [← add_mul,← mul_add,show R * (Y+P) = 1 from pd_left hi,one_mul]
    rw [conjTranspose_sub,hp.inv.isHermitian.eq,hr,sub_mul,pd_left hp,sub_mul,one_mul,
      mul_sub,mul_assoc _ P P⁻¹,pd_right hp,mul_one,← sub_eq_zero]
    rw [show P⁻¹-R - (R-R*P*R) + R*Y*R - (P⁻¹-R) = R*Y*R + R*P*R - R by abel, hj,sub_self]
  rw [he] at hs
  exact hs

lemma kernel_drop {W R Q : Mat} (hw : W.IsHermitian) (hr : R.PosSemidef)
    (hq : Q.PosSemidef) (hle : (Q-R).PosSemidef) :
    kernel W R ≤ kernel W Q := by
  have a := rt_prod (hr.conjTranspose_mul_mul_same W) hle
  have b := rt_prod (hq.conjTranspose_mul_mul_same W) hle
  rw [hw.eq,mul_sub,rt_sub,rt_cycle (W*R),← mul_assoc] at a
  rw [hw.eq,mul_sub,rt_sub] at b
  have he : rt (Q*W*R*W) = rt (W*Q*W*R) := rt_cycle (Q*W) R W |>.trans
    (by simp only [mul_assoc])
  unfold kernel
  linarith

def shift (Y : Mat) (v : ℝ) := Y + v • (1 : Mat)

omit [Fintype n] in
lemma shift_pd {Y : Mat} (hy : Y.PosSemidef) {v : ℝ} (hv : 0 < v) :
    (shift Y v).PosDef := plus_pd hy (PosDef.one.smul hv)

lemma pow_ps (X : Mat) (s : ℝ) : (X^s).PosSemidef :=
  nonneg_iff_posSemidef.mp CFC.rpow_nonneg

def major (s : ℝ) (X Y : Mat) (v : ℝ) :=
  s*betaC s * (rt (X*(v • (1 : Mat))^(s-1)) - rt (X*(shift Y v)^(s-1)))

lemma major_mass {Y : Mat} (hy : Y.PosSemidef) (X : Mat) {s : ℝ} (hs : s ∈ Ioo 0 1) :
    Mass (major s X Y) (betaC s * rt (X * Y^s)) := by
  obtain ⟨U,y,hu,_⟩ := resolve hy.isHermitian
  have hn := ps_values hy hu
  have hh := Mass.sum fun i =>
    (Mass.tailDiff hs (hn i)).mul (betaC s * ((rot U X) i i).re)
  apply hh.cong
  · intro v hv
    have a : rot U (v • (1 : Mat)) = dg (fun _ => v) := by rw [rot_smul,rot_one,dg_const]
    have b : rot U (shift Y v) = dg (fun i => y i+v) := by rw [shift,rot_add,hu,a,dg_add]
    rw [major,rt_mul X,rt_mul X,← rt_rot U ((v • (1:Mat))^(s-1) * X),
       ← rt_rot U ((shift Y v)^(s-1)*X),rot_mul,rot_mul,
       rot_pow (PosSemidef.one.smul hv.le) a,rot_pow (shift_pd hy hv).posSemidef b,
       dg_rt,dg_rt,← Finset.sum_sub_distrib,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  · rw [rt_mul X,← rt_rot U,rot_mul,rot_pow hy hu,dg_rt,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

/- The variable t is the reciprocal of the mixture parameter in the companion paper. -/
def doubleGap (s : ℝ) (X Y : Mat) (t v : ℝ) :=
  weight s X (v • (1 : Mat)) t - weight s X (shift Y v) t

lemma gap_slice {X Y : Mat} (hx : X.PosDef) (hy : Y.PosSemidef)
    {s v : ℝ} (hs : s ∈ Ioo 0 1) (hv : 0 < v) :
    IntegrableOn (fun t => doubleGap s X Y t v) (Ioi 0) ∧
    (∫ t in Ioi (0 : ℝ), doubleGap s X Y t v) ≤ major s X Y v := by
  obtain ⟨a,ma,_,ha⟩ := weighted hx (PosDef.one.smul hv) hs
  obtain ⟨b,mb,hb,_⟩ := weighted hx (shift_pd hy hv) hs
  have hm : Mass (fun t => doubleGap s X Y t v) (a-b) := ma.sub mb
  exact ⟨hm.1, by rw [hm.2,ha v hv rfl,major,mul_sub]; exact sub_le_sub_left hb _⟩

lemma gap_nn {X Y : Mat} (hx : X.PosDef) (hy : Y.PosSemidef)
    (s : ℝ) {t v : ℝ} (ht : 0 < t) (hv : 0 < v) : 0 ≤ doubleGap s X Y t v := by
  have hp := (PosDef.one.smul (n:=n) (R:=ℂ) hv).add_posSemidef (hx.posSemidef.smul ht.le)
  rw [doubleGap,sub_nonneg,weight,weight,shift,add_assoc]
  exact mul_le_mul_of_nonneg_left
    (kernel_drop (pow_ps _ _).isHermitian (plus_pd hy hp).inv.posSemidef hp.inv.posSemidef
      (inv_drop hp hy)) (Real.rpow_nonneg ht.le _)

omit [DecidableEq n] in
lemma rt_cont : Continuous (rt (n:=n)) := by
  simp only [funext (fun A : Mat => rt_sum A)]
  exact continuous_finsetSum _ fun i _ => Complex.continuous_re.comp
    (continuous_id.matrix_elem i i)

omit [DecidableEq n] in
lemma ker_cont (W : Mat) : Continuous (kernel W) :=
  rt_cont.comp (show Continuous (fun R : Mat => W * R * W * R) by fun_prop)

lemma weight_cont {X Y : Mat} (hx : X.PosDef) (hy : Y.PosSemidef) (s : ℝ)
    {p : ℝ × ℝ} (ht : 0 < p.1) (hv : 0 < p.2) :
    ContinuousAt (fun z : ℝ × ℝ => weight s X (shift Y z.2) z.1) p := by
  let f (z : ℝ × ℝ) := shift Y z.2 + z.1 • X
  have hf : Continuous f := by unfold f shift; fun_prop
  have hp : (f p).PosDef := (shift_pd hy hv).add_posSemidef (hx.posSemidef.smul ht.le)
  exact ((Real.continuousAt_rpow_const p.1 s (.inl ht.ne')).comp continuousAt_fst).mul
    ((ker_cont _).continuousAt.comp ((inv_cont hp).comp hf.continuousAt))

/-- Divided difference of the logarithm, with its continuous diagonal value. -/
def ld (a b : ℝ) := if a = b then a⁻¹ else (Real.log a - Real.log b)/(a-b)

@[simp] lemma ld_self (a : ℝ) : ld a a = a⁻¹ := ite_eq_left rfl

lemma ld_swap (a b : ℝ) : ld a b = ld b a := by
  by_cases h : a=b
  · rw [h]
  simp only [ld,h,Ne.symm h,ite_false]
  rw [← neg_div_neg_eq,neg_sub,neg_sub]

lemma inv_tail (b : ℝ) : Tendsto (fun t : ℝ => (b+t)⁻¹) atTop (𝓝 0) := by
  exact tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ _ tendsto_id)

lemma Mass.log_mean {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Mass (fun t : ℝ => (a+t)⁻¹ * (b+t)⁻¹) (ld a b) := by
  have hn (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) : 0 ≤ (a+t)⁻¹ * (b+t)⁻¹ :=
    mul_nonneg (inv_nonneg.mpr (add_pos ha ht).le) (inv_nonneg.mpr (add_pos hb ht).le)
  by_cases h : a=b
  · subst b
    let f := fun t : ℝ => -(a+t)⁻¹
    have hd (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) :
        HasDerivAt f ((a+t)⁻¹ * (a+t)⁻¹) t := by
      convert (((hasDerivAt_id' t).const_add a).fun_inv (add_pos ha ht).ne').neg using 1
      simp [sq,neg_div]
    have hc := (((continuousAt_const.add continuousAt_id).inv₀ (by simpa using ha.ne')).neg :
      ContinuousAt f 0)
    have ht : Tendsto f atTop (𝓝 0) := by simpa [f] using (inv_tail a).neg
    convert Mass.prim hc.continuousWithinAt hd hn ht using 1
    simp
  let f := fun t : ℝ => (Real.log (a+t)-Real.log (b+t))/(b-a)
  have hd (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) :
      HasDerivAt f ((a+t)⁻¹ * (b+t)⁻¹) t := by
    have e := (((hasDerivAt_id' t).const_add a).log (add_pos ha ht).ne').sub
      (((hasDerivAt_id' t).const_add b).log (add_pos hb ht).ne')
    convert e.div_const (b-a) using 1
    have ht' : 0 < t := ht
    have he : b-a ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    field_simp; ring
  have hc : ContinuousAt f 0 := by
    unfold f
    fun_prop (disch:=simp [ha.ne',hb.ne'])
  have hv : Tendsto (fun t : ℝ => (a+t)/(b+t)) atTop (𝓝 1) := by
    have he := ((inv_tail b).const_mul (a-b)).const_add 1
    rw [mul_zero,add_zero] at he
    refine he.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    field_simp; ring
  have ht : Tendsto f atTop (𝓝 0) := by
    have he := (hv.log (by norm_num)).div_const (b-a)
    rw [Real.log_one,zero_div] at he
    refine he.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    simp only [f, Real.log_div (add_pos ha ht).ne' (add_pos hb ht).ne']
  convert Mass.prim hc.continuousWithinAt hd hn ht using 1
  simp only [ld,ite_eq_right h,f,add_zero,zero_sub]
  rw [← div_neg,neg_sub]

def mix (a b r : ℝ) := r*a+(1-r)*b

lemma mix_pos {a b r : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : r ∈ Icc (0 : ℝ) 1) :
    0 < mix a b r := by
  rcases hr.1.eq_or_lt with h|h
  · simpa [mix,← h] using hb
  exact add_pos_of_pos_of_nonneg (mul_pos h ha) (mul_nonneg (sub_nonneg.mpr hr.2) hb.le)

def Avg (f : ℝ → ℝ) (a : ℝ) :=
  IntegrableOn f (Ioc 0 1) ∧ (∫ t in Ioc (0 : ℝ) 1, f t) = a

namespace Avg
variable {f g : ℝ → ℝ} {a b : ℝ}

lemma cong (hf : Avg f a) (he : ∀ t ∈ Ioc (0:ℝ) 1, f t = g t) (hab : a=b) :
    Avg g b :=
  ⟨(integrableOn_congr_fun (show EqOn f g (Ioc 0 1) from fun t => he t)
    measurableSet_Ioc).mp hf.1,
   (setIntegral_congr_fun measurableSet_Ioc (fun {t} ht => he t ht)).symm.trans (hf.2.trans hab)⟩

lemma mul (hf : Avg f a) (c : ℝ) : Avg (fun t => c*f t) (c*a) :=
  ⟨Integrable.const_mul hf.1 c, by rw [integral_const_mul,hf.2]⟩

lemma sub (hf : Avg f a) (hg : Avg g b) : Avg (fun t => f t-g t) (a-b) :=
  ⟨hf.1.sub hg.1,by rw [integral_sub hf.1 hg.1,hf.2,hg.2]⟩

lemma sum {ι : Type*} [Fintype ι] {p : ι → ℝ → ℝ} {v : ι → ℝ}
    (h : ∀ i, Avg (p i) (v i)) : Avg (fun t => ∑ i, p i t) (∑ i, v i) := by
  refine ⟨integrable_finsetSum _ (fun i _ => (h i).1),?_⟩
  rw [integral_finsetSum _ fun i _ => (h i).1]
  exact Finset.sum_congr rfl (fun i _ => (h i).2)

lemma reciprocal (ha : 0 < a) (hb : 0 < b) :
    Avg (fun r => (mix a b r)⁻¹) (ld a b) := by
  have hc : ContinuousOn (fun r => (mix a b r)⁻¹) (Icc (0 : ℝ) 1) :=
    (show ContinuousOn (mix a b) (Icc 0 1) by unfold mix; fun_prop).inv₀
      (fun _ hr => (mix_pos ha hb hr).ne')
  have hi := hc.integrableOn_Icc (μ:=volume)
  refine ⟨hi.mono_set Ioc_subset_Icc_self,?_⟩
  rw [← intervalIntegral.integral_of_le zero_le_one]
  by_cases h : a=b
  · subst b
    have hm : mix a a = fun _ => a := funext fun r => by unfold mix; ring
    rw [hm,intervalIntegral.integral_const,ld_self]; simp
  let f := fun r => Real.log (mix a b r)/(a-b)
  have hd : ∀ r ∈ uIcc (0:ℝ) 1, HasDerivAt f (mix a b r)⁻¹ r := by
    rw [uIcc_of_le zero_le_one]
    intro r hr
    have hd' : HasDerivAt (mix a b) (a-b) r := by
      unfold mix
      simpa [Pi.add_def,Pi.sub_def,sub_eq_add_neg] using
        (((hasDerivAt_id' r).mul_const a).add (((hasDerivAt_id' r).const_sub 1).mul_const b))
    convert (hd'.log (mix_pos ha hb hr).ne').div_const (a-b) using 1
    have hn := sub_ne_zero.mpr h
    have hz := (mix_pos ha hb hr).ne'
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr hi)]
  simp [f,mix,ld,h,sub_div]
end Avg

/-- Quadratic form of the derivative of log at S, evaluated on W. -/
def logForm (S W : Mat) :=
  ∫ v in Ioi (0:ℝ), kernel W (shift S v)⁻¹

lemma kernel_diag_right (x : n → ℝ) {W : Mat} (hw : W.IsHermitian) :
    kernel W (dg x) = ∑ i, ∑ j, x i * x j * en (W i j) := by
  rw [kernel, rt_cycle,← mul_assoc, dg_sandwich x x hw]

lemma log_spectral {S W : Mat} (hs : S.PosDef) (hw : W.IsHermitian)
    {U : unitaryGroup n ℂ} {x : n → ℝ} (hu : rot U S = dg x) :
    Mass (fun v => kernel W (shift S v)⁻¹)
      (∑ i, ∑ j, en (rot U W i j) * ld (x i) (x j)) := by
  have hx := pd_values hs hu
  apply (Mass.sum fun i => Mass.sum fun j =>
    (Mass.log_mean (hx i) (hx j)).mul (en (rot U W i j))).cong _ rfl
  intro v hv
  rw [rot_kernel U,rot_inv U (shift_pd hs.posSemidef hv),shift,rot_add,rot_smul,
    hu,rot_one,← dg_const,dg_add,inv_dg (fun i => add_pos (hx i) hv),
    kernel_diag_right _ (rot_herm U hw)]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma log_mass {S W : Mat} (hs : S.PosDef) (hw : W.IsHermitian) :
    Mass (fun v => kernel W (shift S v)⁻¹) (logForm S W) := by
  obtain ⟨U,x,hu,_⟩ := resolve hs.isHermitian
  exact Mass.eval (log_spectral hs hw hu).1

lemma log_X {X : Mat} (hx : X.PosDef) (s : ℝ) :
    logForm X (X^(1+s/2)) = rt (X^(1+s)) := by
  obtain ⟨U,x,hu,_⟩ := resolve hx.isHermitian
  have hx' := pd_values hx hu
  refine (log_spectral hx (pow_ps X (1+s/2)).isHermitian hu).2.trans ?_
  rw [rot_pow hx.posSemidef hu,← rt_rot U (X^(1+s)),rot_pow hx.posSemidef hu,rt_dg]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · rw [dg,diagonal_apply_eq,ld_self]
    simp only [en,Complex.normSq_ofReal]
    rw [Real.rpow_add (hx' i), Real.rpow_add (hx' i) 1 s, Real.rpow_one, ← pow_split (hx' i) s]
    have hp := hx' i
    field_simp
  · intro j _ h
    simp [dg,Ne.symm h]
  · simp

lemma scale_inv {A : Mat} (ha : A.PosDef) {t : ℝ} (ht : 0 < t) :
    (t • A)⁻¹ = t⁻¹ • A⁻¹ := by
  apply inv_eq_right_inv
  rw [Matrix.smul_mul,Matrix.mul_smul,pd_right ha, smul_inv_smul₀ ht.ne']

lemma log_scale {X W : Mat} (hx : X.PosDef) (hw : W.IsHermitian) {t : ℝ} (ht : 0 < t) :
    t * logForm (t • X) W = logForm X W := by
  have eq := ((log_mass (hx.smul ht) hw).dilate ht).mul t
  rw [← eq.2, logForm]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro v hv
  dsimp only
  rw [show shift (t • X) (t*v) = t • shift X v by rw [shift,shift,smul_add,smul_smul],
      scale_inv (shift_pd hx.posSemidef hv) ht, kernel,kernel,
      Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul,rt_smul,rt_smul]
  field_simp

def deficit (s : ℝ) (X Y W : Mat) (t : ℝ) :=
  t^(s-1) * (logForm X W - t * logForm (Y+t • X) W)

lemma gap_evaluate {X Y : Mat} (hx : X.PosDef) (hy : Y.PosSemidef)
    (s : ℝ) {t : ℝ} (ht : 0 < t) :
    (∫ v in Ioi (0 : ℝ), doubleGap s X Y t v) = deficit s X Y (X^(1+s/2)) t := by
  let W := X^(1+s/2)
  have hw := (pow_ps X (1+s/2)).isHermitian
  have h := ((log_mass (hx.smul ht) hw).sub
    (log_mass (plus_pd hy (hx.smul ht)) hw)).mul (t^s)
  rw [deficit, ← log_scale hx hw ht, Real.rpow_sub_one ht.ne']
  refine (setIntegral_congr_fun measurableSet_Ioi (g:=fun v : ℝ =>
    t^s * (kernel W (shift (t • X) v)⁻¹ - kernel W (shift (Y+t • X) v)⁻¹)) ?_).trans
    (h.2.trans ?_)
  · intro v _
    dsimp only [doubleGap,weight,shift,W]
    rw [mul_sub,add_comm (t • X),add_right_comm Y]
  · field_simp

def kappa (s : ℝ) := s^s * (1-s)^(1-s)

lemma kappa_pos {s : ℝ} (hs : s ∈ Ioo 0 1) : 0 < kappa s :=
  mul_pos (Real.rpow_pos_of_pos hs.1 _) (Real.rpow_pos_of_pos (sub_pos.mpr hs.2) _)

lemma kappa_scalar {s y : ℝ} (hs : s ∈ Ioo 0 1) (hy : 0 ≤ y) :
    y/(1+y) ≤ kappa s * y^s ∧
    (y/(1+y) = kappa s * y^s ↔ y=0 ∨ s*y=1-s) := by
  rcases hy.eq_or_lt with hz|hy
  · simp [← hz,Real.zero_rpow hs.1.ne']
  have ha := hs.1
  have hb := sub_pos.mpr hs.2
  have hsum : s+(1-s)=1 := by ring
  have hm := Real.geom_mean_le_arith_mean2_weighted ha.le hb.le
    (inv_nonneg.mpr ha.le) (div_nonneg hy.le hb.le) hsum
  have he := Real.geom_mean_eq_arith_mean2_weighted_iff_of_pos ha hb
    (inv_nonneg.mpr ha.le) (div_nonneg hy.le hb.le) hsum
  have hip : s⁻¹ = y/(1-s) ↔ s*y=1-s := by field_simp; constructor <;> intro h <;> linarith
  have hf : s⁻¹^s * (y/(1-s))^(1-s) = y / (kappa s * y^s) := by
    rw [Real.inv_rpow ha.le, Real.div_rpow hy.le hb.le, Real.rpow_sub hy, Real.rpow_one,kappa]
    field_simp
  rw [hf, mul_inv_cancel₀ ha.ne',mul_div_cancel₀ _ hb.ne'] at hm he
  have hm' := (div_le_iff₀ (mul_pos (kappa_pos hs) (Real.rpow_pos_of_pos hy s))).mp hm
  rw [hip, div_eq_iff (mul_pos (kappa_pos hs) (Real.rpow_pos_of_pos hy s)).ne'] at he
  rw [div_le_iff₀ (by positivity : 0 < 1+y), div_eq_iff (by positivity : 1+y ≠ 0),
    mul_comm _ (1+y), or_iff_right hy.ne']
  exact ⟨hm',he⟩

def quad (A : Mat) (v : n → ℂ) := (star v ⬝ᵥ A *ᵥ v).re

lemma quad_diag (V : Mat) (d : n → ℝ) (v : n → ℂ) :
    quad (V * dg d * Vᴴ) v = ∑ i, en ((Vᴴ *ᵥ v) i) * d i := by
  rw [quad,← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec _ V,
    ← conjTranspose_conjTranspose V,← star_mulVec]
  simp only [conjTranspose_conjTranspose]
  rw [dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dg,mulVec_diagonal, Pi.star_apply,mul_comm (star _), mul_assoc, en_mul]
  simp [mul_comm]

omit [DecidableEq n] in
lemma quad_cont (v : n → ℂ) : Continuous (fun A : Mat => quad A v) := by
  simp only [quad,mulVec, dotProduct]
  fun_prop

lemma quad_empty {A : Mat} {V : Mat} (hu : IsUnit V) (ha : Vᴴ * A * V = 1)
    (v : n → ℂ) : quad A⁻¹ v = ∑ i, en ((Vᴴ *ᵥ v) i) := by
  have hv : Vᴴ * A * V = dg (fun _ => 1) := by rw [ha,dg_const,one_smul]
  rw [pencil_inv hu hv (fun _ => zero_lt_one),quad_diag]
  simp

lemma quad_res {A B V : Mat} {p : n → ℝ} (hu : IsUnit V) (ha : Vᴴ * A * V = 1)
    (hb : Vᴴ*B*V = dg p) (hp : ∀ i, 0 ≤ p i) (v : n → ℂ) {t : ℝ} (ht : 0 < t) :
    quad (B + t • A)⁻¹ v = ∑ i, en ((Vᴴ *ᵥ v) i) * (p i+t)⁻¹ := by
  have hv : Vᴴ * (B+t • A) * V = dg (fun i => p i+t) := by
    rw [mul_add,add_mul,Matrix.mul_smul, Matrix.smul_mul,hb,ha,← dg_const,dg_add]
  rw [pencil_inv hu hv (fun i => add_pos_of_nonneg_of_pos (hp i) ht),quad_diag]

def prof (A B : Mat) (v : n → ℂ) (t : ℝ) := quad A⁻¹ v - t*quad (B + t • A)⁻¹ v

lemma prof_formula {A B V : Mat} {p : n → ℝ} (hu : IsUnit V) (ha : Vᴴ * A * V = 1)
    (hb : Vᴴ*B*V = dg p) (hp : ∀ i, 0 ≤ p i) (v : n → ℂ) {t : ℝ} (ht : 0 < t) :
    prof A B v t = ∑ i, en ((Vᴴ *ᵥ v) i) * (p i/(t+p i)) := by
  rw [prof,quad_empty hu ha,quad_res hu ha hb hp v ht,Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi := hp i
  rw [add_comm t]
  field_simp
  ring

lemma prof_nn {A B : Mat} (ha : A.PosDef) (hb : B.PosSemidef) (v : n → ℂ)
    {t : ℝ} (ht : 0 < t) : 0 ≤ prof A B v t := by
  obtain ⟨V,p,hu,ha',hb',hp⟩ := pencil ha hb
  rw [prof_formula hu ha' hb' hp v ht]
  exact Finset.sum_nonneg fun i _ =>
    mul_nonneg (en_nn _) (div_nonneg (hp i) (add_nonneg ht.le (hp i)))

lemma prof_bound {A B : Mat} (ha : A.PosDef) (hb : B.PosSemidef) (v : n → ℂ)
    {s : ℝ} (hs : s ∈ Ioo 0 1) :
    betaC s * prof A B v 1 ≤ kappa s * ∫ t in Ioi (0:ℝ), t^(s-1)*prof A B v t := by
  obtain ⟨V,p,hu,ha',hb',hp⟩ := pencil ha hb
  let e := fun i => en ((Vᴴ *ᵥ v) i)
  have hm : Mass (fun t => t^(s-1)*prof A B v t)
      (∑ i, e i * (p i^s * betaC s)) := by
    refine (Mass.sum fun i => (Mass.power hs (hp i)).mul (e i)).cong ?_ rfl
    intro t ht
    rw [prof_formula hu ha' hb' hp v ht, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by dsimp [e]; ring
  rw [hm.2,prof_formula hu ha' hb' hp v zero_lt_one,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have he : 0 ≤ e i := en_nn _
  change betaC s * (e i * _) ≤ _
  convert mul_le_mul_of_nonneg_left (kappa_scalar hs (hp i)).1
    (mul_nonneg (beta_pos hs).le he) using 1 <;> ring

/-- Matrix of the map Z ↦ r SZ + (1-r) ZS in column order. -/
def liftOp (r : ℝ) (S : Mat) : Matrix (n × n) (n × n) ℂ :=
  r • kroneckerMap (· * ·) (1 : Mat) S + (1-r) • kroneckerMap (· * ·) Sᵀ (1 : Mat)

lemma lift_vec (r : ℝ) (S Z : Mat) :
    liftOp r S *ᵥ Z.vec = (r • (S*Z)+(1-r) • (Z*S)).vec := by
  simp only [liftOp,add_mulVec,smul_mulVec,kronecker_mulVec_vec,transpose_one,
    transpose_transpose,Matrix.mul_one,Matrix.one_mul,vec_smul,vec_add]

omit [Fintype n] in
lemma lift_add (r t : ℝ) (S T : Mat) :
    liftOp r (S+t • T) = liftOp r S + t • liftOp r T := by
  simp only [liftOp,transpose_add,transpose_smul,kronecker_add,add_kronecker,
    smul_kronecker,kronecker_smul,smul_add]
  rw [smul_comm r t,smul_comm (1-r) t,add_add_add_comm]

lemma lift_pd {r : ℝ} (hr : r ∈ Ioc 0 1) {S : Mat} (hs : S.PosDef) :
    (liftOp r S).PosDef :=
  ((PosDef.one.kronecker hs).smul hr.1).add_posSemidef
    ((hs.posSemidef.transpose.kronecker PosSemidef.one).smul (sub_nonneg.mpr hr.2))

lemma lift_ps {r : ℝ} (hr : r ∈ Ioc 0 1) {S : Mat} (hs : S.PosSemidef) :
    (liftOp r S).PosSemidef :=
  ((PosSemidef.one.kronecker hs).smul hr.1.le).add
    ((hs.transpose.kronecker PosSemidef.one).smul (sub_nonneg.mpr hr.2))

omit [Fintype n] in
lemma lift_cont (S : Mat) : Continuous (fun r => liftOp r S) := by
  unfold liftOp
  fun_prop

lemma rot_back (U : unitaryGroup n ℂ) (A : Mat) : rot U ((U:Mat)*A*(U:Mat)ᴴ) = A := by
  unfold rot
  simp only [← mul_assoc, u_left, one_mul]
  rw [mul_assoc, u_left, mul_one]

/- Solve the Sylvester equation in a spectral basis, then return to column coordinates. -/
lemma lift_ratio {S : Mat} (hs : S.PosDef) (W : Mat)
    {U : unitaryGroup n ℂ} {x : n → ℝ} (hu : rot U S = dg x) {r : ℝ}
    (hr : r ∈ Ioc 0 1) :
    quad (liftOp r S)⁻¹ W.vec = ∑ i, ∑ j, en (rot U W i j) * (mix (x i) (x j) r)⁻¹ := by
  let T : Mat := of fun i j => ((mix (x i) (x j) r)⁻¹ : ℝ) • (rot U W i j)
  let Z : Mat := (U:Mat) * T * (U:Mat)ᴴ
  have hz : rot U Z = T := rot_back U T
  have hx := pd_values hs hu
  have hz' : r • (S*Z) + (1-r) • (Z*S) = W := by
    apply rot_inj U
    rw [rot_add,rot_smul,rot_smul,rot_mul U S Z,rot_mul U Z S,hu,hz]
    ext i j
    have hm := (mix_pos (hx i) (hx j) (Ioc_subset_Icc_self hr)).ne'
    simp only [Matrix.smul_apply,Matrix.add_apply, dg,diagonal_mul,mul_diagonal,T,of_apply,
      Complex.real_smul,Complex.ofReal_sub,Complex.ofReal_one]
    have hm' : (mix (x i) (x j) r : ℂ) ≠ 0 := by exact_mod_cast hm
    rw [Complex.ofReal_inv]
    field_simp
    simp [mix]
    ring
  have he : (liftOp r S)⁻¹ *ᵥ W.vec = Z.vec := by
    have hv := lift_vec r S Z
    rw [hz'] at hv
    rw [← hv, mulVec_mulVec,pd_left (lift_pd hr hs),one_mulVec]
  rw [quad,he,star_vec_dotProduct_vec]
  change rt (Wᴴ * Z) = _
  rw [← rt_rot U,rot_mul,rot_star,hz,rt_mul,rt_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_apply,Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [T, of_apply, conjTranspose_apply, Complex.real_smul,mul_assoc,en_mul]
  simp [mul_comm]

lemma lift_avg {S W : Mat} (hs : S.PosDef) (hw : W.IsHermitian) :
    Avg (fun r => quad (liftOp r S)⁻¹ W.vec) (logForm S W) := by
  obtain ⟨U,x,hu,_⟩ := resolve hs.isHermitian
  have hx := pd_values hs hu
  refine (Avg.sum fun i => Avg.sum fun j =>
    (Avg.reciprocal (hx i) (hx j)).mul (en (rot U W i j))).cong ?_
      (log_spectral hs hw hu).2.symm
  exact fun _ hr => (lift_ratio hs W hu hr).symm

def gapAt (X Y W : Mat) (r t : ℝ) := prof (liftOp r X) (liftOp r Y) W.vec t

lemma gap_avg {X Y W : Mat} (hx : X.PosDef) (hy : Y.PosSemidef) (hw : W.IsHermitian)
    {t : ℝ} (ht : 0 < t) :
    Avg (fun r => gapAt X Y W r t) (logForm X W - t * logForm (Y+t • X) W) := by
  refine ((lift_avg hx hw).sub ((lift_avg (plus_pd hy (hx.smul ht)) hw).mul t)).cong ?_ rfl
  intro r _
  rw [lift_add]; rfl

lemma gap_cont {X Y : Mat} (hx : X.PosDef) (hy : Y.PosSemidef) (W : Mat) (s : ℝ) :
    ContinuousOn (Function.uncurry fun r t => t^(s-1) * gapAt X Y W r t)
      ((Ioc 0 1) ×ˢ (Ioi 0)) := by
  rintro ⟨r,t⟩ ⟨hr,ht⟩
  change r ∈ Ioc (0:ℝ) 1 at hr
  change 0 < t at ht
  apply ContinuousAt.continuousWithinAt
  have ca := ((lift_cont X).comp continuous_fst).continuousAt (x:=(r,t))
  have cb := ((lift_cont Y).comp continuous_fst).continuousAt (x:=(r,t))
  have ct := continuous_snd.continuousAt (x:=(r,t))
  have ha := lift_pd hr hx
  have hb := lift_ps hr hy
  apply ContinuousAt.mul ((ct.rpow_const (by exact Or.inl ht.ne')))
  have ia := (inv_cont ha).comp (x:=(r,t)) ca
  have ib := (inv_cont (plus_pd hb (ha.smul ht))).comp (x:=(r,t)) (cb.add (ct.smul ca))
  exact ((quad_cont W.vec).continuousAt.comp (x:=(r,t)) ia).sub
    (ct.mul ((quad_cont W.vec).continuousAt.comp (x:=(r,t)) ib))

end TraceStrong
end
