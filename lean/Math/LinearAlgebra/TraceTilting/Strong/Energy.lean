module

-- Math collection. Rebased project imports. See notices/sources.json.

/- Copyright 2026 Chen Yanxi. Released under Apache 2.0, see LICENSE.
   Developed with OpenAI Codex (GPT-6). See NOTICE and README.md for attribution. -/

public import Math.LinearAlgebra.TraceTilting.Strong.Hierarchy

/-!
# A second remainder from the power moment and its singular limit
-/

@[expose] public section

open Matrix MeasureTheory Set Filter Topology
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder NNReal
noncomputable section
namespace TraceStrong
variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "Mat" => Matrix n n ℂ
set_option maxHeartbeats 850000

/-- The commutator with the positive resolvent is measured on both sides
by the square root of W. -/
def energy (s : ℝ) (X R : Mat) :=
  hsSq (X^((1+s/2)/2) * (X*R - R*X) * X^((1+s/2)/2))

def stabWeight (s : ℝ) (X P : Mat) (t : ℝ) :=
  t^s * energy s X (P+t • X)⁻¹

lemma energy_diag {X : Mat} (hx : X.PosDef) {U : unitaryGroup n ℂ} {x : n → ℝ}
    (hu : rot U X = dg x) (R : Mat) (s : ℝ) :
    energy s X R = ∑ j, ∑ i,
      x j^(1+s/2)*x i^(1+s/2)*(x j-x i)^2 * en (rot U R j i) := by
  rw [energy,← hs_rot U]
  simp only [rot_mul,rot_sub,rot_pow hx.posSemidef hu,hu,hs_formula]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have h (a b c d : ℝ) (z : ℂ) :
      (a:ℂ) * ((b:ℂ) * z - z*(c:ℂ)) * (d:ℂ) = ((a*d*(b-c) : ℝ) : ℂ) * z := by
    push_cast; ring
  simp only [dg,diagonal_mul,mul_diagonal,Matrix.sub_apply,h,en_real,mul_pow,
    pow_split (pd_values hx hu _)]

lemma energy_mass {X P : Mat} (hx : X.PosDef) (hp : P.PosDef)
    {s : ℝ} (hs : s ∈ Ioo 0 1) {U : unitaryGroup n ℂ} {x : n → ℝ}
    (hu : rot U X = dg x) :
    Mass (stabWeight s X P) (∑ j, ∑ i,
      (x j^(1+s/2)*x i^(1+s/2)*(x j-x i)^2) * moment s (rot U P) x j i) := by
  apply (Mass.sum fun j => Mass.sum fun i =>
    (moment_mass (rot_pd U hp) (pd_values hx hu) hs j i).mul
      (x j^(1+s/2)*x i^(1+s/2)*(x j-x i)^2)).cong _ rfl
  intro t ht
  have hpx := hp.add_posSemidef (hx.posSemidef.smul ht.le)
  rw [stabWeight,energy_diag hx hu,Finset.mul_sum,rot_inv U hpx,rot_add,rot_smul,hu]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by unfold res; ring

/-- A quantitative version of the weighted trace estimate. -/
theorem weighted_stability {X P : Mat} (hx : X.PosDef) (hp : P.PosDef)
    {s M : ℝ} (hs : s ∈ Ioo 0 1) (hM : ‖X‖ ≤ M) :
    IntegrableOn (stabWeight s X P) (Ioi 0) ∧
      s*betaC s*rt (X*P^(s-1)) + rho s M * (∫ t in Ioi 0, stabWeight s X P t) ≤
      ∫ t in Ioi 0, weight s X P t := by
  obtain ⟨U,x,hu,_⟩ := resolve hx.isHermitian
  have hx' := pd_values hx hu
  have hp' := rot_pd U hp
  have hv := energy_mass hx hp hs hu
  have h : Mass (weight s X P) (∑ j, ∑ i,
      x j^(1+s/2)*x i^(1+s/2)*moment s (rot U P) x j i) := by
    refine (kernel_diag hp' hx' hs (fun i => x i^(1+s/2))).cong ?_ rfl
    intro t ht
    have hi := hp.add_posSemidef (hx.posSemidef.smul ht.le)
    rw [weight,rot_kernel U (X^(1+s/2)),rot_inv U hi,rot_add,rot_smul,
      rot_pow hx.posSemidef hu,hu]
    rfl
  refine ⟨hv.1,?_⟩
  rw [hv.2,h.2,← rt_rot U,rot_mul,rot_rpow U hp.posSemidef,hu,← le_sub_iff_add_le]
  apply (cutoff hp' hx' hs (eig_cap hx.isHermitian hu hM)).trans
  simp only [discounted, sub_mul,Finset.sum_sub_distrib,Finset.mul_sum,mul_assoc,le_refl]

def quadrant : Measure (ℝ × ℝ) :=
  ((volume : Measure ℝ).restrict (Ioi 0)).prod (volume.restrict (Ioi 0))

def density (s : ℝ) (X Y : Mat) (p : ℝ × ℝ) :=
  stabWeight s X (shift Y p.2) p.1

lemma on_quadrant : ∀ᵐ p ∂quadrant, 0 < p.1 ∧ 0 < p.2 := by
  rw [quadrant,Measure.prod_restrict]
  exact ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)

lemma density_nn (X Y : Mat) (s : ℝ) : 0 ≤ᵐ[quadrant] density s X Y := by
  filter_upwards [on_quadrant] with p hp
  exact mul_nonneg (Real.rpow_nonneg hp.1.le _) (hs_nn _)

lemma density_cont {X Y : Mat} (hx : X.PosSemidef) (hy : Y.PosSemidef) (s : ℝ) :
    ContinuousOn (density s X Y) ((Ioi 0) ×ˢ (Ioi 0)) := by
  intro p hp
  have ht : 0 < p.1 := hp.1
  have hv : 0 < p.2 := hp.2
  have he : Continuous (energy s X) := by
    have h : Continuous (hsSq (n:=n)) := by
      simp only [funext (fun R : Mat => hs_formula R),en,Complex.normSq_apply]
      fun_prop
    exact h.comp (show Continuous (fun R : Mat =>
      X^((1+s/2)/2) * (X*R - R*X) * X^((1+s/2)/2)) by fun_prop)
  have hi := (shift_pd hy hv).add_posSemidef (hx.smul ht.le)
  have hf : Continuous (fun z : ℝ × ℝ => shift Y z.2 + z.1 • X) := by unfold shift; fun_prop
  apply ContinuousAt.continuousWithinAt
  exact ((Real.continuousAt_rpow_const p.1 s (.inl ht.ne')).comp continuousAt_fst).mul
    (he.continuousAt.comp (x:=p) ((inv_cont hi).comp (x:=p) hf.continuousAt))

lemma density_meas {X Y : Mat} (hx : X.PosSemidef) (hy : Y.PosSemidef) (s : ℝ) :
    AEStronglyMeasurable (density s X Y) quadrant := by
  rw [quadrant,Measure.prod_restrict]
  exact (density_cont hx hy s).aestronglyMeasurable (measurableSet_Ioi.prod measurableSet_Ioi)

lemma density_slice {X Y : Mat} (hx : X.PosDef) (hy : Y.PosSemidef)
    {s M v : ℝ} (hs : s ∈ Ioo 0 1) (hM : ‖X‖ ≤ M) (hv : 0 < v) :
    IntegrableOn (fun t => density s X Y (t,v)) (Ioi 0) ∧
    (∫ t in Ioi 0, doubleGap s X Y t v) +
    rho s M * (∫ t in Ioi 0, density s X Y (t,v)) ≤ major s X Y v := by
  obtain ⟨a,ma,_,ha⟩ := weighted hx (PosDef.one.smul hv) hs
  obtain ⟨b,mb,_,_⟩ := weighted hx (shift_pd hy hv) hs
  have hg := weighted_stability hx (shift_pd hy hv) hs hM
  have hm : Mass (fun t => doubleGap s X Y t v) (a-b) := ma.sub mb
  refine ⟨hg.1,?_⟩
  rw [hm.2,ha v hv rfl,major,mul_sub]
  have hh := hg.2
  rw [mb.2] at hh
  simp only [density]
  linarith only [hh]

lemma gap_product {X Y : Mat} (hx : X.PosDef) (hy : Y.PosSemidef)
    {s : ℝ} (hs : s ∈ Ioo 0 1) :
    Integrable (Function.uncurry (doubleGap s X Y)) quadrant ∧
    (∫ z, Function.uncurry (doubleGap s X Y) z ∂quadrant) =
      ∫ t in Ioi 0, deficit s X Y (X^(1+s/2)) t := by
  have hc : ContinuousOn (Function.uncurry (doubleGap s X Y)) ((Ioi 0) ×ˢ (Ioi 0)) := by
    intro p hp
    have h0 := weight_cont hx (PosSemidef.zero (n:=n) (R:=ℂ)) s (p:=p) hp.1 hp.2
    have h1 := weight_cont hx hy s (p:=p) hp.1 hp.2
    simp only [shift,zero_add] at h0
    exact (h0.sub h1).continuousWithinAt
  have hi := (product_bound measurableSet_Ioi measurableSet_Ioi hc
    (fun _ ht _ hv => gap_nn hx hy s ht hv) (major_mass hy X hs).1
    (fun _ hv => (gap_slice hx hy hs hv).1) (fun _ hv => (gap_slice hx hy hs hv).2)).1
  refine ⟨hi,?_⟩
  rw [quadrant,integral_prod _ hi]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ ht => gap_evaluate hx hy _ ht

lemma deficit_integrable {X Y : Mat} (hx : X.PosDef) (hy : Y.PosSemidef)
    {s : ℝ} (hs : s ∈ Ioo 0 1) :
    IntegrableOn (deficit s X Y (X^(1+s/2))) (Ioi 0) := by
  have he : EqOn (fun t => ∫ v in Ioi (0:ℝ), doubleGap s X Y t v)
      (deficit s X Y (X^(1+s/2))) (Ioi 0) := fun _ ht => gap_evaluate hx hy s ht
  exact (integrableOn_congr_fun he measurableSet_Ioi).mp (gap_product hx hy hs).1.integral_prod_left

lemma stability_total {X Y : Mat} (hx : X.PosDef) (hy : Y.PosSemidef)
    {s M : ℝ} (hs : s ∈ Ioo 0 1) (hm : 0 < M) (hM : ‖X‖ ≤ M) :
    Integrable (density s X Y) quadrant ∧
    (∫ t in Ioi 0, deficit s X Y (X^(1+s/2)) t) +
    rho s M * (∫ z, density s X Y z ∂quadrant) ≤ betaC s * rt (X*Y^s) := by
  have hg := gap_product hx hy hs
  have hh := major_mass hy X hs
  have hρ := rho_pos hs hm
  have hd : Integrable (density s X Y) quadrant := by
    apply (product_bound measurableSet_Ioi measurableSet_Ioi
      (f:=fun t v => density s X Y (t,v))
      (density_cont hx.posSemidef hy s)
      (fun _ ht _ _ => mul_nonneg (Real.rpow_nonneg (le_of_lt ht) _) (hs_nn _))
      (Integrable.div_const hh.1 (rho s M))
      (fun _ hv => (density_slice hx hy hs hM hv).1) ?_).1
    intro v hv
    have h := (density_slice hx hy hs hM hv).2
    have hn : 0 ≤ ∫ t in Ioi 0, doubleGap s X Y t v :=
      setIntegral_nonneg measurableSet_Ioi (fun _ ht => gap_nn hx hy s ht hv)
    rw [le_div_iff₀ hρ,mul_comm]
    exact le_trans (le_add_of_nonneg_left hn) h
  refine ⟨hd,?_⟩
  rw [← hg.2, ← hh.2,quadrant,integral_prod_symm _ hg.1,integral_prod_symm _ hd,
      ← integral_const_mul, ← integral_add hg.1.integral_prod_right
        (hd.integral_prod_right.const_mul _)]
  exact setIntegral_mono_on (hg.1.integral_prod_right.add (hd.integral_prod_right.const_mul _))
    hh.1 measurableSet_Ioi (fun _ hv => (density_slice hx hy hs hM hv).2)

/-- The logarithmic form version of the tilt estimate. -/
theorem log_mixture {X Y : Mat} (hx : X.PosDef) (hy : Y.PosSemidef)
    {s : ℝ} (hs : s ∈ Ioo 0 1) :
    betaC s * (rt (X^(1+s)) - logForm (X+Y) (X^(1+s/2))) ≤
      kappa s * ∫ t in Ioi 0, deficit s X Y (X^(1+s/2)) t := by
  let W := X^(1+s/2)
  have hw : W.IsHermitian := (pow_ps X _).isHermitian
  have hm := deficit_integrable hx hy hs
  have h := swap_bound measurableSet_Ioc measurableSet_Ioi (gap_cont hx hy W s)
    (fun r hr t ht => mul_nonneg (Real.rpow_nonneg (le_of_lt ht) _)
      (prof_nn (lift_pd hr hx) (lift_ps hr hy) W.vec ht)) hm
    (fun t ht => ((gap_avg hx hy hw ht).mul (t^(s-1))).1)
    (fun t ht => ((gap_avg hx hy hw ht).mul (t^(s-1))).2.le)
  have ha := (gap_avg hx hy hw zero_lt_one).mul (betaC s)
  have hb := setIntegral_mono_on ha.1 (Integrable.const_mul h.1 (kappa s)) measurableSet_Ioc
    (fun r hr => prof_bound (lift_pd hr hx) (lift_ps hr hy) W.vec hs)
  rw [ha.2,integral_const_mul,one_mul,one_smul,add_comm Y X] at hb
  rw [← log_X hx s]
  exact hb.trans (mul_le_mul_of_nonneg_left h.2 (kappa_pos hs).le)

def scaleFac (s M : ℝ) := kappa s * rho s M / betaC s

lemma log_energy {X Y : Mat} (hx : X.PosDef) (hy : Y.PosSemidef)
    {s M : ℝ} (hs : s ∈ Ioo 0 1) (hm : 0 < M) (hM : ‖X‖ ≤ M) :
    rt (X^(1+s)) - logForm (X+Y) (X^(1+s/2)) +
      scaleFac s M * (∫ z, density s X Y z ∂quadrant) ≤ kappa s * rt (X*Y^s) := by
  have h := log_mixture hx hy hs
  have h' := mul_le_mul_of_nonneg_left (stability_total hx hy hs hm hM).2 (kappa_pos hs).le
  apply le_of_mul_le_mul_left _ (beta_pos hs)
  rw [mul_add,scaleFac, ← mul_assoc (betaC s) (_ / _),mul_div_cancel₀ _ (beta_pos hs).ne']
  linarith only [h,h']

lemma tilt_pd_energy {A B C : Mat} (ha : A.PosDef) (hb : B.PosSemidef) (hc : C.PosDef)
    (hab : A+B=1) {s M : ℝ} (hs : s ∈ Ioo 0 1) (hm : 0 < M) (hM : ‖C*C‖ ≤ M) (N : ℕ) :
    rt ((C*A*C)^(1+s) * B) + remSum M N ((C*A*C)^(1+s/2)) (C*C) +
    scaleFac s M * (∫ z, density s (C*A*C) (C*B*C) z ∂quadrant) ≤
    kappa s * rt ((C*A*C)*(C*B*C)^s) := by
  have hx := sandwich_pd hc ha
  have hy := sandwich_ps hc.posSemidef hb
  have hcc := hx.add_posSemidef hy
  have hcap : ‖C*A*C‖ ≤ M := (CStarAlgebra.norm_le_norm_of_le_of_nonneg
    (show C*A*C ≤ C*C by rw [← sum_xy hab C]; exact le_add_of_nonneg_right hy.nonneg)
    hx.posSemidef.nonneg).trans hM
  have ht := log_energy hx hy hs hm hcap
  rw [sum_xy hab] at ht hcc
  have hw := (pow_ps (C*A*C) (1+s/2)).isHermitian
  have hg := (matrix_gap hc hcc hw hM N).trans (exchange_power hx hc.isHermitian.inv s)
  have he : C⁻¹ * (C*A*C) * C⁻¹ = A := by
    rw [← mul_assoc, ← mul_assoc,pd_left hc,one_mul,mul_assoc,pd_right hc,mul_one]
  rw [mul_assoc _ C⁻¹, mul_assoc _ (C⁻¹ * (C*A*C)), he] at hg
  have heq : rt ((C*A*C)^(1+s)*A) + rt ((C*A*C)^(1+s)*B) = rt ((C*A*C)^(1+s)) := by
    rw [← rt_add, ← mul_add,hab,mul_one]
  linarith only [ht,hg,heq]

/-- A real-valued form of Fatou's lemma, including finiteness of the limit. -/
lemma fatou_bound {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F : ℝ → α → ℝ} {f : α → ℝ} {B : ℝ → ℝ} {b : ℝ}
    (ht : ∀ᵐ x ∂μ, Tendsto (fun t => F t x) (𝓝[>] (0:ℝ)) (𝓝 (f x)))
    (hf : AEStronglyMeasurable f μ) (hn : 0 ≤ᵐ[μ] f)
    (hl : Tendsto B (𝓝[>] (0:ℝ)) (𝓝 b))
    (hb : ∀ᶠ t in 𝓝[>] (0:ℝ), Integrable (F t) μ ∧ 0 ≤ᵐ[μ] F t ∧
      (∫ x, F t x ∂μ) ≤ B t) :
    Integrable f μ ∧ (∫ x, f x ∂μ) ≤ b := by
  classical
  let g := fun t x => if Integrable (F t) μ then ENNReal.ofReal (F t x) else 0
  have hg (t : ℝ) : AEMeasurable (g t) μ := by
    by_cases h : Integrable (F t) μ
    · simpa [g,h] using h.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    · simp only [g,h,ite_false]
      exact aemeasurable_const
  have hc := ENNReal.continuous_ofReal
  have hh : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≤ ENNReal.ofReal b := by
    calc
      _ = ∫⁻ x, liminf (fun t => g t x) (𝓝[>] (0:ℝ)) ∂μ := by
        apply lintegral_congr_ae
        filter_upwards [ht] with x hx
        apply Eq.symm
        apply Filter.Tendsto.liminf_eq
        refine (hc.continuousAt.tendsto.comp hx).congr' ?_
        filter_upwards [hb] with t ht'
        simp [g,ht'.1]
      _ ≤ _ := (lintegral_liminf_le' (u:=𝓝[>] (0:ℝ)) hg).trans (by
        have h := hc.continuousAt.tendsto.comp hl
        rw [← h.liminf_eq]
        refine liminf_le_liminf ?_
        filter_upwards [hb] with t ht'
        simp only [g,ht'.1,ite_true,Function.comp_apply,
          ← ofReal_integral_eq_lintegral_ofReal ht'.1 ht'.2.1]
        exact ENNReal.ofReal_le_ofReal ht'.2.2)
  have hi : Integrable f μ :=
    ⟨hf,(hasFiniteIntegral_iff_ofReal hn).mpr (hh.trans_lt ENNReal.ofReal_lt_top)⟩
  have hb' : 0 ≤ b := ge_of_tendsto hl
    (hb.mono fun _ h => (integral_nonneg_of_ae h.2.1).trans h.2.2)
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn,ENNReal.ofReal_le_ofReal_iff hb'] at hh
  exact ⟨hi,hh⟩

lemma density_limit {X Y : Mat} (hx : X.PosSemidef) (hy : Y.PosSemidef)
    {x y : ℝ → Mat} (hx' : Tendsto x (𝓝[>] (0:ℝ)) (𝓝 X))
    (hy' : Tendsto y (𝓝[>] (0:ℝ)) (𝓝 Y))
    (hxps : ∀ᶠ t in 𝓝[>] (0:ℝ), (x t).PosSemidef) {s : ℝ} (hs : s ∈ Ioo 0 1) :
    ∀ᵐ z ∂quadrant, Tendsto (fun t => density s (x t) (y t) z)
      (𝓝[>] (0:ℝ)) (𝓝 (density s X Y z)) := by
  filter_upwards [on_quadrant] with z hz
  have hp := (shift_pd hy hz.2).add_posSemidef (hx.smul hz.1.le)
  have hs' := hs.1
  have hu := pow_limit hx' hx hxps (show 0 < (1+s/2)/2 by positivity)
  have hr : Tendsto (fun t => (shift (y t) z.2 + z.1 • x t)⁻¹) (𝓝[>] (0:ℝ))
      (𝓝 ((shift Y z.2 + z.1 • X)⁻¹)) :=
    (inv_cont hp).tendsto.comp ((hy'.add_const (z.2 • (1:Mat))).add
      ((tendsto_const_nhds (x:=z.1)).smul hx'))
  exact (hs_limit ((hu.mul ((hx'.mul hr).sub (hr.mul hx'))).mul hu)).const_mul (z.1^s)

lemma scale_pos {s M : ℝ} (hs : s ∈ Ioo 0 1) (hm : 0 < M) : 0 < scaleFac s M :=
  div_pos (mul_pos (kappa_pos hs) (rho_pos hs hm)) (beta_pos hs)

lemma scale_limit {s M : ℝ} {m : ℝ → ℝ} (hm : 0 < M)
    (ht : Tendsto m (𝓝[>] (0:ℝ)) (𝓝 M)) :
    Tendsto (fun t => scaleFac s (m t)) (𝓝[>] (0:ℝ)) (𝓝 (scaleFac s M)) := by
  have h : ContinuousAt (scaleFac s) M := by
    unfold scaleFac rho
    fun_prop (disch:=positivity)
  exact h.tendsto.comp ht

/-- The hierarchy with the additional, integrated commutator remainder.
Both the integral and its finiteness are part of the assertion. -/
theorem tilt_stable {A B C : Mat} (ha : A.PosSemidef) (hb : B.PosSemidef)
    (hc : C.PosSemidef) (hab : A+B=1) {s M : ℝ} (hs : s ∈ Ioo 0 1)
    (hm : 0 < M) (hM : ‖C*C‖ ≤ M) (N : ℕ) :
    Integrable (density s (C*A*C) (C*B*C)) quadrant ∧
    rt ((C*A*C)^(1+s) * B) + remSum M N ((C*A*C)^(1+s/2)) (C*C) +
    scaleFac s M * (∫ z, density s (C*A*C) (C*B*C) z ∂quadrant) ≤
    kappa s * rt ((C*A*C)*(C*B*C)^s) := by
  have h := regular ha hb hc hab
  have ht := thicken_limit C
  have hx := (ht.mul (reg_limit A)).mul ht
  have hy := (ht.mul (shrink_limit B)).mul ht
  have hx' {p : ℝ} (hp : 0 < p) := pow_limit hx (sandwich_ps hc ha)
    (h.mono (fun _ he => (sandwich_pd he.2.2.1 he.1).posSemidef)) hp
  have hy' := pow_limit hy (sandwich_ps hc hb)
    (h.mono (fun _ he => sandwich_ps he.2.2.1.posSemidef he.2.1)) hs.1
  let m := fun t => M + ‖thicken C t * thicken C t - C*C‖
  have hcap : Tendsto m (𝓝[>] (0:ℝ)) (𝓝 M) := by
    simpa only [sub_self,norm_zero,add_zero] using
      (((ht.mul ht).sub_const (C*C)).norm.const_add M)
  have hs' := hs.1
  have hl := (rt_limit ((hx' (show 0 < 1+s by positivity)).mul (shrink_limit B))).add
    (rem_limit (hx' (show 0 < 1+s/2 by positivity)) (ht.mul ht) hcap hm N)
  have hr := (rt_limit (hx.mul hy')).const_mul (kappa s)
  have hden := density_limit (sandwich_ps hc ha) (sandwich_ps hc hb) hx hy
    (h.mono fun _ he => (sandwich_pd he.2.2.1 he.1).posSemidef) hs
  have hp := scale_pos hs hm
  have hb' := (hr.sub hl).div (scale_limit (s:=s) hm hcap) hp.ne'
  have hlim := fatou_bound hden (density_meas (sandwich_ps hc ha) (sandwich_ps hc hb) s)
    (density_nn _ _ _) hb' (by
      filter_upwards [h] with t he
      have hm' : 0 < m t := add_pos_of_pos_of_nonneg hm (norm_nonneg _)
      have hM' : ‖thicken C t * thicken C t‖ ≤ m t := by
        unfold m
        linarith only [hM,norm_sub_norm_le (thicken C t * thicken C t) (C*C)]
      have hX := sandwich_pd he.2.2.1 he.1
      have hY := sandwich_ps he.2.2.1.posSemidef he.2.1
      have hM'' : ‖thicken C t*reg A t*thicken C t‖ ≤ m t :=
        (CStarAlgebra.norm_le_norm_of_le_of_nonneg (show
          thicken C t*reg A t*thicken C t ≤ thicken C t * thicken C t by
          rw [← sum_xy he.2.2.2]; exact le_add_of_nonneg_right hY.nonneg)
            hX.posSemidef.nonneg).trans hM'
      refine ⟨(stability_total hX hY hs hm' hM'').1,density_nn _ _ _,?_⟩
      rw [Pi.div_apply,le_div_iff₀ (scale_pos hs hm'),mul_comm,
        le_sub_iff_add_le']
      exact tilt_pd_energy he.1 he.2.1 he.2.2.1 he.2.2.2 hs hm' hM' N)
  refine ⟨hlim.1,?_⟩
  have h' := (le_div_iff₀ hp).mp hlim.2
  rw [mul_comm] at h'
  exact le_sub_iff_add_le'.mp h'

end TraceStrong
end
