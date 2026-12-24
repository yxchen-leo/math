module

/- Copyright 2026 Chen Yanxi. Released under Apache 2.0, see LICENSE.
   Developed with OpenAI Codex (GPT-6). See NOTICE and README.md for attribution. -/

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.IntegralRepresentation
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Log
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.ByContra

/-!
# Weighted trace estimate by finite increments of the spectral cutoff
-/

@[expose] public section

open Matrix MeasureTheory Set Filter Topology
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder NNReal
noncomputable section
namespace TraceStrong
variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "Mat" => Matrix n n ℂ
set_option maxHeartbeats 850000

/-- Real trace. All trace comparisons below have real-valued sides. -/
def rt (X : Mat) : ℝ := X.trace.re

/-- Diagonal real spectral data on a complex space. -/
def dg (x : n → ℝ) : Mat := diagonal (fun i => (x i : ℂ))

def en (z : ℂ) : ℝ := Complex.normSq z

lemma en_nn (z : ℂ) : 0 ≤ en z := Complex.normSq_nonneg z

@[simp] lemma en_zero (z : ℂ) : en z = 0 ↔ z = 0 := Complex.normSq_eq_zero

@[simp] lemma en_star (z : ℂ) : en (star z) = en z := Complex.normSq_conj _

lemma en_mul (z : ℂ) : z * star z = (en z : ℂ) := Complex.mul_conj z

lemma en_real (z : ℂ) (u : ℝ) : en ((u : ℂ) * z) = u^2 * en z := by
  simp [en, Complex.normSq_mul, pow_two]

omit [DecidableEq n] in
lemma rt_sum (A : Mat) : rt A = ∑ i, (A i i).re := by
  simp only [rt, trace, Complex.re_sum, diag_apply]

omit [DecidableEq n] in
lemma rt_mul (A B : Mat) : rt (A*B) = rt (B*A) := by rw [rt,rt, trace_mul_comm]

omit [DecidableEq n] in
lemma rt_cycle (A B C : Mat) : rt (A*B*C) = rt (C*A*B) := by rw [rt,rt, trace_mul_cycle]

omit [DecidableEq n] in
@[simp] lemma rt_add (A B : Mat) : rt (A+B) = rt A + rt B := by simp [rt]
omit [DecidableEq n] in
@[simp] lemma rt_sub (A B : Mat) : rt (A-B) = rt A - rt B := by simp [rt]
omit [DecidableEq n] in
@[simp] lemma rt_smul (u : ℝ) (A : Mat) : rt (u • A) = u * rt A := by simp [rt]
@[simp] lemma rt_dg (x : n → ℝ) : rt (dg x) = ∑ i, x i := by
  simp [rt,dg,Complex.re_sum]

lemma dg_rt (x : n → ℝ) (A : Mat) : rt (dg x * A) = ∑ i, x i * (A i i).re := by
  simp [rt_sum,dg,diagonal_mul]

omit [Fintype n] in
lemma dg_pd {x : n → ℝ} (h : ∀ i, 0 < x i) : (dg x).PosDef :=
  PosDef.diagonal fun i => Complex.pos_iff.mpr ⟨h i,rfl⟩

omit [Fintype n] in
lemma dg_ps {x : n → ℝ} (h : ∀ i, 0 ≤ x i) : (dg x).PosSemidef :=
  PosSemidef.diagonal fun i => Complex.nonneg_iff.mpr ⟨h i,rfl⟩

lemma dg_mul (x y : n → ℝ) : dg x * dg y = dg (fun i => x i * y i) := by
  simp [dg, diagonal_mul_diagonal]

omit [Fintype n] in
lemma dg_smul (u : ℝ) (x : n → ℝ) : u • dg x = dg (fun i => u*x i) := by
  ext i j
  by_cases h : i=j <;> simp [dg,h,Complex.real_smul]

omit [Fintype n] in
lemma dg_add (x y : n → ℝ) : dg x + dg y = dg (fun i => x i + y i) := by
  simp [dg, ← diagonal_add]

omit [Fintype n] in
lemma dg_sub (x y : n → ℝ) : dg x - dg y = dg (fun i => x i - y i) := by
  simp [dg, ← diagonal_sub]

omit [Fintype n] in
lemma dg_const (a : ℝ) : dg (fun _ : n => a) = a • (1 : Mat) := by
  rw [show (1 : Mat) = dg (fun _ => 1) by simp [dg], dg_smul]
  simp only [mul_one]

omit [Fintype n] in
@[simp] lemma dg_star (x : n → ℝ) : (dg x)ᴴ = dg x := by
  ext i j
  by_cases h : i=j
  · subst j; simp [dg]
  simp [dg,h,Ne.symm h]

lemma entry_diag (x : n → ℝ) (V : Mat) (j : n) :
    ((V * dg x * Vᴴ) j j).re = ∑ i, x i * en (V j i) := by
  rw [mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dg, mul_diagonal, conjTranspose_apply, mul_comm (V j i), mul_assoc, en_mul]
  simp

lemma pd_right {A : Mat} (h : A.PosDef) : A * A⁻¹ = 1 :=
  mul_nonsing_inv A (A.isUnit_iff_isUnit_det.mp h.isUnit)
lemma pd_left {A : Mat} (h : A.PosDef) : A⁻¹ * A = 1 :=
  nonsing_inv_mul A (A.isUnit_iff_isUnit_det.mp h.isUnit)

lemma inv_dg {x : n → ℝ} (h : ∀ i, 0 < x i) :
    (dg x)⁻¹ = dg (fun i => (x i)⁻¹) := by
  apply inv_eq_right_inv
  rw [dg_mul, show (fun i => x i * (x i)⁻¹) = fun _ => (1 : ℝ) from
    funext fun i => mul_inv_cancel₀ (h i).ne', dg_const, one_smul]

lemma hentry {R : Mat} (h : R.IsHermitian) (x : n → ℝ) (i : n) :
    ((R * dg x * R) i i).re = ∑ j, x j * en (R i j) := by
  simpa only [h.eq] using entry_diag x R i

omit [Fintype n] [DecidableEq n] in
lemma en_symm {R : Mat} (h : R.IsHermitian) (i j : n) :
    en (R i j) = en (R j i) := by rw [← h.apply i j, en_star]

lemma dg_sandwich (x y : n → ℝ) {R : Mat} (h : R.IsHermitian) :
    rt (dg x * R * dg y * R) = ∑ i, ∑ j, x i * y j * en (R i j) := by
  rw [mul_assoc (dg x), mul_assoc (dg x), dg_rt]
  simp_rw [hentry h, Finset.mul_sum, mul_assoc]

/-- Coordinate change to the columns of U. -/
def rot (U : unitaryGroup n ℂ) (A : Mat) : Mat := (U : Mat)ᴴ * A * (U : Mat)
variable (U : unitaryGroup n ℂ)

lemma u_left : (U : Mat)ᴴ * (U : Mat) = 1 := U.property.1
lemma u_right : (U : Mat) * (U : Mat)ᴴ = 1 := U.property.2

lemma unrot (A : Mat) : (U : Mat) * rot U A * (U : Mat)ᴴ = A := by
  unfold rot
  simp only [← mul_assoc, u_right, one_mul]
  rw [mul_assoc, u_right, mul_one]

lemma rot_inj : Function.Injective (rot U) := by
  intro A B h
  rw [← unrot U A, ← unrot U B, h]

lemma rot_mul (A B : Mat) : rot U (A * B) = rot U A * rot U B := by
  unfold rot
  symm
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc, mul_assoc _ (U : Mat), u_right, mul_one, mul_assoc _ A]

lemma rot_smul (a : ℝ) (A : Mat) : rot U (a • A) = a • rot U A := by
  simp [rot]
lemma rot_add (A B : Mat) : rot U (A+B) = rot U A + rot U B := by
  simp [rot,mul_add,add_mul]
lemma rot_sub (A B : Mat) : rot U (A-B) = rot U A - rot U B := by
  simp [rot,mul_sub,sub_mul]
lemma rot_star (A : Mat) : rot U Aᴴ = (rot U A)ᴴ := by simp [rot,mul_assoc]
@[simp] lemma rot_one : rot U 1 = 1 := by simp [rot,u_left]
@[simp] lemma rot_zero : rot U 0 = 0 := by simp [rot]
@[simp] lemma rt_rot (A : Mat) : rt (rot U A) = rt A := by
  rw [rot,rt_cycle,u_right,one_mul]
lemma rot_herm {A : Mat} (h : A.IsHermitian) : (rot U A).IsHermitian :=
  show (rot U A)ᴴ = _ by rw [← rot_star, h.eq]
lemma rot_ps {A : Mat} (h : A.PosSemidef) : (rot U A).PosSemidef :=
  h.conjTranspose_mul_mul_same _
lemma rot_pd {A : Mat} (h : A.PosDef) : (rot U A).PosDef := by
  refine h.conjTranspose_mul_mul_same ?_
  intro a b hab
  have heq := congrArg ((U : Mat)ᴴ.mulVec) hab
  simpa only [mulVec_mulVec, u_left, one_mulVec] using heq
lemma rot_inv {A : Mat} (h : A.PosDef) : rot U A⁻¹ = (rot U A)⁻¹ := by
  symm; apply inv_eq_right_inv
  rw [← rot_mul, pd_right h,rot_one]

/-- A spectral basis usable for all real functions, including functions at zero. -/
theorem resolve {A : Mat} (ha : A.IsHermitian) :
    ∃ (U : unitaryGroup n ℂ) (x : n → ℝ),
    rot U A = dg x ∧ (∀ f : ℝ → ℝ, rot U (cfc f A) = dg (fun i => f (x i))) := by
  let U := ha.eigenvectorUnitary
  let x := ha.eigenvalues
  have he (z : n → ℝ) : rot U ((U : Mat) * dg z * (U : Mat)ᴴ) = dg z := by
    unfold rot
    rw [← mul_assoc, ← mul_assoc,u_left,one_mul,mul_assoc,u_left,mul_one]
  refine ⟨U,x,?_,?_⟩
  · have hs : A = (U : Mat) * dg x * (U : Mat)ᴴ := ha.spectral_theorem
    rw [hs,he]
  · intro f
    rw [ha.cfc_eq]
    exact he _

lemma move_dg {x y : n → ℝ} {V : Mat} (h : dg x * V = V * dg y) (f : ℝ → ℝ) :
    dg (fun i => f (x i)) * V = V * dg (fun j => f (y j)) := by
  ext i j
  have he := congrArg (fun Z : Mat => Z i j) h
  simp only [dg, diagonal_mul, mul_diagonal] at he ⊢
  by_cases hz : V i j = 0
  · simp [hz]
  rw [mul_comm (V i j)] at he ⊢
  rw [Complex.ofReal_injective (mul_right_cancel₀ hz he)]

lemma rot_spec {U : unitaryGroup n ℂ} {A : Mat} {x : n → ℝ}
    (ha : A.IsHermitian) (h : rot U A = dg x) (f : ℝ → ℝ) :
    rot U (cfc f A) = dg (fun i => f (x i)) := by
  obtain ⟨V,y,hV,hf⟩ := resolve ha
  have hu : (U : Mat)ᴴ * A = dg x * (U : Mat)ᴴ := by
    rw [← h,rot,mul_assoc _ (U : Mat),u_right,mul_one]
  have hv : A * (V : Mat) = (V : Mat) * dg y := by
    rw [← hV,rot,← mul_assoc,← mul_assoc,u_right,one_mul]
  have hm : dg x * ((U : Mat)ᴴ * (V : Mat)) = (U : Mat)ᴴ * (V : Mat) * dg y := by
    rw [← mul_assoc,← hu,mul_assoc,hv,mul_assoc]
  have he := move_dg hm f
  rw [← unrot V (cfc f A),hf,rot,← mul_assoc,← mul_assoc,← he]
  rw [mul_assoc (dg _),mul_assoc (U : Mat)ᴴ,u_right,mul_one,mul_assoc,u_left,mul_one]

lemma rot_pow {U : unitaryGroup n ℂ} {A : Mat} {x : n → ℝ}
    (ha : A.PosSemidef) (h : rot U A = dg x) (p : ℝ) :
    rot U (A^p) = dg (fun i => x i ^ p) := by
  rw [CFC.rpow_eq_cfc_real (nonneg_iff_posSemidef.mpr ha)]
  exact rot_spec ha.isHermitian h _

lemma ps_values {U : unitaryGroup n ℂ} {A : Mat} {x : n → ℝ}
    (ha : A.PosSemidef) (h : rot U A = dg x) (i : n) : 0 ≤ x i := by
  have h' := rot_ps U ha
  rw [h,dg,posSemidef_diagonal_iff] at h'
  exact (Complex.nonneg_iff.mp (h' i)).1

lemma pd_values {U : unitaryGroup n ℂ} {A : Mat} {x : n → ℝ}
    (ha : A.PosDef) (h : rot U A = dg x) (i : n) : 0 < x i := by
  have h' := rot_pd U ha
  rw [h,dg,posDef_diagonal_iff] at h'
  exact (Complex.pos_iff.mp (h' i)).1

/-- Integrability is part of every evaluation on the positive half-line. -/
def Mass (f : ℝ → ℝ) (m : ℝ) : Prop :=
  IntegrableOn f (Ioi 0) ∧ (∫ t in Ioi (0 : ℝ), f t) = m

def betaC (s : ℝ) : ℝ := ∫ t in Ioi (0 : ℝ), Real.rpowIntegrand₀₁ s t 1

lemma beta_pos {s : ℝ} (hs : s ∈ Ioo 0 1) : 0 < betaC s :=
  Real.integral_rpowIntegrand₀₁_one_pos hs

namespace Mass

variable {f g : ℝ → ℝ} {a b : ℝ}

lemma cong (hf : Mass f a) (he : ∀ t : ℝ, 0 < t → f t = g t) (ha : a = b) :
    Mass g b := by
  exact ⟨(integrableOn_congr_fun (show EqOn f g (Ioi 0) from fun t => he t)
    measurableSet_Ioi).mp hf.1,
    (setIntegral_congr_fun measurableSet_Ioi (fun {t} ht => he t ht)).symm.trans (hf.2.trans ha)⟩

lemma eval (h : IntegrableOn f (Ioi 0)) : Mass f (∫ t in Ioi (0 : ℝ), f t) := ⟨h,rfl⟩

lemma mono (hf : Mass f a) (hg : Mass g b) (hle : ∀ t : ℝ, 0 < t → f t ≤ g t) : a ≤ b :=
  hf.2 ▸ hg.2 ▸ setIntegral_mono_on hf.1 hg.1 measurableSet_Ioi hle

lemma mul (hf : Mass f a) (c : ℝ) : Mass (fun t => c * f t) (c * a) :=
  ⟨Integrable.const_mul hf.1 c, by rw [integral_const_mul,hf.2]⟩

lemma add (hf : Mass f a) (hg : Mass g b) : Mass (fun t => f t + g t) (a+b) :=
  ⟨hf.1.add hg.1, by rw [integral_add hf.1 hg.1,hf.2,hg.2]⟩

lemma sub (hf : Mass f a) (hg : Mass g b) : Mass (fun t => f t - g t) (a-b) :=
  ⟨hf.1.sub hg.1, by rw [integral_sub hf.1 hg.1,hf.2,hg.2]⟩

lemma sum {ι : Type*} [Fintype ι] {p : ι → ℝ → ℝ} {v : ι → ℝ}
    (h : ∀ i, Mass (p i) (v i)) : Mass (fun t => ∑ i, p i t) (∑ i, v i) := by
  refine ⟨integrable_finsetSum _ (fun i _ => (h i).1), ?_⟩
  rw [integral_finsetSum _ fun i _ => (h i).1]
  exact Finset.sum_congr rfl (fun i _ => (h i).2)

lemma dilate (hf : Mass f a) (hb : 0 < b) :
    Mass (fun t => b * f (b * t)) a := by
  have hh : Mass (fun t => f (b*t)) (b⁻¹ * a) := by
    constructor
    · rw [integrableOn_Ioi_comp_mul_left_iff _ _ hb,mul_zero]; exact hf.1
    rw [integral_comp_mul_left_Ioi _ _ hb,mul_zero,hf.2,smul_eq_mul]
  exact (hh.mul b).cong (fun _ _ => rfl) (mul_inv_cancel_left₀ hb.ne' a)

lemma power {s y : ℝ} (hs : s ∈ Ioo 0 1) (hy : 0 ≤ y) :
    Mass (fun t : ℝ => t^(s-1) * y / (t+y)) (y^s * betaC s) := by
  have h : Mass (fun t => Real.rpowIntegrand₀₁ s t y) (y^s * betaC s) :=
    ⟨Real.integrableOn_rpowIntegrand₀₁_Ioi hs hy,Real.integral_rpowIntegrand₀₁_eq_rpow_mul_const hs hy⟩
  exact h.cong (fun t ht => Real.rpowIntegrand₀₁_eq_pow_div hs ht.le hy) rfl

lemma inv {s y : ℝ} (hs : s ∈ Ioo 0 1) (hy : 0 < y) :
    Mass (fun t : ℝ => t^(s-1) * (y+t)⁻¹) (y^(s-1)*betaC s) := by
  apply ((power hs hy.le).mul y⁻¹).cong
  · intro t ht
    rw [add_comm t y]; field_simp
  · rw [Real.rpow_sub_one hy.ne']; ring

end Mass

lemma pow_tail {s : ℝ} (hs : s < 1) : Tendsto (fun t : ℝ => t^(s-1)) atTop (𝓝 0) := by
  simpa only [neg_sub] using tendsto_rpow_neg_atTop (sub_pos.mpr hs)

lemma Mass.inv_sq {s y : ℝ} (hs : s ∈ Ioo 0 1) (hy : 0 < y) :
    Mass (fun t : ℝ => t^s * ((y+t)⁻¹)^2) (s * (y^(s-1)*betaC s)) := by
  let f := fun t : ℝ => t^s / (y+t)
  let g := fun t : ℝ => t^s * ((y+t)⁻¹)^2
  have le (t : ℝ) (ht : 0 < t) : g t ≤ t^(s-1)*(y+t)⁻¹ := by
    dsimp [g]
    rw [Real.rpow_sub_one ht.ne']
    field_simp
    nlinarith [Real.rpow_pos_of_pos ht s]
  have hi := Mass.inv hs hy
  have hmes : ContinuousOn g (Ioi 0) := by
    intro t ht
    have ht' : 0 < t := ht
    exact ((Real.continuousAt_rpow_const t s (.inl ht'.ne')).mul
      (((continuousAt_const.add continuousAt_id).inv₀ (by dsimp; positivity)).pow 2)).continuousWithinAt
  have hg : IntegrableOn g (Ioi 0) := by
    refine Integrable.mono' hi.1 (hmes.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with t ht
    have ht' : 0 < t := ht
    rw [Real.norm_of_nonneg (show 0 ≤ g t by dsimp [g]; positivity)]
    exact le t ht'
  have hd : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt f (s * (t^(s-1)*(y+t)⁻¹) - g t) t := by
    intro t ht
    have ht' : 0 < t := ht
    have hh := ((hasDerivAt_id' t).rpow_const (p:=s) (.inl ht'.ne')).div
      ((hasDerivAt_id' t).const_add y) (by dsimp; positivity)
    convert hh using 1
    dsimp [g]
    field_simp

  have hc : ContinuousWithinAt f (Ici 0) 0 := by
    apply ContinuousAt.continuousWithinAt
    exact (Real.continuousAt_rpow_const 0 s (.inr hs.1.le)).div
      (continuousAt_const.add continuousAt_id) (by simp [hy.ne'])
  have ht : Tendsto f atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (pow_tail hs.2) ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      dsimp [f]; positivity
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [Real.rpow_sub_one ht.ne']
    exact div_le_div_of_nonneg_left (by positivity) ht (by linarith)
  have he := integral_Ioi_of_hasDerivAt_of_tendsto hc hd
    (Integrable.sub (Integrable.const_mul hi.1 s) hg) ht
  rw [integral_sub (Integrable.const_mul hi.1 s) hg, integral_const_mul,hi.2,
    show f 0 = 0 by simp [f, Real.zero_rpow hs.1.ne']] at he
  exact ⟨hg,by linarith⟩

lemma Mass.prim {f g : ℝ → ℝ} {L : ℝ}
    (hc : ContinuousWithinAt f (Ici 0) 0)
    (hd : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt f (g t) t)
    (hn : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ g t) (ht : Tendsto f atTop (𝓝 L)) :
    Mass g (L - f 0) :=
  ⟨integrableOn_Ioi_deriv_of_nonneg hc hd hn ht, integral_Ioi_of_hasDerivAt_of_nonneg hc hd hn ht⟩

lemma tail_sign {s y t : ℝ} (hs : s ∈ Ioo 0 1) (hy : 0 ≤ y) (ht : 0 < t) :
    0 ≤ s * (t^(s-1) - (y+t)^(s-1)) :=
  mul_nonneg hs.1.le (sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos ht
    (le_add_of_nonneg_left hy) (sub_nonpos.mpr hs.2.le)))

lemma Mass.tailDiff {s y : ℝ} (hs : s ∈ Ioo 0 1) (hy : 0 ≤ y) :
    Mass (fun t : ℝ => s * (t^(s-1) - (y+t)^(s-1))) (y^s) := by
  let f := fun t : ℝ => t^s - (y+t)^s
  have hc : ContinuousWithinAt f (Ici 0) 0 :=
    ((Real.continuousAt_rpow_const 0 s (.inr hs.1.le)).sub
      ((continuousAt_const.add continuousAt_id).rpow_const (.inr hs.1.le))).continuousWithinAt
  have hd : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt f (s * (t^(s-1)-(y+t)^(s-1))) t := by
    intro t ht
    have ht' : 0 < t := ht
    simpa only [one_mul,mul_sub,Pi.sub_def,f] using
      (((hasDerivAt_id' t).rpow_const (p:=s) (.inl ht'.ne')).sub
      (((hasDerivAt_id' t).const_add y).rpow_const (p:=s) (.inl (by dsimp; positivity))))
  have ht : Tendsto f atTop (𝓝 0) := by
    have h0 : Tendsto (fun t : ℝ => -y * t^(s-1)) atTop (𝓝 0) := by
      simpa only [mul_zero] using (pow_tail hs.2).const_mul (-y)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h0 tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have h := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos ht (le_add_of_nonneg_left hy) (sub_nonpos.mpr hs.2.le))
        (show 0 ≤ y+t by positivity)
      rw [Real.rpow_sub_one (by positivity : y+t ≠ 0),mul_div_cancel₀ _ (by positivity : y+t ≠ 0)] at h
      have hh : t*t^(s-1) = t^s := by rw [Real.rpow_sub_one ht.ne',mul_div_cancel₀ _ ht.ne']
      dsimp [f]; linarith
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      exact sub_nonpos.mpr (Real.rpow_le_rpow ht.le (le_add_of_nonneg_left hy) hs.1.le)
  convert Mass.prim hc hd (fun t ht => tail_sign hs hy ht) ht using 1
  simp [f,Real.zero_rpow hs.1.ne']

/-- A one-sided increment comparison. No differentiability of the integrated
resolvent F is needed. -/
lemma growth {F G d : ℝ → ℝ} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hc : Continuous G) (hd : ∀ t : ℝ, 0 < t → HasDerivWithinAt G (d t) (Ioi t) t)
    (hn : ∀ t : ℝ, 0 < t → 0 ≤ d t)
    (h : ∀ t u : ℝ, 0 < t → t ≤ u → (u-t) * (t/u) * d t ≤ F u - F t) :
    G b - G a ≤ F b - F a := by
  rcases hab.eq_or_lt with hab|hab
  · simp [hab]
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  let ε := δ / (b-a)
  have he : 0 < ε := div_pos hδ (sub_pos.mpr hab)
  let S : Set ℝ := {x | x ∈ Icc a b ∧ G x - G a - ε*(x-a) ≤ F x - F a}
  have haS : a ∈ S := ⟨⟨le_rfl,hab.le⟩,by simp⟩
  have hbS : b ∈ upperBounds S := fun x hx => hx.1.2
  let z := sSup S
  have hzx : ∀ x ∈ S, x ≤ z := fun _ hx => le_csSup ⟨b,hbS⟩ hx
  have haz := hzx a haS
  have hz := ha.trans_le haz
  have hs : S.Nonempty := ⟨a,haS⟩
  have hzb : z ≤ b := csSup_le hs hbS
  have hne : (𝓝[S] z).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (csSup_mem_closure hs ⟨b,hbS⟩)
  have heq : G z - G a - ε*(z-a) ≤ F z - F a := by
    have hh : Continuous (fun x => G x - G a - ε*(x-a)) := by fun_prop
    apply le_of_tendsto (hh.continuousAt.continuousWithinAt (s:=S) (x:=z))
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hax := ha.trans_le hx.1.1
    have hzF : 0 ≤ F z - F x := le_trans
      (mul_nonneg (mul_nonneg (sub_nonneg.mpr (hzx x hx)) (div_nonneg hax.le hz.le))
        (hn x hax)) (h x z hax (hzx x hx))
    exact hx.2.trans (by linarith)
  have zb : z = b := by
    by_contra! hzb'
    have hz' := lt_of_le_of_ne hzb hzb'
    have hi : Tendsto (fun x : ℝ => (z/x)*d z + ε) (𝓝[>] z) (𝓝 (d z+ε)) := by
      have hv : ContinuousAt (fun x : ℝ => (z/x)*d z + ε) z := by fun_prop (disch:=exact hz.ne')
      simpa only [div_self hz.ne',one_mul] using (hv.continuousWithinAt (s:=Ioi z)).tendsto
    have hl := (hasDerivWithinAt_iff_tendsto_slope' (show z ∉ Ioi z by simp)).mp (hd z hz)
    have hu := hl.eventually_lt hi (lt_add_of_pos_right _ he)
    obtain ⟨x,hx,hb',hl'⟩ := ((eventually_mem_nhdsWithin (s:=Ioi z) (a:=z)).and
      (((eventually_lt_nhds hz').filter_mono nhdsWithin_le_nhds).and hu)).exists
    have hx' : z < x := hx
    rw [slope_def_field,div_lt_iff₀ (sub_pos.mpr hx')] at hl'
    have hxs : x ∈ S := ⟨⟨haz.trans hx'.le,hb'.le⟩,by linarith only [heq,hl',h z x hz hx'.le]⟩
    exact hx'.not_ge (hzx x hxs)
  rw [zb,show ε*(b-a) = δ from div_mul_cancel₀ _ (sub_pos.mpr hab).ne'] at heq
  linarith

/-- The compensation assigned to the ordered pair x,y when the cutoff is t. -/
def capPrimitive (s x t : ℝ) := (1+s)*x*t^s - s*t^(1+s)
def credit (s x y t : ℝ) :=
  x * ((max y t)^s - y^s) +
    (capPrimitive s x (min x (max y t)) - capPrimitive s x (min x y))

def rate (s x y t : ℝ) :=
  if y ≤ t then s * t^(s-1) * (x + (1+s)*max (x-t) 0) else 0

lemma credit_zero {s x y t : ℝ} (ht : t ≤ y) : credit s x y t = 0 := by
  simp [credit,max_eq_left ht]

lemma rate_nn {s x y t : ℝ} (hs : 0 < s) (hx : 0 < x) (ht : 0 < t) :
    0 ≤ rate s x y t := by
  unfold rate; split <;> positivity

lemma cont_credit {s : ℝ} (hs : 0 < s) (x y : ℝ) : Continuous (credit s x y) := by
  unfold credit capPrimitive
  fun_prop (disch:=positivity)

lemma rate_deriv {s x y t : ℝ} (ht : 0 < t) :
    HasDerivWithinAt (credit s x y) (rate s x y t) (Ioi t) t := by
  have ht' : HasDerivAt (fun z : ℝ => z^s) (s*t^(s-1)) t := by
    simpa only [one_mul] using (hasDerivAt_id' t).rpow_const (p:=s) (.inl ht.ne')
  have hs' : HasDerivAt (fun z : ℝ => z^(1+s)) ((1+s)*t^s) t := by
    simpa only [one_mul,add_sub_cancel_left] using
      (hasDerivAt_id' t).rpow_const (p:=1+s) (.inl ht.ne')
  have hx' := (ht'.sub_const (y^s)).const_mul x
  by_cases hy : y ≤ t
  · rw [rate,ite_eq_left hy]
    by_cases h : x ≤ t
    · rw [max_eq_right (sub_nonpos.mpr h),mul_zero,add_zero,mul_comm _ x]
      apply ((hx'.add_const (capPrimitive s x x - capPrimitive s x (min x y))).hasDerivWithinAt).congr_of_eventuallyEq
      · filter_upwards [self_mem_nhdsWithin] with z hz
        have hz' : t ≤ z := le_of_lt hz
        simp only [credit,max_eq_right (hy.trans hz'),min_eq_left (h.trans hz')]
      · simp only [credit,max_eq_right hy,min_eq_left h]
    · have h' := lt_of_not_ge h
      rw [max_eq_left (sub_nonneg.mpr h'.le)]
      have hp := (((ht'.const_mul ((1+s)*x)).sub (hs'.const_mul s)).sub_const
        (capPrimitive s x (min x y)))
      have he : s*t^(s-1)*(x+(1+s)*(x-t)) =
          x*(s*t^(s-1)) + ((1+s)*x*(s*t^(s-1)) - s*((1+s)*t^s)) := by
        rw [Real.rpow_sub_one ht.ne']; field_simp
      rw [he]
      apply ((hx'.add hp).hasDerivWithinAt).congr_of_eventuallyEq
      · filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds h').filter_mono
          nhdsWithin_le_nhds] with z hz hzx
        have hz' : t ≤ z := le_of_lt hz
        simp only [credit,max_eq_right (hy.trans hz'),min_eq_right hzx.le,capPrimitive,
          Pi.add_apply,Pi.sub_apply]
      · simp only [credit,max_eq_right hy,min_eq_right h'.le,capPrimitive,Pi.add_apply,Pi.sub_apply]
  · rw [rate, ite_eq_right hy]
    have h := lt_of_not_ge hy
    apply (hasDerivWithinAt_const t (Ioi t) (0:ℝ)).congr_of_eventuallyEq
    · filter_upwards [(eventually_lt_nhds h).filter_mono nhdsWithin_le_nhds] with z hz
      exact credit_zero hz.le
    · exact credit_zero h.le

lemma pow_split {t : ℝ} (h : 0 < t) (s : ℝ) : (t^(s/2))^2 = t^s := by
  rw [sq, ← Real.rpow_add h, add_halves]

/-- A quadratic improvement on the endpoint comparison from the spectral cutoff.
Here a is half the exponent and r is the smaller-to-larger eigenvalue ratio. -/
lemma ratio_bound {a r : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hr : 0 < r) (hr1 : r ≤ 1) :
    (1+a*(1-r))*r^a + a*(a+1)/2*(1-r)^2 ≤ 1 := by
  let f := fun t : ℝ => (1+a*(1-t))*t^a + a*(a+1)/2*(1-t)^2
  let d := fun t : ℝ => a*(a+1)*(1-t)*(t^(a-1)-1)
  have hd : ∀ t ∈ Ioc (0:ℝ) 1, HasDerivAt f (d t) t := by
    intro t ht
    have ht' := ht.1
    have h := (hasDerivAt_id' t).const_sub 1
    have hh := (h.const_mul a).const_add 1
    have hp := (hasDerivAt_id' t).rpow_const (p:=a) (.inl ht'.ne')
    convert (hh.mul hp).add ((h.fun_pow 2).const_mul (a*(a+1)/2)) using 1
    dsimp [d]
    rw [Real.rpow_sub_one ht'.ne']
    field_simp
    ring
  have h : MonotoneOn f (Ioc (0:ℝ) 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioc _ _)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (f':=d) (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt) ?_
    intro t ht
    have hm := interior_subset ht
    have hu : 1 ≤ t^(a-1) := by
      simpa using Real.rpow_le_rpow_of_exponent_ge hm.1 hm.2 (sub_nonpos.mpr ha1)
    exact mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hm.2)) (sub_nonneg.mpr hu)
  simpa [f] using h ⟨hr,hr1⟩ ⟨zero_lt_one,le_rfl⟩ hr1

def rho (s M : ℝ) := s*(s+2)/(8*M^2)

lemma rho_pos {s M : ℝ} (hs : s ∈ Ioo 0 1) (hm : 0 < M) : 0 < rho s M := by
  have := hs.1
  unfold rho; positivity

lemma cap_gain {s x y M : ℝ} (hs : s ∈ Ioo 0 1) (hy : 0 < y)
    (hyx : y ≤ x) (hxM : x ≤ M) :
    x * (x^(s/2)-y^(s/2))^2 + 2*rho s M*x*x^(s/2)*y^(s/2)*(x-y)^2 ≤
      capPrimitive s x x - capPrimitive s x y := by
  have hx := hy.trans_le hyx
  have hm := hx.trans_le hxM
  have hs' := hs.1
  have ha : 0 < s/2 := by positivity
  have ha' : s/2 ≤ 1 := by linarith [hs.2]
  have h := ratio_bound ha ha' (div_pos hy hx) ((div_le_one hx).mpr hyx)
  rw [Real.div_rpow hy.le hx.le] at h
  have he : rho s M * (x-y)^2 ≤ (s/2)*(s/2+1)/2 * (1-y/x)^2 := by
    rw [show 1-y/x=(x-y)/x by field_simp,div_pow,rho]
    calc
      _ ≤ s*(s+2)/(8*x^2)*(x-y)^2 := by gcongr
      _ = _ := by ring
  have h' := (add_le_add_right he ((1+s/2*(1-y/x))*(y^(s/2)/x^(s/2)))).trans h
  field_simp at h'
  rw [capPrimitive,capPrimitive,Real.rpow_add hx,Real.rpow_add hy,Real.rpow_one,
    Real.rpow_one,← pow_split hx s,← pow_split hy s]
  linarith only [mul_le_mul_of_nonneg_left h' (show 0 ≤ y^(s/2) by positivity)]

def discounted (s M x y : ℝ) :=
  x^(1+s/2)*y^(1+s/2)-rho s M*(x^(1+s/2)*y^(1+s/2)*(x-y)^2)

lemma discounted_symm (s M x y : ℝ) : discounted s M x y = discounted s M y x := by
  rw [discounted,discounted,sub_sq_comm,mul_comm (x^(1+s/2))]

lemma pair_discount {s M x y t : ℝ} (hs : s ∈ Ioo 0 1) (hx : 0 < x) (hy : 0 < y)
    (hx' : x ≤ t) (hy' : y ≤ t) (hM : t ≤ M) :
    (t^s*x*y-y*credit s x y t) + (t^s*y*x-x*credit s y x t) ≤
      2 * discounted s M x y := by
  rw [discounted,Real.rpow_add hx, Real.rpow_add hy,Real.rpow_one,Real.rpow_one]
  simp only [credit, max_eq_right hx', max_eq_right hy', min_eq_left hx',min_eq_left hy']
  rw [← pow_split hx s,← pow_split hy s]
  rcases le_total x y with h|h
  · rw [min_eq_left h, min_eq_right h]
    linarith only [mul_le_mul_of_nonneg_left (cap_gain hs hx h (hy'.trans hM)) hx.le]
  · rw [min_eq_right h, min_eq_left h]
    linarith only [mul_le_mul_of_nonneg_left (cap_gain hs hy h (hx'.trans hM)) hy.le]

/-- Simultaneous congruence with a positive definite reference matrix. -/
theorem pencil {A B : Mat} (ha : A.PosDef) (hb : B.PosSemidef) :
    ∃ (V : Mat) (p : n → ℝ), IsUnit V ∧ Vᴴ*A*V = 1 ∧ Vᴴ*B*V = dg p ∧ ∀ i, 0 ≤ p i := by
  obtain ⟨U,x,hU,_⟩ := resolve ha.isHermitian
  have hx := pd_values ha hU
  let z i := (Real.sqrt (x i))⁻¹
  have hz : ∀ i, 0 < z i := by intro i; unfold z; exact inv_pos.mpr (Real.sqrt_pos.mpr (hx i))
  let D := (U : Mat) * dg z
  have hu : IsUnit (U : Mat) := ⟨⟨U,(U : Mat)ᴴ,u_right U,u_left U⟩,rfl⟩
  have hd : IsUnit D := hu.mul (dg_pd hz).isUnit
  have hda : Dᴴ*A*D = 1 := by
    have hzx : ∀ i, z i * x i * z i = 1 := by
      intro i
      have hpos := Real.sqrt_pos.mpr (hx i)
      unfold z
      field_simp
      simpa [sq] using (Real.sq_sqrt (hx i).le).symm
    dsimp only [D]
    rw [conjTranspose_mul, dg_star, ← mul_assoc, mul_assoc (dg z) ((U : Mat)ᴴ) A,
      mul_assoc (dg z) _ (U : Mat)]
    change dg z * rot U A * dg z = _
    rw [hU,dg_mul,dg_mul,show (fun i => z i * x i * z i) = fun _ => (1:ℝ) from funext hzx,
      dg_const,one_smul]
  have hdb := hb.conjTranspose_mul_mul_same D
  obtain ⟨W,p,hw,_⟩ := resolve hdb.isHermitian
  have hwu : IsUnit (W : Mat) := ⟨⟨W,(W : Mat)ᴴ,u_right W,u_left W⟩,rfl⟩
  refine ⟨D*(W : Mat),p,hd.mul hwu,?_,?_,ps_values hdb hw⟩
  · simpa only [rot, conjTranspose_mul,mul_assoc] using
      (show rot W (Dᴴ*A*D) = 1 by rw [hda,rot_one])
  · simpa only [rot,conjTranspose_mul,mul_assoc] using hw

lemma pencil_inv {V P : Mat} {p : n → ℝ} (hu : IsUnit V)
    (hv : Vᴴ*P*V = dg p) (hp : ∀ i, 0 < p i) :
    P⁻¹ = V * dg (fun i => (p i)⁻¹) * Vᴴ := by
  apply inv_eq_right_inv
  apply (show IsUnit Vᴴ from by simpa using hu.star).mul_right_inj.mp
  simp only [← mul_assoc,hv, mul_one]
  rw [dg_mul, show (fun i => p i * (p i)⁻¹) = fun _ => (1:ℝ) from
    funext fun i => mul_inv_cancel₀ (hp i).ne', dg_const,one_smul,one_mul]

omit [Fintype n] in
lemma pd_plus {P : Mat} (hP : P.PosDef) {x : n → ℝ} (hx : ∀ i, 0 < x i)
    {u : ℝ} (hu : 0 < u) : (P + u • dg x).PosDef :=
  hP.add_posSemidef ((dg_ps fun i => (hx i).le).smul hu.le)

def res (P : Mat) (x : n → ℝ) (t : ℝ) := (P + t • dg x)⁻¹

def moment (s : ℝ) (P : Mat) (x : n → ℝ) (j i : n) : ℝ :=
  ∫ t in Ioi (0 : ℝ), t^s * en (res P x t j i)

def level (s : ℝ) (P : Mat) (x : n → ℝ) (j : n) : ℝ :=
  ∫ t in Ioi (0 : ℝ), t^(s-1) * (res P x t j j).re

lemma res_pos {P : Mat} (hP : P.PosDef) {x : n → ℝ} (hx : ∀ i, 0 < x i)
    {u : ℝ} (hu : 0 < u) : (res P x u).PosDef :=
  (pd_plus hP hx hu).inv

lemma diagonal_res {P : Mat} (hP : P.PosDef) {x : n → ℝ} (hx : ∀ i, 0 < x i) :
    ∃ (V : Mat) (p : n → ℝ), Vᴴ * dg x * V = 1 ∧ (∀ i, 0 < p i) ∧
      (∀ t : ℝ, 0 < t → res P x t = V * dg (fun i => (p i+t)⁻¹) * Vᴴ) := by
  obtain ⟨V,p,hu,hv,hw,_⟩ := pencil (dg_pd hx) hP.posSemidef
  have hp (i : n) : 0 < p i := by
    have hh := hP.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit hu)
    rw [hw,dg,posDef_diagonal_iff] at hh
    exact (Complex.pos_iff.mp (hh i)).1
  refine ⟨V,p,hv,hp,fun t ht => pencil_inv hu ?_ (fun i => add_pos (hp i) ht)⟩
  rw [mul_add,add_mul,Matrix.mul_smul,Matrix.smul_mul,hw,hv,← dg_const,dg_add]

lemma level_mass {P : Mat} (hP : P.PosDef) {x : n → ℝ} (hx : ∀ i, 0 < x i)
    {s : ℝ} (hs : s ∈ Ioo 0 1) (j : n) :
    Mass (fun t : ℝ => t^(s-1)*(res P x t j j).re) (level s P x j) ∧
    Mass (fun t : ℝ => t^s * ((res P x t * dg x * res P x t) j j).re) (s * level s P x j) := by
  obtain ⟨V,p,hv,hp,hr⟩ := diagonal_res hP hx
  let v := ∑ i, en (V j i)*(p i^(s-1)*betaC s)
  have h1 : Mass (fun t : ℝ => t^(s-1) * (res P x t j j).re) v := by
    apply (Mass.sum fun i => (Mass.inv hs (hp i)).mul (en (V j i))).cong _ rfl
    intro t ht
    rw [hr t ht, entry_diag,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h2 : level s P x j = v := h1.2
  rw [h2]
  refine ⟨h1,?_⟩
  apply (Mass.sum fun i => (Mass.inv_sq hs (hp i)).mul (en (V j i))).cong
  · intro t ht
    let z i := (p i+t)⁻¹
    have he : res P x t * dg x * res P x t = V * dg (fun i => (z i)^2) * Vᴴ := by
      rw [hr t ht]
      change V * dg z * Vᴴ * dg x * (V * dg z * Vᴴ) = _
      rw [← mul_assoc,← mul_assoc,mul_assoc (V * dg z) Vᴴ, mul_assoc (V * dg z) _ V,hv,
        mul_one,mul_assoc V (dg z),dg_mul]
      simp only [sq]
    rw [he,entry_diag,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by dsimp only [z]; ring
  · unfold v; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

lemma inv_cont {A : Mat} (ha : A.PosDef) : ContinuousAt Inv.inv A := by
  apply continuousAt_matrix_inv
  rw [show (Ring.inverse : ℂ → ℂ) = Inv.inv from funext Ring.inverse_eq_inv]
  exact continuousAt_inv₀ (det_ne_zero_of_left_inverse (pd_left ha))

lemma res_cont {P : Mat} (hP : P.PosDef) {x : n → ℝ} (hx : ∀ i, 0 < x i)
    {u : ℝ} (hu : 0 < u) : ContinuousAt (res P x) u :=
  (inv_cont (pd_plus hP hx hu)).comp (f := fun t : ℝ => P + t • dg x) (by fun_prop)

lemma moment_nn (s : ℝ) (P : Mat) (x : n → ℝ) (j i : n) : 0 ≤ moment s P x j i := by
  apply setIntegral_nonneg measurableSet_Ioi
  exact fun t ht => mul_nonneg (Real.rpow_nonneg (le_of_lt ht) _) (en_nn _)

lemma moment_symm {P : Mat} (hP : P.PosDef) {x : n → ℝ} (hx : ∀ i, 0 < x i)
    (s : ℝ) (j i : n) : moment s P x j i = moment s P x i j := by
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  dsimp only
  rw [en_symm (res_pos hP hx (show 0 < t from ht)).isHermitian]

lemma moment_mass {P : Mat} (hP : P.PosDef) {x : n → ℝ} (hx : ∀ i, 0 < x i)
    {s : ℝ} (hs : s ∈ Ioo 0 1) (j i : n) :
    Mass (fun t : ℝ => t^s * en (res P x t j i)) (moment s P x j i) := by
  have hc : ContinuousOn (fun t : ℝ => t^s * en (res P x t j i)) (Ioi 0) := by
    intro t ht
    have hr := res_cont hP hx (show 0 < t from ht)
    exact ((Real.continuousAt_rpow_const t s (.inr hs.1.le)).mul
      (Complex.continuous_normSq.continuousAt.comp
        ((continuous_id.matrix_elem j i).continuousAt.comp hr))).continuousWithinAt
  apply Mass.eval
  apply Integrable.mono' (((level_mass hP hx hs j).2.mul (x i)⁻¹).1)
    (hc.aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with t ht
  have ht' : 0 < t := ht
  have h := Finset.single_le_sum (f:=fun k => x k * en (res P x t j k))
    (fun k _ => mul_nonneg (hx k).le (en_nn _)) (Finset.mem_univ i)
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht'.le _) (en_nn _)),
      hentry (res_pos hP hx ht').isHermitian]
  rw [le_inv_mul_iff₀ (hx i),mul_left_comm]
  exact mul_le_mul_of_nonneg_left h (Real.rpow_nonneg ht'.le _)

lemma row_level {P : Mat} (hP : P.PosDef) {x : n → ℝ} (hx : ∀ i, 0 < x i)
    {s : ℝ} (hs : s ∈ Ioo 0 1) (j : n) :
    (∑ i, x i * moment s P x j i) = s * level s P x j := by
  have hm := Mass.sum (fun i => (moment_mass hP hx hs j i).mul (x i))
  have he := (level_mass hP hx hs j).2
  rw [← hm.2,← he.2]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  dsimp only
  rw [hentry (res_pos hP hx (show 0 < t from ht)).isHermitian,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/- The tangent inequality for the inverse follows by expanding a positive square. -/
lemma inv_tangent {A B : Mat} (ha : A.PosDef) (hb : B.PosDef) (j : n) :
    ((A⁻¹ * (A-B) * A⁻¹) j j).re ≤ (B⁻¹ j j).re - (A⁻¹ j j).re := by
  have he : (A⁻¹-B⁻¹)ᴴ * B * (A⁻¹-B⁻¹) = B⁻¹ - A⁻¹ - A⁻¹ * (A-B) * A⁻¹ := by
    rw [conjTranspose_sub,ha.inv.isHermitian.eq,hb.inv.isHermitian.eq,sub_mul,pd_left hb,
      sub_mul,mul_sub,one_mul,mul_assoc _ B B⁻¹,pd_right hb,mul_one,mul_sub,pd_left ha,
      sub_mul,one_mul]
    abel
  have hh := hb.posSemidef.conjTranspose_mul_mul_same (A⁻¹-B⁻¹)
  rw [he] at hh
  have hp := (Complex.nonneg_iff.mp (hh.diag_nonneg (i:=j))).1
  simpa only [Matrix.sub_apply,Complex.sub_re,sub_nonneg] using hp

lemma level_tangent {P : Mat} (hP : P.PosDef) {x y : n → ℝ}
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) {s : ℝ} (hs : s ∈ Ioo 0 1) (j : n) :
    (∑ i, (x i - y i)*moment s P x j i) ≤ level s P y j - level s P x j := by
  have hm := Mass.sum fun i => (moment_mass hP hx hs j i).mul (x i - y i)
  apply hm.mono ((level_mass hP hy hs j).1.sub (level_mass hP hx hs j).1)
  intro t ht
  have hh := inv_tangent (pd_plus hP hx ht) (pd_plus hP hy ht) j
  rw [add_sub_add_left_eq_sub, ← smul_sub, dg_sub, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.smul_apply, Complex.smul_re, smul_eq_mul] at hh
  change t * ((res P x t * dg (fun i => x i - y i) * res P x t) j j).re ≤
    (res P y t j j).re - (res P x t j j).re at hh
  rw [hentry (res_pos hP hx ht).isHermitian] at hh
  rw [← mul_sub]
  apply le_trans _ (mul_le_mul_of_nonneg_left hh (Real.rpow_nonneg ht.le _))
  rw [← mul_assoc,Real.rpow_sub_one ht.ne',div_mul_cancel₀ _ ht.ne',Finset.mul_sum]
  exact le_of_eq (Finset.sum_congr rfl fun i _ => by ring)

lemma level_scale {P : Mat} (hP : P.PosDef) {x : n → ℝ} (hx : ∀ i, 0 < x i)
    {s : ℝ} (hs : s ∈ Ioo 0 1) {c : ℝ} (hc : 0 < c) (j : n) :
    c^s * level s P (fun i => c*x i) j = level s P x j := by
  have hm := ((level_mass hP hx hs j).1.dilate hc)
  have hz := ((level_mass hP (fun i => mul_pos hc (hx i)) hs j).1.mul (c^s))
  rw [← hm.2, ← hz.2]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have ht' : 0 < t := ht
  dsimp only [res]
  rw [← dg_smul, smul_smul,mul_comm t c, Real.mul_rpow hc.le ht'.le,Real.rpow_sub_one hc.ne']
  field_simp

/- Use the tangent at both ends and the row sum identity at the truncated spectrum. -/
lemma row_lower {P : Mat} (hP : P.PosDef) {x : n → ℝ} (hx : ∀ i, 0 < x i)
    {s t : ℝ} (hs : s ∈ Ioo 0 1) (ht : 0 < t) (j : n) :
    (∑ i, (x i + (1+s)*max (x i-t) 0)*moment s P x j i) ≤
    ∑ i, x i * moment s P (fun k => min (x k) t) j i := by
  let m i := min (x i) t
  have hm (i : n) : 0 < m i := lt_min (hx i) ht
  have h1 := level_tangent hP hx hm hs j
  have h2 := level_tangent hP hm hx hs j
  have hid (i : n) : max (x i - t) 0 = x i - m i := by
    unfold m
    rcases le_total (x i) t with h|h
    · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h), sub_self]
    · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h)]
  have e (i : n) : (x i + (1+s)*max (x i-t) 0)*moment s P x j i =
      x i * moment s P x j i + (1+s)*((x i-m i)*moment s P x j i) := by
    rw [hid]; ring
  simp only [e,Finset.sum_add_distrib,← Finset.mul_sum, row_level hP hx hs]
  simp only [sub_mul, Finset.sum_sub_distrib, row_level hP hm hs] at h2
  change _ ≤ ∑ i, x i * moment s P m j i
  linarith only [h1,h2,mul_le_mul_of_nonneg_left h1 hs.1.le]

lemma scaled_cut {x t u : ℝ} (_hx : 0 < x) (ht : 0 < t) (htu : t ≤ u) :
    (if x ≤ t then (1-t/u)*x else 0) ≤ min x t - (t/u) * min x u := by
  have hu := ht.trans_le htu
  split
  · next h => rw [min_eq_left h,min_eq_left (h.trans htu)]; exact le_of_eq (by ring)
  · next h =>
      rw [min_eq_right (le_of_not_ge h),sub_nonneg]
      exact le_trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (div_nonneg ht.le hu.le))
        (le_of_eq (div_mul_cancel₀ _ hu.ne'))

lemma cut_step {P : Mat} (hP : P.PosDef) {x : n → ℝ} (hx : ∀ i, 0 < x i)
    {s t u : ℝ} (hs : s ∈ Ioo 0 1) (ht : 0 < t) (htu : t ≤ u) (i : n) :
    (∑ j, (if x j ≤ t then (1-t/u)*x j else 0)*moment s P (fun k => min (x k) t) i j)
      ≤ (u^s * level s P (fun k => min (x k) u) i -
         t^s * level s P (fun k => min (x k) t) i) / t^s := by
  have hu := ht.trans_le htu
  have hm (j : n) := lt_min (hx j) ht
  have hn (j : n) := lt_min (hx j) hu
  have hq := div_pos ht hu
  have hh := level_tangent hP hm (fun j => mul_pos hq (hn j)) hs i
  refine le_trans (Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_right (scaled_cut (hx j) ht htu) (moment_nn s P _ _ _)) ?_
  refine hh.trans (le_of_eq ?_)
  rw [← level_scale hP hn hs hq i, Real.div_rpow ht.le hu.le]
  field_simp

def cutVal (s : ℝ) (P : Mat) (x : n → ℝ) (t : ℝ) :=
  ∑ i, s * x i * (t^s * level s P (fun k => min (x k) t) i)

def bill (s : ℝ) (P : Mat) (x : n → ℝ) (f : ℝ → ℝ → ℝ → ℝ → ℝ) (t : ℝ) :=
  ∑ j, ∑ i, (x j * moment s P x j i) * f s (x i) (x j) t

lemma rate_lower {P : Mat} (hP : P.PosDef) {x : n → ℝ} (hx : ∀ i, 0 < x i)
    {s t u : ℝ} (hs : s ∈ Ioo 0 1) (ht : 0 < t) (htu : t ≤ u) (j : n) :
    (u-t)*(t/u)*(∑ i, (x j*moment s P x j i)*rate s (x i) (x j) t) ≤
    ∑ i, (s*x i*t^s)*((if x j ≤ t then (1-t/u)*x j else 0)*
      moment s P (fun k => min (x k) t) i j) := by
  by_cases hj : x j ≤ t
  · have hst := hs.1
    have hu := ht.trans_le htu
    have hxj := hx j
    have hm (i : n) := lt_min (hx i) ht
    have hp : 0 ≤ (u-t)*(t/u)*(x j*s*t^(s-1)) :=
      mul_nonneg (mul_nonneg (sub_nonneg.mpr htu) (div_nonneg ht.le hu.le)) (by positivity)
    refine le_trans (le_of_eq ?_) (le_trans (mul_le_mul_of_nonneg_left
        (row_lower hP hx hs ht j) hp) (le_of_eq ?_))
    · rw [Finset.mul_sum,Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [rate, ite_eq_left hj]; ring
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ite_eq_left hj,moment_symm hP hm s j i, Real.rpow_sub_one ht.ne']
      field_simp
  · simp [rate,hj]

/- The finite increment substitutes for differentiating under the integral sign. -/
lemma increment {P : Mat} (hP : P.PosDef) {x : n → ℝ} (hx : ∀ i, 0 < x i)
    {s t u : ℝ} (hs : s ∈ Ioo 0 1) (ht : 0 < t) (htu : t ≤ u) :
    (u-t)*(t/u)*bill s P x rate t ≤ cutVal s P x u - cutVal s P x t := by
  unfold bill cutVal
  rw [Finset.mul_sum,← Finset.sum_sub_distrib]
  apply le_trans (Finset.sum_le_sum (fun j _ => rate_lower hP hx hs ht htu j))
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i _ => ?_
  have hs' := hs.1
  have hi := hx i
  rw [← Finset.mul_sum]
  apply le_trans (mul_le_mul_of_nonneg_left (cut_step hP hx hs ht htu i)
    (by positivity : 0 ≤ s*x i*t^s))
  exact le_of_eq (by field_simp )

lemma level_unit {P : Mat} (hP : P.PosDef) {s : ℝ} (hs : s ∈ Ioo 0 1) (j : n) :
    level s P (fun _ => 1) j = betaC s * ((P^(s-1)) j j).re := by
  obtain ⟨U,p,hu,_⟩ := resolve hP.isHermitian
  have hp := pd_values hP hu
  have hh := Mass.sum fun i => (Mass.inv hs (hp i)).mul (en ((U : Mat) j i))
  have he : Mass (fun t : ℝ => t^(s-1)*(res P (fun _ => 1) t j j).re)
      (betaC s * ((P^(s-1)) j j).re) := by
    apply hh.cong
    · intro t ht
      have ir : rot U (res P (fun _ => 1) t) = dg (fun i => (p i + t)⁻¹) := by
        rw [res,rot_inv U (pd_plus hP (fun _ => zero_lt_one) ht), rot_add,hu,
          dg_const,one_smul,rot_smul,rot_one,← dg_const, dg_add]
        exact inv_dg fun i => add_pos (hp i) ht
      rw [← unrot U (res P _ _),ir,entry_diag,Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    · rw [← unrot U (P^(s-1)),rot_pow hP.posSemidef hu,entry_diag,Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
  exact he.2

lemma cut_low {P : Mat} (hP : P.PosDef) {x : n → ℝ} {a s : ℝ}
    (hs : s ∈ Ioo 0 1) (ha : 0 < a) (hx : ∀ i, a ≤ x i) :
    cutVal s P x a = s * betaC s * rt (dg x * P^(s-1)) ∧ bill s P x credit a = 0 := by
  constructor
  · rw [cutVal,dg_rt,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have he := level_scale hP (fun _ => zero_lt_one) hs ha i
    simp only [mul_one,level_unit hP hs] at he
    simp only [min_eq_right (hx _),he]
    ring
  · simp only [bill,credit_zero (hx _),mul_zero, Finset.sum_const_zero]

/- Pair (i,j) with (j,i) at the upper endpoint before applying the scalar estimate. -/
lemma cut_high {P : Mat} (hP : P.PosDef) {x : n → ℝ} (hx : ∀ i, 0 < x i)
    {s b : ℝ} (hs : s ∈ Ioo 0 1) (hb : ∀ i, x i ≤ b) :
    cutVal s P x b - bill s P x credit b ≤
      ∑ j, ∑ i, (discounted s b (x j) (x i))*moment s P x j i := by
  let f (j i : n) := (b^s*x i*x j-x j*credit s (x i) (x j) b)*moment s P x j i
  have hf : cutVal s P x b - bill s P x credit b = ∑ j, ∑ i, f j i := by
    rw [cutVal,bill, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [min_eq_left (hb _)]
    rw [show s*x j*(b^s*level s P x j) = (b^s*x j)*(s * level s P x j) by ring,
      ← row_level hP hx hs j, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by unfold f; ring
  rw [hf]
  have heq : ∑ j, ∑ i, f j i = ∑ j, ∑ i, f i j := Finset.sum_comm
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ)<2)
  rw [two_mul]
  conv_lhs => rhs; rw [heq]
  rw [← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  dsimp only [f]
  rw [moment_symm hP hx s i j,← add_mul, ← mul_assoc 2, discounted_symm s b (x j)]
  exact mul_le_mul_of_nonneg_right (pair_discount hs (hx i) (hx j) (hb i) (hb j) le_rfl)
    (moment_nn _ _ _ _ _)

theorem cutoff {P : Mat} (hP : P.PosDef) {x : n → ℝ} (hx : ∀ i, 0 < x i)
    {s b : ℝ} (hs : s ∈ Ioo 0 1) (hb : ∀ i, x i ≤ b) :
    s * betaC s * rt (dg x * P^(s-1)) ≤
      ∑ j, ∑ i, (discounted s b (x j) (x i))*moment s P x j i := by
  cases isEmpty_or_nonempty n with
  | inl he => simp [dg_rt]
  | inr hn =>
    obtain ⟨l,_,hl⟩ := Finset.exists_min_image Finset.univ x Finset.univ_nonempty
    have hc : Continuous (bill s P x credit) := by
      unfold bill
      exact continuous_finsetSum _ fun j _ =>
        continuous_finsetSum _ fun i _ => continuous_const.mul (cont_credit hs.1 _ _)
    have hd (t : ℝ) (ht : 0 < t) : HasDerivWithinAt (bill s P x credit)
        (bill s P x rate t) (Ioi t) t := by
      unfold bill
      exact HasDerivWithinAt.fun_sum fun j _ => HasDerivWithinAt.fun_sum fun i _ =>
        (rate_deriv ht).const_mul _
    have hn' (t : ℝ) (ht : 0 < t) : 0 ≤ bill s P x rate t :=
      Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ =>
        mul_nonneg (mul_nonneg (hx j).le (moment_nn _ _ _ _ _)) (rate_nn hs.1 (hx i) ht)
    have g := growth (F:=cutVal s P x) (hx l) (hb l) hc hd hn'
      (fun _ _ ht htu => increment hP hx hs ht htu)
    obtain ⟨e,z⟩ := cut_low hP hs (hx l) (fun i => hl i (Finset.mem_univ _))
    rw [e,z,sub_zero] at g
    exact le_trans (by linarith only [g]) (cut_high hP hx hs hb)

lemma basic_cut {P : Mat} (hP : P.PosDef) {x : n → ℝ} (hx : ∀ i, 0 < x i)
    {s : ℝ} (hs : s ∈ Ioo 0 1) :
    s * betaC s * rt (dg x * P^(s-1)) ≤
      ∑ j, ∑ i, (x j^(1+s/2)*x i^(1+s/2))*moment s P x j i := by
  cases isEmpty_or_nonempty n with
  | inl he => simp [dg_rt]
  | inr hn =>
    obtain ⟨b,_,hb⟩ := Finset.exists_max_image Finset.univ x Finset.univ_nonempty
    apply (cutoff hP hx hs (fun i => hb i (Finset.mem_univ _))).trans
    refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => ?_
    apply mul_le_mul_of_nonneg_right _ (moment_nn _ _ _ _ _)
    have hi := hx i
    have hj := hx j
    have hh := rho_pos hs (hx b)
    exact sub_le_self _ (by positivity)

def kernel (W R : Mat) := rt (W * R * W * R)

lemma kernel_diag {P : Mat} (hP : P.PosDef) {x : n → ℝ} (hx : ∀ i, 0 < x i)
    {s : ℝ} (hs : s ∈ Ioo 0 1) (d : n → ℝ) :
    Mass (fun u : ℝ => u^s * kernel (dg d) (res P x u))
      (∑ j, ∑ i, (d j*d i)*moment s P x j i) := by
  apply (Mass.sum fun j => Mass.sum fun i => (moment_mass hP hx hs j i).mul (d j * d i)).cong _ rfl
  intro u hu
  rw [kernel,dg_sandwich _ _ (res_pos hP hx hu).isHermitian,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma off_zero {P : Mat} (_hP : P.PosDef) {x : n → ℝ} (hx : ∀ i, 0 < x i)
    {s : ℝ} {v : ℝ} (hv : 0 < v) (he : P = v • (1 : Mat))
    {i j : n} (h : j ≠ i) : moment s P x j i = 0 := by
  unfold moment
  conv_rhs => rw [← integral_zero (μ:=(volume : Measure ℝ).restrict (Ioi 0)) (G:=ℝ)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have ht' : 0 < t := ht
  dsimp only [res]
  rw [he,← dg_const, dg_smul, dg_add, inv_dg (fun k => add_pos hv (mul_pos ht' (hx k)))]
  simp [dg,h]

lemma weight_eq {P : Mat} (hP : P.PosDef) {x : n → ℝ} (hx : ∀ i, 0 < x i)
    {s v : ℝ} (hs : s ∈ Ioo 0 1) (hv : 0 < v) (he : P = v • (1 : Mat)) :
    (∑ j, ∑ i, (x j^(1+s/2)*x i^(1+s/2))*moment s P x j i) =
      s * betaC s * rt (dg x * P^(s-1)) := by
  rw [dg_rt, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hz (i : n) (hi : i ≠ j) := off_zero hP hx (s:=s) hv he (Ne.symm hi)
  have hrow := row_level hP hx hs j
  rw [Finset.sum_eq_single j (fun i _ hi => by rw [hz i hi, mul_zero])
    (fun h => (h (Finset.mem_univ _)).elim)] at hrow ⊢
  have hdiag : level s P x j = level s P (fun _ => x j) j := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have ht' : 0 < t := ht
    dsimp only [res]
    rw [he,← dg_const, dg_smul, dg_smul, dg_add, dg_add,
      inv_dg (fun k => add_pos hv (mul_pos ht' (hx k))),
      inv_dg (fun _ => add_pos hv (mul_pos ht' (hx j)))]
    simp [dg]
  have hlev := level_scale hP (fun _ => zero_lt_one) hs (hx j) j
  simp only [mul_one,level_unit hP hs] at hlev
  rw [hdiag] at hrow
  rw [Real.rpow_add (hx j), Real.rpow_one]
  have hp := pow_split (hx j) s
  rw [← hp] at hlev
  linear_combination (x j * (x j^(s/2))^2) * hrow + (s*x j)*hlev

lemma rot_twice (U V : unitaryGroup n ℂ) (A : Mat) : rot V (rot U A) = rot (U*V) A := by
  simp [rot, conjTranspose_mul, mul_assoc]

lemma rot_rpow (U : unitaryGroup n ℂ) {A : Mat} (ha : A.PosSemidef) (s : ℝ) :
    rot U (A^s) = (rot U A)^s := by
  obtain ⟨V,p,hv,_⟩ := resolve (rot_ps U ha).isHermitian
  apply rot_inj V
  rw [rot_pow (rot_ps U ha) hv,rot_twice,rot_pow ha ((rot_twice U V A).symm.trans hv)]

lemma rot_kernel (U : unitaryGroup n ℂ) (W R : Mat) :
    kernel W R = kernel (rot U W) (rot U R) := by
  rw [kernel,kernel,← rot_mul,← rot_mul,← rot_mul,rt_rot]

def weight (s : ℝ) (X P : Mat) (t : ℝ) :=
  t^s * kernel (X^(1+s/2)) (P+t • X)⁻¹

/-- Weighted resolvent-square estimate. The proof uses finite cutoff
increments and never differentiates a matrix-valued integral. -/
theorem weighted {X P : Mat} (hx : X.PosDef) (hp : P.PosDef)
    {s : ℝ} (hs : s ∈ Ioo 0 1) :
    ∃ w : ℝ, Mass (weight s X P) w ∧
      s*betaC s*rt (X*P^(s-1)) ≤ w ∧
      (∀ v : ℝ, 0 < v → P = v • (1 : Mat) → w = s*betaC s*rt (X*P^(s-1))) := by
  obtain ⟨U,x,hu,_⟩ := resolve hx.isHermitian
  have hx' := pd_values hx hu
  have hp' := rot_pd U hp
  have hh := kernel_diag hp' hx' hs (fun i => x i^(1+s/2))
  have he : rt (dg x * (rot U P)^(s-1)) = rt (X*P^(s-1)) := by
    rw [← hu, ← rot_rpow U hp.posSemidef, ← rot_mul, rt_rot]
  refine ⟨∑ j, ∑ i, (x j^(1+s/2)*x i^(1+s/2))*moment s (rot U P) x j i,?_,?_,?_⟩
  · apply hh.cong _ rfl
    intro t ht
    have hi := hp.add_posSemidef (hx.posSemidef.smul ht.le)
    rw [weight, rot_kernel U (X^(1+s/2)),rot_inv U hi,rot_add,rot_smul,
      rot_pow hx.posSemidef hu,hu]
    rfl
  · rw [← he]
    exact basic_cut hp' hx' hs
  · intro v hv eq
    rw [← he]
    apply weight_eq hp' hx' hs hv
    rw [eq,rot_smul,rot_one]

end TraceStrong
end
