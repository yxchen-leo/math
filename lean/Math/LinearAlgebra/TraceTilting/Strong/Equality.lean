module

-- Math collection. Rebased project imports. See notices/sources.json.

/- Copyright 2026 Chen Yanxi. Released under Apache 2.0, see LICENSE.
   Developed with OpenAI Codex (GPT-6). See NOTICE and README.md for attribution. -/

public import Math.LinearAlgebra.TraceTilting.Strong.Energy

/-!
# Equality in all ranks and optimality in every positive dimension
-/

@[expose] public section

open Matrix MeasureTheory Set Filter Topology
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder NNReal
noncomputable section
namespace TraceStrong
variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "Mat" => Matrix n n ℂ
set_option maxHeartbeats 850000

lemma dg_commute (x : n → ℝ) (Z : Mat) :
    dg x * Z = Z * dg x ↔ ∀ i j, x i = x j ∨ Z i j = 0 := by
  constructor
  · intro h i j
    have he := congrArg (fun T : Mat => T i j) h
    simp only [dg,diagonal_mul,mul_diagonal] at he
    have hh : ((x i : ℂ) - (x j : ℂ)) * Z i j = 0 := by
      rw [sub_mul,he,mul_comm (Z i j),sub_self]
    exact (mul_eq_zero.mp hh).imp_left fun h' => Complex.ofReal_injective (sub_eq_zero.mp h')
  · intro h
    ext i j
    rw [dg,diagonal_mul,mul_diagonal]
    rcases h i j with he|he <;> rw [he] <;> ring

lemma diag_commute {X Z : Mat} {U : unitaryGroup n ℂ} {x : n → ℝ}
    (hu : rot U X = dg x) :
    X*Z = Z*X ↔ ∀ i j, x i = x j ∨ rot U Z i j = 0 := by
  rw [← (rot_inj U).eq_iff,rot_mul,rot_mul,hu,dg_commute]

lemma pow_commute_iff {X Z : Mat} (hx : X.PosSemidef) {p : ℝ} (hp : p ≠ 0) :
    X^p*Z = Z*X^p ↔ X*Z = Z*X := by
  obtain ⟨U,x,hu,_⟩ := resolve hx.isHermitian
  rw [diag_commute (rot_pow hx hu p),diag_commute hu]
  simp only [Real.rpow_left_inj (ps_values hx hu _) (ps_values hx hu _) hp]

lemma power_self {X : Mat} (hx : X.PosSemidef) (p : ℝ) : X^p * X = X * X^p := by
  obtain ⟨U,x,hu,_⟩ := resolve hx.isHermitian
  apply rot_inj U
  rw [rot_mul,rot_mul,rot_pow hx hu p,hu,dg_mul,dg_mul]
  simp [mul_comm]

lemma ad_zero_comm {W S : Mat} (hs : S.IsHermitian) {j : ℕ}
    (he : adR W S j = 0) : W*S = S*W := by
  obtain ⟨U,x,hu,_⟩ := resolve hs
  have h : adR (rot U W) (dg x) j = 0 := by
    rw [← hu,← rot_ad,he,rot_zero]
  symm
  rw [diag_commute hu]
  intro i k
  have hh := ad_diagonal x (rot U W) j i k
  rw [h,Matrix.zero_apply,(en_zero 0).mpr rfl] at hh
  by_cases hi : x i = x k
  · exact Or.inl hi
  have hn := pow_ne_zero j (pow_ne_zero 2 (sub_ne_zero.mpr hi))
  exact Or.inr ((en_zero _).mp ((mul_eq_zero.mp hh.symm).resolve_left hn))

lemma ad_of_comm {W S : Mat} (h : W*S = S*W) (j : ℕ) :
    adR W S (j+1) = 0 := by
  induction j with
  | zero => rw [adR,adR,h,sub_self]
  | succ j ih => rw [adR,ih,zero_mul,mul_zero,sub_self]

lemma rem_of_comm {X Y : Mat} (hx : X.PosSemidef) (hxy : X*Y = Y*X)
    {p : ℝ} (hp : p ≠ 0) (M : ℝ) (N : ℕ) : remSum M N (X^p) (X+Y) = 0 := by
  have hw : X^p*(X+Y) = (X+Y)*X^p := by
    rw [mul_add,add_mul,power_self hx,(pow_commute_iff hx hp).mpr hxy]
  simp [remSum,ad_of_comm hw,hsSq,rt]

/- Apply the bound one order higher. Vanishing of a higher commutator forces commutation. -/
lemma stable_comm {A B C : Mat} (ha : A.PosSemidef) (hb : B.PosSemidef)
    (hc : C.PosSemidef) (hab : A+B=1) {s M : ℝ} (hs : s ∈ Ioo 0 1)
    (hm : 0 < M) (hM : ‖C*C‖ ≤ M) (N : ℕ)
    (he : rt ((C*A*C)^(1+s) * B) + remSum M N ((C*A*C)^(1+s/2)) (C*C) +
      scaleFac s M * (∫ z, density s (C*A*C) (C*B*C) z ∂quadrant) =
      kappa s * rt ((C*A*C)*(C*B*C)^s)) :
    (C*A*C)*(C*B*C) = (C*B*C)*(C*A*C) := by
  have hh := (tilt_stable ha hb hc hab hs hm hM (N+1)).2
  rw [← he,add_le_add_iff_right,remSum,Finset.sum_range_succ,remSum, add_le_add_iff_left,
    add_le_iff_nonpos_right] at hh
  have hz := (hs_zero _).mp (le_antisymm (nonpos_of_mul_nonpos_right hh
    (coeff_pos hm N)) (hs_nn _))
  have hx := sandwich_ps hc ha
  have hy := sandwich_ps hc hb
  rw [← sum_xy hab C] at hz
  have hw := ad_zero_comm (hx.add hy).isHermitian hz
  have hs' := hs.1
  rw [(pow_commute_iff hx (by positivity : 1+s/2 ≠ 0)),mul_add,add_mul,
    add_right_inj] at hw
  exact hw

lemma extra_nn (X Y : Mat) {s M : ℝ} (hs : s ∈ Ioo 0 1) (hm : 0 < M) :
    0 ≤ scaleFac s M * (∫ z, density s X Y z ∂quadrant) :=
  mul_nonneg (scale_pos hs hm).le (integral_nonneg_of_ae (density_nn _ _ _))

omit [DecidableEq n] in
lemma rem_nn (W S : Mat) {M : ℝ} (hm : 0 < M) (N : ℕ) :
    0 ≤ remSum M N W S :=
  Finset.sum_nonneg fun k _ => mul_nonneg (coeff_pos hm k).le (hs_nn _)

lemma hierarchy_direct {A B C : Mat} (ha : A.PosSemidef) (hb : B.PosSemidef)
    (hc : C.PosSemidef) (hab : A+B=1) {s M : ℝ} (hs : s ∈ Ioo 0 1)
    (hm : 0 < M) (hM : ‖C*C‖ ≤ M) (N : ℕ) :
    rt ((C*A*C)^(1+s) * B) + remSum M N ((C*A*C)^(1+s/2)) (C*C) ≤
    kappa s * rt ((C*A*C)*(C*B*C)^s) :=
  (le_add_of_nonneg_right (extra_nn _ _ hs hm)).trans (tilt_stable ha hb hc hab hs hm hM N).2

lemma hierarchy_comm {A B C : Mat} (ha : A.PosSemidef) (hb : B.PosSemidef)
    (hc : C.PosSemidef) (hab : A+B=1) {s M : ℝ} (hs : s ∈ Ioo 0 1)
    (hm : 0 < M) (hM : ‖C*C‖ ≤ M) (N : ℕ)
    (he : rt ((C*A*C)^(1+s) * B) + remSum M N ((C*A*C)^(1+s/2)) (C*C) =
      kappa s * rt ((C*A*C)*(C*B*C)^s)) :
    (C*A*C)*(C*B*C) = (C*B*C)*(C*A*C) := by
  apply stable_comm ha hb hc hab hs hm hM N
  refine le_antisymm (tilt_stable ha hb hc hab hs hm hM N).2 ?_
  exact he.ge.trans (le_add_of_nonneg_right (extra_nn _ _ hs hm))

omit [DecidableEq n] in
/-- A single linear combination separates all the different joint spectral pairs. -/
lemma separate_pairs (x y : n → ℝ) :
    ∃ (t : ℝ) (f : ℝ → ℝ), t ≠ 0 ∧ ∀ i j, f (x i + t*y j) = x i := by
  classical
  let bad := fun q : (n × n) × (n × n) =>
    (x q.2.1 - x q.1.1)/(y q.1.2 - y q.2.2)
  obtain ⟨t,ht⟩ := ((finite_range bad).insert 0).exists_notMem
  have ht' : t ≠ 0 := fun e => ht (e.symm ▸ mem_insert _ _)
  let g := fun q : n × n => x q.1 + t*y q.2
  let f := fun z => if h : ∃ q, g q = z then x h.choose.1 else 0
  refine ⟨t,f,ht',fun i j => ?_⟩
  have h : ∃ q, g q = x i + t*y j := ⟨(i,j),rfl⟩
  rw [show f (x i+t*y j) = _ from dite_eq_left h]
  have hh : x h.choose.1 + t*y h.choose.2 = x i + t*y j := h.choose_spec
  by_cases h' : y h.choose.2 = y j
  · rw [h'] at hh
    exact add_right_cancel hh
  exfalso
  apply ht
  apply mem_insert_of_mem
  refine ⟨(h.choose,(i,j)),?_⟩
  change (x i - x h.choose.1) / (y h.choose.2 - y j) = t
  rw [div_eq_iff (sub_ne_zero.mpr h')]
  linarith

lemma move_matrix {A B V : Mat} {U W : unitaryGroup n ℂ} {x y : n → ℝ}
    (hu : rot U A = dg x) (hw : rot W B = dg y) (hv : A*V = V*B)
    {F G : Mat} {f : ℝ → ℝ} (hf : rot U F = dg (fun i => f (x i)))
    (hg : rot W G = dg (fun i => f (y i))) : F * V = V * G := by
  have he (P Q : Mat) : P*V=V*Q ↔
      rot U P * ((U:Mat)ᴴ*V*(W:Mat)) = (U:Mat)ᴴ*V*(W:Mat)*rot W Q := by
    simp only [rot,← mul_assoc]
    rw [mul_assoc _ (U:Mat) (U:Mat)ᴴ,u_right,mul_one,
        mul_assoc _ (W:Mat) (W:Mat)ᴴ,u_right,mul_one]
    constructor
    · intro h
      rw [mul_assoc _ P,h,← mul_assoc,mul_assoc _ Q]
    intro h
    have hh := congrArg (fun R : Mat => (U:Mat)*R*(W:Mat)ᴴ) h
    simp only [← mul_assoc,u_right,one_mul] at hh
    simpa only [mul_assoc,u_right,mul_one] using hh
  rw [he,hu,hw] at hv
  rw [he,hf,hg]
  exact move_dg hv f

def mask (y : n → ℝ) (j : n) (i : n) : ℝ := if y i = y j then 1 else 0

lemma eig_select {X Y : Mat} {V : unitaryGroup n ℂ} {y : n → ℝ} (hv : rot V Y = dg y)
    (hxy : X*Y=Y*X) (j : n) :
    ∃ P : Mat, rot V P = dg (mask y j) ∧ X*P = P*X ∧ Y*P = (y j) • P := by
  refine ⟨(V:Mat)*dg (mask y j)*(V:Mat)ᴴ,rot_back V _,?_,?_⟩
  · apply rot_inj V
    rw [rot_mul V X,rot_mul V _ X,rot_back]
    have hh := congrArg (rot V) hxy.symm
    rw [rot_mul,rot_mul,hv] at hh
    exact (move_dg hh fun a => if a=y j then 1 else 0).symm
  · apply rot_inj V
    rw [rot_mul V Y,rot_smul,rot_back,hv,dg_mul,dg_smul]
    congr 1
    funext i
    by_cases h : y i = y j <;> simp [mask,h]

/- On each spectral subspace of Y, recover X as the same function of X + tY. -/
lemma separate_matrix {X Y : Mat} (hxy : X*Y=Y*X)
    {U V W : unitaryGroup n ℂ} {x y z : n → ℝ} (hu : rot U X = dg x) (hv : rot V Y = dg y)
    {t : ℝ} (hw : rot W (X+t • Y) = dg z) {f : ℝ → ℝ}
    (hf : ∀ i j, f (x i + t*y j) = x i) :
    rot W X = dg (fun i => f (z i)) := by
  let D := (W:Mat)*dg (fun i => f (z i))*(W:Mat)ᴴ
  have hd : rot W D = dg (fun i => f (z i)) := rot_back W _
  suffices he : D = X by rw [← he,hd]
  apply rot_inj V
  ext i j
  obtain ⟨P,hp,hx,hy⟩ := eig_select hv hxy j
  have hl : (X+t • Y) * P = P * (X + (t*y j) • (1:Mat)) := by
    rw [add_mul,mul_add,Matrix.smul_mul,hy,hx,Matrix.mul_smul,mul_one,smul_smul]
  have hr : rot U (X+(t*y j) • (1:Mat)) = dg (fun i => x i + t*y j) := by
    rw [rot_add,rot_smul,rot_one,hu,← dg_const,dg_add]
  have hg : rot U X = dg (fun i => f (x i + t*y j)) := by simp only [hf,hu]
  have he' := congrArg (rot V) (move_matrix hw hr hl hd hg)
  rw [← hx,rot_mul V X P,rot_mul V D P,hp] at he'
  have hh := congrArg (fun T : Mat => T i j) he'
  simpa [dg, mul_diagonal,mask] using hh

theorem simultaneous {X Y : Mat} (hx : X.IsHermitian) (hy : Y.IsHermitian)
    (hxy : X*Y=Y*X) : ∃ (U : unitaryGroup n ℂ) (x y : n → ℝ),
    rot U X = dg x ∧ rot U Y = dg y := by
  obtain ⟨U,x,hu,_⟩ := resolve hx
  obtain ⟨V,y,hv,_⟩ := resolve hy
  obtain ⟨t,f,ht,hf⟩ := separate_pairs x y
  obtain ⟨W,z,hw,_⟩ := resolve (hx.add (hy.smul (show IsSelfAdjoint t from star_trivial _)))
  have hm := separate_matrix hxy hu hv hw hf
  rw [rot_add,rot_smul,hm,add_comm] at hw
  have he := eq_sub_of_add_eq hw
  rw [dg_sub] at he
  have he' := congrArg (fun R : Mat => t⁻¹ • R) he
  simp only [inv_smul_smul₀ ht,dg_smul] at he'
  exact ⟨W,_,_,hm,he'⟩

lemma root_basis {C : Mat} (hc : C.PosSemidef) {U : unitaryGroup n ℂ} {x : n → ℝ}
    (hu : rot U (C*C) = dg x) : rot U C = dg (fun i => Real.sqrt (x i)) := by
  have h := hc.isHermitian
  have hh : (C*C).IsHermitian := by
    rw [IsHermitian,conjTranspose_mul,h.eq]
  rw [← rot_spec hh hu]
  obtain ⟨V,c,hv,_⟩ := resolve h
  congr 1
  apply rot_inj V
  have hv' : rot V (C*C) = dg (fun i => c i^2) := by
    rw [rot_mul,hv,dg_mul];simp [sq]
  rw [hv,rot_spec hh hv']
  congr 1
  exact funext fun i => (Real.sqrt_sq (ps_values hc hv i)).symm

lemma scalar_tilt {x y b s : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hb : (x+y)*b = y) (hs : s ∈ Ioo 0 1) :
    x^(1+s)*b ≤ kappa s*(x*y^s) ∧
      (x^(1+s)*b = kappa s*(x*y^s) ↔ x*y=0 ∨ s*y=(1-s)*x) := by
  have hs' := hs.1
  rcases hx.eq_or_lt with h|hx'
  · subst x
    simp [Real.zero_rpow (by positivity : 1+s ≠ 0)]
  have he : y/x/(1+y/x) = b := by
    rw [← div_self hx'.ne', ← add_div, div_div_div_cancel_right₀ hx'.ne']
    exact (div_eq_iff (by positivity)).mpr (by rw [mul_comm,hb])
  have hr : kappa s * (x*y^s) = x^(1+s) * (kappa s * (y/x)^s) := by
    rw [Real.div_rpow hy hx,Real.rpow_add hx',Real.rpow_one]
    field_simp
  have h := kappa_scalar hs (div_nonneg hy hx)
  rw [he] at h
  have hxS : 0 < x^(1+s) := by positivity
  rw [hr,mul_le_mul_iff_right₀ hxS,mul_right_inj' hxS.ne',h.2]
  refine ⟨h.1,?_⟩
  rw [div_eq_zero_iff, mul_eq_zero, ← mul_div_assoc,div_eq_iff hx'.ne']
  simp [hx'.ne']

/-- Condition on all joint eigenvalues, including eigenspaces of dimension > 1. -/
def pairsOK (X Y : Mat) (s : ℝ) : Prop :=
  ∀ (v : n → ℂ), v ≠ 0 → ∀ x y : ℝ, X *ᵥ v = x • v → Y *ᵥ v = y • v →
    x*y = 0 ∨ s*y = (1-s)*x

lemma col_ne (U : unitaryGroup n ℂ) (i : n) : (U:Mat).col i ≠ 0 := by
  intro h
  have he := congrArg (fun v => (U:Mat)ᴴ *ᵥ v) h
  rw [← mulVec_single_one, mulVec_mulVec,u_left,one_mulVec,mulVec_zero] at he
  simpa using congrFun he i

lemma col_eig {X : Mat} {U : unitaryGroup n ℂ} {x : n → ℝ} (hu : rot U X = dg x)
    (i : n) : X *ᵥ (U:Mat).col i = x i • (U:Mat).col i := by
  have he : X*(U:Mat) = (U:Mat)*dg x := by
    rw [← hu,rot,← mul_assoc,← mul_assoc,u_right,one_mul]
  funext j
  change (X*(U:Mat)) j i = x i • (U:Mat) j i
  rw [he,dg,mul_diagonal,Complex.real_smul,mul_comm]

lemma joint_component {X : Mat} {U : unitaryGroup n ℂ} {x : n → ℝ}
    (hu : rot U X = dg x) {v : n → ℂ} {a : ℝ}
    (he : X *ᵥ v = a • v) {i : n} (hi : ((U:Mat)ᴴ *ᵥ v) i ≠ 0) : x i = a := by
  have hg : dg x *ᵥ ((U:Mat)ᴴ *ᵥ v) = a • ((U:Mat)ᴴ *ᵥ v) := by
    rw [← hu,rot,mulVec_mulVec,mul_assoc _ (U:Mat),u_right,mul_one,
      ← mulVec_mulVec,he,mulVec_smul]
  have hh := congrFun hg i
  rw [dg,mulVec_diagonal,Pi.smul_apply,Complex.real_smul] at hh
  exact Complex.ofReal_injective (mul_right_cancel₀ hi hh)

lemma pairs_iff {X Y : Mat} {U : unitaryGroup n ℂ} {x y : n → ℝ}
    (hu : rot U X = dg x) (hv : rot U Y = dg y) (s : ℝ) :
    pairsOK X Y s ↔ ∀ i, x i*y i = 0 ∨ s*y i = (1-s)*x i := by
  refine ⟨fun h i => h _ (col_ne U i) _ _ (col_eig hu i) (col_eig hv i),?_⟩
  intro h v hn a b ha hb
  have he : ∃ i, ((U:Mat)ᴴ *ᵥ v) i ≠ 0 := by
    by_contra! h
    have hh : (U:Mat)ᴴ *ᵥ v = 0 := funext h
    apply hn
    rw [← one_mulVec v,← u_right U,← mulVec_mulVec,hh,mulVec_zero]
  obtain ⟨i,hi⟩ := he
  rw [← joint_component hu ha hi,← joint_component hv hb hi]
  exact h i

/- Leave the equation as (x + y)b = y so the joint kernel needs no exceptional convention. -/
lemma b_entry {C B : Mat} {U : unitaryGroup n ℂ} {x y : n → ℝ}
    (hc : C.PosSemidef) (hb : B.PosSemidef) (ha : ∀ i, 0 ≤ x i)
    (hu : rot U (C*C) = dg (fun i => x i + y i))
    (hv : rot U (C*B*C) = dg y) (i : n) :
    (x i+y i) * (rot U B i i).re = y i := by
  have hy := ps_values (sandwich_ps hc hb) hv i
  have ht := root_basis hc hu
  have hh : Real.sqrt (x i+y i) * (rot U B i i).re * Real.sqrt (x i+y i) = y i := by
    rw [rot_mul,rot_mul,ht] at hv
    have he := congrArg (fun T : Mat => (T i i).re) hv
    simpa [dg,mul_diagonal,diagonal_mul] using he
  calc
    _ = (Real.sqrt (x i+y i))^2 * (rot U B i i).re := by
      rw [Real.sq_sqrt (add_nonneg (ha i) hy)]
    _ = _ := by convert hh using 1; ring

lemma trace_equality {A B C : Mat} (ha : A.PosSemidef) (hb : B.PosSemidef)
    (hc : C.PosSemidef) (hab : A+B=1) {s : ℝ} (hs : s ∈ Ioo 0 1)
    (he : C*A*C*(C*B*C) = C*B*C*(C*A*C)) :
    rt ((C*A*C)^(1+s)*B) = kappa s * rt ((C*A*C)*(C*B*C)^s) ↔
      pairsOK (C*A*C) (C*B*C) s := by
  have hx := sandwich_ps hc ha
  have hy := sandwich_ps hc hb
  obtain ⟨U,x,y,hu,hv⟩ := simultaneous hx.isHermitian hy.isHermitian he
  have hsum : rot U (C*C) = dg (fun i => x i + y i) := by
    rw [← sum_xy hab C,rot_add,hu,hv,dg_add]
  have hh (i : n) := scalar_tilt (ps_values hx hu i) (ps_values hy hv i)
    (b_entry hc hb (ps_values hx hu) hsum hv i) hs
  rw [pairs_iff hu hv,← rt_rot U, ← rt_rot U ((C*A*C)*(C*B*C)^s),rot_mul,
    rot_mul U (C*A*C) ((C*B*C)^s),rot_pow hx hu, rot_pow hy hv,hu,dg_mul,dg_rt,rt_dg,
    Finset.mul_sum]
  exact (Finset.sum_eq_sum_iff_of_le (s:=Finset.univ) (fun i _ => (hh i).1)).trans
    ⟨fun h i => (hh i).2.mp (h i (Finset.mem_univ i)),fun h i _ => (hh i).2.mpr (h i)⟩

theorem hierarchy_equality {A B C : Mat} (ha : A.PosSemidef) (hb : B.PosSemidef)
    (hc : C.PosSemidef) (hab : A+B=1) {s M : ℝ} (hs : s ∈ Ioo 0 1)
    (hm : 0 < M) (hM : ‖C*C‖ ≤ M) (N : ℕ) :
    rt ((C*A*C)^(1+s) * B) + remSum M N ((C*A*C)^(1+s/2)) (C*C) =
    kappa s * rt ((C*A*C)*(C*B*C)^s) ↔
    (C*A*C)*(C*B*C) = (C*B*C)*(C*A*C) ∧ pairsOK (C*A*C) (C*B*C) s := by
  have hs' := hs.1
  have hr (he : C*A*C*(C*B*C) = C*B*C*(C*A*C)) :
      remSum M N ((C*A*C)^(1+s/2)) (C*C) = 0 := by
    rw [← sum_xy hab C]
    exact rem_of_comm (sandwich_ps hc ha) he (by positivity) M N
  constructor
  · intro h
    have he := hierarchy_comm ha hb hc hab hs hm hM N h
    rw [hr he,add_zero] at h
    exact ⟨he,(trace_equality ha hb hc hab hs he).mp h⟩
  · rintro ⟨he,hp⟩
    rw [hr he,add_zero]
    exact (trace_equality ha hb hc hab hs he).mpr hp

theorem stable_equality {A B C : Mat} (ha : A.PosSemidef) (hb : B.PosSemidef)
    (hc : C.PosSemidef) (hab : A+B=1) {s M : ℝ} (hs : s ∈ Ioo 0 1)
    (hm : 0 < M) (hM : ‖C*C‖ ≤ M) (N : ℕ) :
    rt ((C*A*C)^(1+s) * B) + remSum M N ((C*A*C)^(1+s/2)) (C*C) +
    scaleFac s M * (∫ z, density s (C*A*C) (C*B*C) z ∂quadrant) =
    kappa s * rt ((C*A*C)*(C*B*C)^s) ↔
    (C*A*C)*(C*B*C) = (C*B*C)*(C*A*C) ∧ pairsOK (C*A*C) (C*B*C) s := by
  have hl := (tilt_stable ha hb hc hab hs hm hM N).2
  have hh := extra_nn (C*A*C) (C*B*C) hs hm
  have hr := rem_nn ((C*A*C)^(1+s/2)) (C*C) hm N
  constructor
  · intro h
    have he := stable_comm ha hb hc hab hs hm hM N h
    have hs' := hs.1
    have hz := rem_of_comm (sandwich_ps hc ha) he (p:=1+s/2) (by positivity) M N
    rw [sum_xy hab] at hz
    have hden : (∫ z, density s (C*A*C) (C*B*C) z ∂quadrant) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [on_quadrant] with p hp
      let X := C*A*C
      let Y := C*B*C
      let Q := shift Y p.2 + p.1 • X
      have hq : Q.PosDef := (shift_pd (sandwich_ps hc hb) hp.2).add_posSemidef
        ((sandwich_ps hc ha).smul hp.1.le)
      have hm' : X*Q=Q*X := by
        dsimp only [Q,shift,X,Y]
        rw [mul_add,mul_add,add_mul,add_mul,he,Matrix.mul_smul,Matrix.smul_mul,
          one_mul,mul_one,Matrix.mul_smul,Matrix.smul_mul]
      have hn : X*Q⁻¹=Q⁻¹*X := by
        calc
          _ = Q⁻¹ * (Q*X) * Q⁻¹ := by rw [← mul_assoc,pd_left hq,one_mul]
          _ = _ := by rw [← hm',mul_assoc, mul_assoc,pd_right hq,mul_one]
      change p.1 ^ s * hsSq (X^((1+s/2)/2) * (X*Q⁻¹-Q⁻¹*X) * X^((1+s/2)/2)) = 0
      rw [hn,sub_self,mul_zero,zero_mul,(hs_zero _).mpr rfl,mul_zero]
    rw [hz,add_zero,hden,mul_zero,add_zero] at h
    exact ⟨he,(trace_equality ha hb hc hab hs he).mp h⟩
  · rintro ⟨he,hp⟩
    have h := (trace_equality ha hb hc hab hs he).mpr hp
    exact le_antisymm hl (by linarith only [hr,hh,h])

lemma first_remainder {A B C : Mat} (ha : A.PosSemidef) (hc : C.PosSemidef)
    (hab : A+B=1) (M p : ℝ) :
    remSum M 1 ((C*A*C)^p) (C*C) =
    hsSq ((C*A*C)^p*(C*B*C)-(C*B*C)*(C*A*C)^p)/(24*M^3) := by
  rw [remSum,Finset.sum_range_one,coeff_zero,adR,adR,← sum_xy hab C,mul_add,add_mul,
    power_self (sandwich_ps hc ha),add_sub_add_left_eq_sub]
  ring

/-- Theorem 1.2, including the equality statements with and without the remainder. -/
theorem theorem12 {A B C : Mat} (ha : A.PosSemidef) (hb : B.PosSemidef)
    (hc : C.PosSemidef) (hab : A+B=1) {s M : ℝ} (hs : s ∈ Ioo 0 1)
    (hm : 0 < M) (hM : ‖C*C‖ ≤ M) :
    let X := C*A*C
    let Y := C*B*C
    let W := X^(1+s/2)
    let L := rt (X^(1+s) * B)
    let R := kappa s * rt (X * Y^s)
    let D := hsSq (W*Y-Y*W)/(24*M^3)
    let E := X*Y = Y*X ∧ pairsOK X Y s
    L + D ≤ R ∧ (L+D = R ↔ E) ∧ (L = R ↔ E) := by
  have h := hierarchy_direct ha hb hc hab hs hm hM 1
  have he := hierarchy_equality ha hb hc hab hs hm hM 1
  have he0 := hierarchy_equality ha hb hc hab hs hm hM 0
  rw [first_remainder ha hc hab] at h he
  rw [remSum, Finset.sum_range_zero, add_zero] at he0
  exact ⟨h,he,he0⟩

/-- The sharp coefficient cannot be decreased, even in any one prescribed
nonzero dimension, at any prescribed positive spectral cap. -/
theorem optimal [Nonempty n] {s M K : ℝ} (hs : s ∈ Ioo 0 1)
    (hm : 0 < M) (hk : K < kappa s) :
    ∃ A B C : Mat, A.PosSemidef ∧ B.PosSemidef ∧ C.PosSemidef ∧ A+B=1 ∧ ‖C*C‖ ≤ M ∧
      K * rt ((C*A*C)*(C*B*C)^s) < rt ((C*A*C)^(1+s)*B) := by
  let A := s • (1:Mat)
  let B := (1-s) • (1:Mat)
  let C := Real.sqrt M • (1:Mat)
  have ha : A.PosSemidef := PosSemidef.one.smul hs.1.le
  have hb : B.PosSemidef := PosSemidef.one.smul (sub_nonneg.mpr hs.2.le)
  have hc : C.PosSemidef := PosSemidef.one.smul (Real.sqrt_nonneg _)
  have hab : A+B=1 := by
    rw [show A+B = (s+(1-s)) • (1:Mat) from (add_smul _ _ _).symm,
      add_sub_cancel,one_smul]
  have hcc : C*C = M • (1:Mat) := by
    dsimp only [C]
    rw [Matrix.smul_mul,one_mul,smul_smul,← sq,Real.sq_sqrt hm.le]
  have hM : ‖C*C‖ ≤ M := by
    rw [hcc,norm_smul,Real.norm_of_nonneg hm.le,norm_one,mul_one]
  have hA : C*A*C = (s*M) • (1:Mat) := by
    unfold A
    rw [Matrix.mul_smul C s,mul_one,Matrix.smul_mul s C C,hcc,smul_smul]
  have hB : C*B*C = ((1-s)*M) • (1:Mat) := by
    unfold B
    rw [Matrix.mul_smul C (1-s),mul_one,Matrix.smul_mul (1-s) C C,hcc,smul_smul]
  have he : C*A*C*(C*B*C) = C*B*C*(C*A*C) := by
    rw [hA,hB,← dg_const,← dg_const,dg_mul,dg_mul];simp [mul_comm]
  let U : unitaryGroup n ℂ := 1
  have hu : rot U (C*A*C) = dg (fun _ => s*M) := by
    rw [hA,rot_smul,rot_one,dg_const]
  have hv : rot U (C*B*C) = dg (fun _ => (1-s)*M) := by
    rw [hB,rot_smul,rot_one,dg_const]
  have hp : pairsOK (C*A*C) (C*B*C) s :=
    (pairs_iff hu hv s).mpr fun _ => Or.inr (by ring)
  refine ⟨A,B,C,ha,hb,hc,hab,hM,?_⟩
  rw [(trace_equality ha hb hc hab hs he).mpr hp]
  apply mul_lt_mul_of_pos_right hk
  rw [← rt_rot U,rot_mul,hu,rot_pow (sandwich_ps hc hb) hv,dg_mul,rt_dg]
  have h1 := hs.1
  have h2 := sub_pos.mpr hs.2
  exact Finset.sum_pos (fun _ _ => by positivity) Finset.univ_nonempty

omit [DecidableEq n] in
lemma iterate_eq (S W : Mat) (j : ℕ) :
    (fun T : Mat => T*S-S*T)^[j] W = adR W S j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply',ih];rfl

lemma beta_eq {s : ℝ} (hs : s ∈ Ioo 0 1) :
    IntegrableOn (fun t : ℝ => t^(s-1)/(t+1)) (Ioi 0) ∧
    (∫ t in Ioi (0:ℝ), t^(s-1)/(t+1)) = betaC s := by
  simpa only [Mass,mul_one,Real.one_rpow,one_mul] using
    (Mass.power hs (show (0:ℝ) ≤ 1 from zero_le_one))

omit [DecidableEq n] in
lemma trace_im {P Q : Mat} (hp : P.PosSemidef) (hq : Q.PosSemidef) :
    (P*Q).trace.im = 0 := by
  apply Complex.conj_eq_iff_im.mp
  change star (P*Q).trace = _
  rw [← trace_conjTranspose,conjTranspose_mul,hp.isHermitian.eq,hq.isHermitian.eq,
    trace_mul_comm]

end TraceStrong
end
