module

-- Math collection. Rebased project imports. See notices/sources.json.

/- Copyright 2026 Chen Yanxi. Released under Apache 2.0, see LICENSE.
   Developed with OpenAI Codex (GPT-6). See NOTICE and README.md for attribution. -/

public import Math.LinearAlgebra.TraceTilting.Strong.Moment

/-!
# Higher commutator remainders, with extension to the closed cone
-/

@[expose] public section

open Matrix MeasureTheory Set Filter Topology
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder NNReal
noncomputable section
namespace TraceStrong
variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "Mat" => Matrix n n ℂ
set_option maxHeartbeats 850000

/-- Coefficient of the squared (k+1)-fold commutator. -/
def coeff (M : ℝ) (k : ℕ) : ℝ := ((2*k+1:ℝ)/(2*k+3))/(2*M)^(2*k+3)

lemma coeff_pos {M : ℝ} (hm : 0 < M) (k : ℕ) : 0 < coeff M k := by
  unfold coeff; positivity

lemma coeff_zero (M : ℝ) : coeff M 0 = 1/(24*M^3) := by
  norm_num [coeff]; ring

lemma coeff_one (M : ℝ) : coeff M 1 = 3/(160*M^5) := by
  norm_num [coeff]; ring

/- Derivative of the polynomial gp. The discarded terms are nonnegative for 0 ≤ z < 1. -/
def gs (N : ℕ) (z : ℝ) : ℝ := ∑ k ∈ Finset.range N, (2*k+1:ℝ)*z^(2*k+2)
def gp (N : ℕ) (z : ℝ) : ℝ := ∑ k ∈ Finset.range N, ((2*k+1:ℝ)/(2*k+3))*z^(2*k+3)

lemma odd_sum_bound (N : ℕ) {z : ℝ} (hz : 0 ≤ z) (hz1 : z < 1) :
    gs N z ≤ z^2/(1-z)^2 := by
  have h : gs N z * (1-z)^2 + z^(2*N+2)*(1+2*N*(1-z)) ≤ z^2 := by
    induction N with
    | zero => simp [gs]
    | succ k ih =>
      apply le_trans _ ih
      rw [gs,gs, Finset.sum_range_succ,Nat.cast_succ,
        show 2*(k+1)+2 = 2*k+2+2 by omega,pow_add z (2*k+2)]
      have ht : 0 ≤ (2*(k:ℝ)+2) * z^(2*k+2) * z * (1-z)^2 := by positivity
      linarith only [ht]
  have hd := sub_pos.mpr hz1
  exact (le_div_iff₀ (by positivity)).mpr (le_trans
    (le_add_of_nonneg_right (by positivity)) h)

lemma gp_deriv (N : ℕ) (z : ℝ) : HasDerivAt (gp N) (gs N z) z := by
  refine HasDerivAt.fun_sum fun k _ => ?_
  convert ((hasDerivAt_id' z).fun_pow (2*k+3)).const_mul
    ((2*k+1:ℝ)/(2*k+3)) using 1
  push_cast
  field_simp

/- For c > d > 0 put z = 1 - d/c. This is the mean deficit multiplied by c² - d². -/
def lgDef (z : ℝ) := (1-z)⁻¹-(1-z)+2*Real.log (1-z)

lemma lg_deriv {z : ℝ} (hz : z < 1) : HasDerivAt lgDef (z^2/(1-z)^2) z := by
  have hn := (sub_pos.mpr hz).ne'
  have hh := (hasDerivAt_id' z).const_sub 1
  convert ((hh.inv hn).sub hh).add ((hh.log hn).const_mul 2) using 1
  · rfl
  field_simp
  ring

lemma gp_bound (N : ℕ) {z : ℝ} (hz : 0 ≤ z) (hz1 : z < 1) :
    gp N z ≤ lgDef z := by
  let f := fun u => lgDef u - gp N u
  have hd : ∀ u ∈ Ico (0:ℝ) 1,
      HasDerivAt f (u^2/(1-u)^2 - gs N u) u :=
    fun u hu => (lg_deriv hu.2).sub (gp_deriv N u)
  have hm : MonotoneOn f (Ico (0:ℝ) 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico _ _)
      (fun u hu => (hd u hu).continuousAt.continuousWithinAt)
      (f' := fun u => u^2/(1-u)^2 - gs N u)
      (fun u hu => (hd u (interior_subset hu)).hasDerivWithinAt) ?_
    intro u hu
    have h := interior_subset hu
    exact sub_nonneg.mpr (odd_sum_bound N h.1 h.2)
  have h := hm (left_mem_Ico.mpr zero_lt_one) ⟨hz,hz1⟩ hz
  rw [show f 0 = 0 by simp [f,lgDef,gp]] at h
  exact sub_nonneg.mp h

def gapPoly (M : ℝ) (N : ℕ) (a b : ℝ) :=
  ∑ k ∈ Finset.range N, coeff M k * ((a-b)^2)^(k+1)

lemma gp_lower {a b M z : ℝ} (hm : 0 < M) (hab : b ≤ a)
    (hz : (a-b)/(2*M) ≤ z) (N : ℕ) :
    gapPoly M N a b * (a-b) ≤ gp N z := by
  rw [gapPoly,gp,Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ => ?_
  have hd := sub_nonneg.mpr hab
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hz (2*k+3)) (by positivity))
  rw [coeff, ← pow_mul,div_pow]
  exact le_of_eq (by ring)

lemma lgDef_value {c d : ℝ} (hc : 0 < c) (hd : 0 < d) (hdc : d < c) :
    lgDef (1-d/c) = (c⁻¹*d⁻¹ - ld (c^2) (d^2)) * (c^2-d^2) := by
  have hcd := pow_lt_pow_left₀ hdc hd.le (by decide : (2:ℕ) ≠ 0)
  rw [lgDef, sub_sub_cancel,Real.log_div hd.ne' hc.ne',ld, ite_eq_right hcd.ne',
    sub_mul,div_mul_cancel₀ _ (sub_ne_zero.mpr hcd.ne'),Real.log_pow,Real.log_pow]
  push_cast
  field_simp
  ring

lemma log_gap_ordered {c d M : ℝ} (hd : 0 < d) (hdc : d < c) (hcM : c^2 ≤ M)
    (N : ℕ) :
    ld (c^2) (d^2) + gapPoly M N (c^2) (d^2) ≤ c⁻¹*d⁻¹ := by
  have hc := hd.trans hdc
  have hm := lt_of_lt_of_le (by positivity : 0 < c^2) hcM
  have hcd := pow_lt_pow_left₀ hdc hd.le (by decide : (2:ℕ) ≠ 0)
  have hz := sub_nonneg.mpr ((div_le_one hc).mpr hdc.le)
  have hz1 := sub_lt_self (1:ℝ) (div_pos hd hc)
  have hh : (c^2-d^2)/(2*M) ≤ 1-d/c := by
    apply le_trans (div_le_div_of_nonneg_left (sub_nonneg.mpr hcd.le)
      (by positivity : 0 < 2*c^2) (by gcongr : 2*c^2 ≤ 2*M))
    field_simp
    nlinarith [sq_nonneg (c-d)]
  have hg := (gp_lower hm hcd.le hh N).trans (gp_bound N hz hz1)
  rw [lgDef_value hc hd hdc] at hg
  linarith only [le_of_mul_le_mul_right hg (sub_pos.mpr hcd)]

theorem poly_gap {c d M : ℝ} (hc : 0 < c) (hd : 0 < d)
    (hcM : c^2 ≤ M) (hdM : d^2 ≤ M) (N : ℕ) :
    ld (c^2) (d^2) + gapPoly M N (c^2) (d^2) ≤ c⁻¹*d⁻¹ := by
  rcases lt_trichotomy c d with h|h|h
  · rw [ld_swap, mul_comm, gapPoly,sub_sq_comm]
    exact log_gap_ordered hc h hdM N
  · subst d; simp [gapPoly, pow_two]
  exact log_gap_ordered hd h hcM N

/-- Right commutator R ↦ RS - SR, iterated j times. -/
def adR (W S : Mat) : ℕ → Mat
  | 0 => W
  | j+1 => adR W S j * S - S * adR W S j

def hsSq (R : Mat) := rt (Rᴴ*R)

def remSum (M : ℝ) (N : ℕ) (W S : Mat) :=
  ∑ k ∈ Finset.range N, coeff M k * hsSq (adR W S (k+1))

omit [DecidableEq n] in
lemma hs_formula (R : Mat) : hsSq R = ∑ i, ∑ j, en (R i j) := by
  rw [hsSq,rt_mul,rt_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_apply,Complex.re_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [conjTranspose_apply,en_mul,Complex.ofReal_re]

omit [DecidableEq n] in
lemma hs_nn (R : Mat) : 0 ≤ hsSq R := by
  rw [hs_formula]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => en_nn _

omit [DecidableEq n] in
lemma hs_zero (R : Mat) : hsSq R = 0 ↔ R = 0 := by
  rw [hs_formula]
  constructor
  · intro h
    ext i j
    apply (en_zero _).mp
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (s:=Finset.univ)
      (f:=fun i => ∑ j, en (R i j))
      (fun _ _ => Finset.sum_nonneg (fun _ _ => en_nn _))).mp h i (Finset.mem_univ _)
    exact (Finset.sum_eq_zero_iff_of_nonneg (s:=Finset.univ) (f:=fun j => en (R i j))
      (fun _ _ => en_nn _)).mp hi j (Finset.mem_univ _)
  · intro h
    simp [h, en]

lemma rot_ad (U : unitaryGroup n ℂ) (W S : Mat) (j : ℕ) :
    rot U (adR W S j) = adR (rot U W) (rot U S) j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [adR, rot_sub,rot_mul,rot_mul,ih,adR]

lemma hs_rot (U : unitaryGroup n ℂ) (W : Mat) : hsSq (rot U W) = hsSq W := by
  rw [hsSq,← rot_star,← rot_mul,rt_rot];rfl

lemma ad_diagonal (x : n → ℝ) (W : Mat) (m : ℕ) (i j : n) :
    en (adR W (dg x) m i j) = ((x i - x j)^2)^m * en (W i j) := by
  induction m with
  | zero => simp [adR]
  | succ m ih =>
    have he : adR W (dg x) (m+1) i j = ((x j - x i : ℝ) : ℂ) * adR W (dg x) m i j := by
      rw [adR,Matrix.sub_apply]
      simp only [dg,diagonal_mul,mul_diagonal,Complex.ofReal_sub]
      ring
    rw [he,en_real,ih, sub_sq_comm, pow_succ]
    ring

lemma rem_expansion {U : unitaryGroup n ℂ} {S : Mat} {x : n → ℝ}
    (hu : rot U S = dg x) (W : Mat) (M : ℝ) (N : ℕ) :
    remSum M N W S = ∑ i, ∑ j, en (rot U W i j) * gapPoly M N (x i) (x j) := by
  unfold remSum
  simp_rw [← hs_rot U (adR W S _),rot_ad,hu,hs_formula,ad_diagonal, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [gapPoly,Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

lemma eig_cap {S : Mat} (hs : S.IsHermitian) {U : unitaryGroup n ℂ} {x : n → ℝ}
    (hu : rot U S = dg x) {M : ℝ} (hM : ‖S‖ ≤ M) (i : n) : x i ≤ M := by
  have he := IsSelfAdjoint.le_algebraMap_norm_self S hs.isSelfAdjoint
  rw [Algebra.algebraMap_eq_smul_one] at he
  have hp := nonneg_iff_posSemidef.mp (sub_nonneg.mpr he)
  have ht : rot U (‖S‖ • (1:Mat) - S) = dg (fun i => ‖S‖-x i) := by
    rw [rot_sub,rot_smul,rot_one,hu,← dg_const,dg_sub]
  exact (sub_nonneg.mp (ps_values hp ht i)).trans hM

lemma matrix_gap {C W : Mat} (hc : C.PosDef) (hcc : (C*C).PosDef) (hw : W.IsHermitian)
    {M : ℝ} (hM : ‖C*C‖ ≤ M) (N : ℕ) :
    logForm (C*C) W + remSum M N W (C*C) ≤ rt (W*C⁻¹*W*C⁻¹) := by
  obtain ⟨U,c,hu,_⟩ := resolve hc.isHermitian
  have hv : rot U (C*C) = dg (fun i => c i^2) := by
    rw [rot_mul,hu,dg_mul];simp [sq]
  have hcp := pd_values hc hu
  have hcm := eig_cap hcc.isHermitian hv hM
  have hh : logForm (C*C) W = _ := (log_spectral hcc hw hv).2
  rw [hh,rem_expansion hv,rt_cycle, ← rt_rot U,rot_mul,rot_mul,rot_mul,rot_inv U hc,hu,
    inv_dg hcp,← mul_assoc,dg_sandwich _ _ (rot_herm U hw),← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← mul_add,mul_comm ((c i)⁻¹ * (c j)⁻¹)]
  exact mul_le_mul_of_nonneg_left (poly_gap (hcp i) (hcp j) (hcm i) (hcm j) N) (en_nn _)

lemma pair_power {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (s : ℝ) :
    2 * (x^(1+s/2) * y^(1+s/2)) ≤ x^(1+s) * y + y^(1+s) * x := by
  rw [Real.rpow_add hx,Real.rpow_add hy,Real.rpow_add hx,Real.rpow_add hy,
    Real.rpow_one,Real.rpow_one,← pow_split hx s,← pow_split hy s]
  linarith only [mul_nonneg (mul_pos hx hy).le (sq_nonneg (x^(s/2)-y^(s/2)))]

lemma exchange_power {X D : Mat} (hx : X.PosDef) (hd : D.IsHermitian) (s : ℝ) :
    rt (X^(1+s/2)*D*X^(1+s/2)*D) ≤ rt (X^(1+s)*D*X*D) := by
  obtain ⟨U,x,hu,_⟩ := resolve hx.isHermitian
  have h := rot_herm U hd
  have hxp := pd_values hx hu
  rw [← rt_rot U,← rt_rot U (X^(1+s)*D*X*D)]
  simp only [rot_mul,rot_pow hx.posSemidef hu,hu,dg_sandwich _ _ h]
  let f := fun i j => x i^(1+s) * x j * en (rot U D i j)
  have he : (∑ i, ∑ j, f j i) = ∑ i, ∑ j, f i j := Finset.sum_comm
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 2)
  have he' : 2 * (∑ i, ∑ j, f i j) = (∑ i, ∑ j, f i j) + (∑ i, ∑ j, f j i) := by
    rw [he, two_mul]
  rw [he']
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  unfold f
  rw [en_symm h j i, ← add_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (pair_power (hxp i) (hxp j) s) (en_nn _)

omit [DecidableEq n] in
lemma sandwich_ps {C A : Mat} (hc : C.PosSemidef) (ha : A.PosSemidef) :
    (C*A*C).PosSemidef := by
  simpa only [hc.isHermitian.eq] using ha.conjTranspose_mul_mul_same C

omit [DecidableEq n] in
lemma sandwich_pd {C A : Mat} (hc : C.PosDef) (ha : A.PosDef) :
    (C*A*C).PosDef := by
  simpa only [hc.isHermitian.eq] using ha.conjTranspose_mul_mul_same hc.mulVec_injective

lemma sum_xy {A B : Mat} (h : A+B=1) (C : Mat) : C*A*C + C*B*C = C*C := by
  rw [← add_mul, ← mul_add,h,mul_one]

section RightLimits
local notation "F₀" => 𝓝[>] (0:ℝ)
variable {f g : ℝ → Matrix n n ℂ} {A B : Matrix n n ℂ}

omit [DecidableEq n] in
lemma rt_limit (hf : Tendsto f F₀ (𝓝 A)) :
    Tendsto (fun t => rt (f t)) F₀ (𝓝 (rt A)) := by
  have h : Continuous (fun X : Mat => rt X) := by simp only [rt_sum]; fun_prop
  exact (h.tendsto A).comp hf

omit [DecidableEq n] in
lemma hs_limit (hf : Tendsto f F₀ (𝓝 A)) :
    Tendsto (fun t => hsSq (f t)) F₀ (𝓝 (hsSq A)) := by
  have h : Continuous (fun X : Mat => hsSq X) := by
    simp only [hs_formula,en,Complex.normSq_apply]
    fun_prop
  exact (h.tendsto A).comp hf

lemma pow_limit (hf : Tendsto f F₀ (𝓝 A)) (ha : A.PosSemidef)
    (h : ∀ᶠ t in F₀, (f t).PosSemidef) {p : ℝ} (hp : 0 < p) :
    Tendsto (fun t => (f t)^p) F₀ (𝓝 (A^p)) := by
  let r : ℝ≥0 := ⟨p,hp.le⟩
  have hr : 0 < r := hp
  have ht : Tendsto f F₀ (𝓝[{a | 0 ≤ a}] A) :=
    tendsto_nhdsWithin_iff.mpr ⟨hf,h.mono fun _ ht => ht.nonneg⟩
  have h' := ((CFC.continuousOn_nnrpow (A:=Mat) r) A ha.nonneg).tendsto.comp ht
  simpa only [Function.comp_def,CFC.nnrpow_eq_rpow hr,show (r : ℝ) = p from rfl] using h'

omit [DecidableEq n] in
lemma ad_limit (hf : Tendsto f F₀ (𝓝 A)) (hg : Tendsto g F₀ (𝓝 B)) (j : ℕ) :
    Tendsto (fun t => adR (f t) (g t) j) F₀ (𝓝 (adR A B j)) := by
  induction j with
  | zero => exact hf
  | succ j ih => exact (ih.mul hg).sub (hg.mul ih)

omit [DecidableEq n] in
lemma rem_limit (hf : Tendsto f F₀ (𝓝 A)) (hg : Tendsto g F₀ (𝓝 B))
    {m : ℝ → ℝ} {M : ℝ} (hm : Tendsto m F₀ (𝓝 M)) (hp : 0 < M) (N : ℕ) :
    Tendsto (fun t => remSum (m t) N (f t) (g t)) F₀ (𝓝 (remSum M N A B)) := by
  unfold remSum
  refine tendsto_finsetSum _ fun k _ => ?_
  have h : ContinuousAt (fun x => coeff x k) M := by
    unfold coeff
    fun_prop (disch:=positivity)
  exact (h.tendsto.comp hm).mul (hs_limit (ad_limit hf hg (k+1)))
end RightLimits

/- This simultaneous approximation keeps A + B = 1 and makes C and A positive definite. -/
def reg (A : Mat) (t : ℝ) := (1-t) • A + t • (1:Mat)
def shrink (B : Mat) (t : ℝ) := (1-t) • B
def thicken (C : Mat) (t : ℝ) := C + t • (1:Mat)

omit [Fintype n] in
lemma regular {A B C : Mat} (ha : A.PosSemidef) (hb : B.PosSemidef)
    (hc : C.PosSemidef) (hab : A+B=1) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), (reg A t).PosDef ∧ (shrink B t).PosSemidef ∧
    (thicken C t).PosDef ∧ reg A t + shrink B t = 1 := by
  filter_upwards [(nhdsGT_basis (0:ℝ)).mem_of_mem (show (0:ℝ) < 1 by norm_num)] with t ht
  have h1 : 0 ≤ 1-t := sub_nonneg.mpr ht.2.le
  refine ⟨plus_pd (ha.smul h1) (PosDef.one.smul ht.1), hb.smul h1,
    plus_pd hc (PosDef.one.smul ht.1), ?_⟩
  rw [reg,shrink,add_right_comm,← smul_add,hab,← add_smul,sub_add_cancel,one_smul]

omit [Fintype n] in
lemma reg_limit (A : Mat) : Tendsto (reg A) (𝓝[>] (0:ℝ)) (𝓝 A) := by
  have h : Continuous (reg A) := by unfold reg; fun_prop
  simpa [reg] using (h.tendsto 0).mono_left nhdsWithin_le_nhds
omit [Fintype n] [DecidableEq n] in
lemma shrink_limit (B : Mat) : Tendsto (shrink B) (𝓝[>] (0:ℝ)) (𝓝 B) := by
  have h : Continuous (shrink B) := by unfold shrink; fun_prop
  simpa [shrink] using (h.tendsto 0).mono_left nhdsWithin_le_nhds
omit [Fintype n] in
lemma thicken_limit (C : Mat) : Tendsto (thicken C) (𝓝[>] (0:ℝ)) (𝓝 C) := by
  have h : Continuous (thicken C) := by unfold thicken; fun_prop
  simpa [thicken] using (h.tendsto 0).mono_left nhdsWithin_le_nhds

end TraceStrong
end
