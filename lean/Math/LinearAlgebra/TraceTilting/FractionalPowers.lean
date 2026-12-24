module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.LinearAlgebra.TraceTilting.Resolvent

-- Reorganized for Lean 4.35.0. See NOTICE for sources and credits.

@[expose] public section

open Matrix MeasureTheory Set
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder NNReal
noncomputable section
namespace MO431996
variable {n : Type*} [Fintype n]
local notation "M" => Matrix n n ℂ
variable [DecidableEq n]

def trMap (X B : M) : M →L[ℝ] ℝ :=
  Complex.reCLM.comp ((Matrix.traceLinearMap n ℝ ℂ).comp
    ((LinearMap.mulRight ℝ B).comp (LinearMap.mulLeft ℝ X))).toContinuousLinearMap

lemma trMap_apply (X B H : M) : trMap X B H = (X * H * B).trace.re := rfl

set_option maxHeartbeats 650000 in
lemma kernel_repr {X : M} (hX : 0 ≤ X) {s t : ℝ} (hs : s ∈ Ioo 0 1) (ht : 0 < t) :
    cfcₙ (Real.rpowIntegrand₀₁ s t) X =
      t^s • (t⁻¹ • (1 : M) - (t • (1 : M) + X)⁻¹) := by
  have hc : ContinuousOn (Real.rpowIntegrand₀₁ s t) (quasispectrum ℝ X) :=
    (Real.continuousOn_rpowIntegrand₀₁_Ici hs ht).mono (by grind)
  rw [cfcₙ_eq_cfc hc Real.rpowIntegrand₀₁_zero_right]
  have hn : ∀ r ∈ spectrum ℝ X, t+r ≠ 0 := by grind
  have hh : ContinuousOn (fun z : ℝ => (t+z)⁻¹) (spectrum ℝ X) :=
    (continuousOn_const.add continuousOn_id).inv₀ hn
  unfold Real.rpowIntegrand₀₁
  rw [cfc_const_mul (t^s) (fun z : ℝ => t⁻¹ - (t+z)⁻¹) X (continuousOn_const.sub hh),
    cfc_sub (fun _ : ℝ => t⁻¹) (fun z : ℝ => (t+z)⁻¹) X continuousOn_const hh,
    cfc_const .., cfc_inv _ _ hn (continuousOn_const.add continuousOn_id), cfc_const_add t (fun z : ℝ => z) X continuousOn_id, cfc_id' ..,
    Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
    ← Matrix.nonsing_inv_eq_ringInverse]

theorem integrate_eq {X Y : M} (hX : 0 ≤ X) (hY : 0 ≤ Y) {s : ℝ} (hs : s ∈ Ioo 0 1)
    {F G : M →L[ℝ] ℝ}
    (h : ∀ t : ℝ, 0 < t →
     F (t⁻¹ • (1 : M) - (t • (1 : M) + X)⁻¹) ≤
     G (t⁻¹ • (1 : M) - (t • (1 : M) + Y)⁻¹)) :
    F (X ^ s) ≤ G (Y ^ s) ∧
    (G (Y ^ s) ≤ F (X ^ s) → ∃ t : ℝ, 0 < t ∧
      G (t⁻¹ • (1 : M) - (t • (1 : M) + Y)⁻¹) ≤
      F (t⁻¹ • (1 : M) - (t • (1 : M) + X)⁻¹)) := by
  by_cases htriv : (1 : M) = 0
  · have hz : ∀ x : M, x = 0 := fun x => by
      simpa only [one_mul, zero_mul] using congrArg (fun y => y * x) htriv
    rw [hz (X ^ s), hz (Y ^ s), map_zero, map_zero]
    refine ⟨le_rfl, fun _ => ⟨1, zero_lt_one, ?_⟩⟩
    rw [hz ((1 : ℝ)⁻¹ • (1 : M) - ((1 : ℝ) • (1 : M) + X)⁻¹),
      hz ((1 : ℝ)⁻¹ • (1 : M) - ((1 : ℝ) • (1 : M) + Y)⁻¹), map_zero, map_zero]
  let p : ℝ≥0 := ⟨s, hs.1.le⟩
  have hp : p ∈ Ioo 0 1 := ⟨hs.1,hs.2⟩
  obtain ⟨μ, hμ⟩ := CFC.exists_measure_nnrpow_eq_integral_cfcₙ_rpowIntegrand₀₁ M hp
  obtain ⟨iX, eX⟩ := hμ X hX
  obtain ⟨iY, eY⟩ := hμ Y hY
  have hn : μ.restrict (Ioi 0) ≠ 0 := by
    intro hz
    have ho := (hμ 1 (show (0 : M) ≤ 1 from zero_le_one)).2
    rw [CFC.nnrpow_eq_rpow hp.1, CFC.one_rpow, hz, integral_zero_measure] at ho
    exact htriv ho
  have : (ae (μ.restrict (Ioi 0))).NeBot := ae_neBot.mpr hn
  let f (t : ℝ) := F (cfcₙ (Real.rpowIntegrand₀₁ s t) X)
  let g (t : ℝ) := G (cfcₙ (Real.rpowIntegrand₀₁ s t) Y)
  have hle : f ≤ᵐ[μ.restrict (Ioi 0)] g := by
    filter_upwards [ae_restrict_mem (μ := μ) (measurableSet_Ioi (a := (0 : ℝ)))] with t ht
    dsimp only [f, g]
    rw [kernel_repr hX hs ht, kernel_repr hY hs ht, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (h t ht) (Real.rpow_nonneg (le_of_lt ht) s)
  have hf : Integrable f (μ.restrict (Ioi 0)) := F.integrable_comp iX
  have hg : Integrable g (μ.restrict (Ioi 0)) := G.integrable_comp iY
  have fi : F (X ^ s) = ∫ t in Ioi 0, f t ∂μ := by
    change F (X ^ (p : ℝ)) = _
    rw [← CFC.nnrpow_eq_rpow (a := X) hp.1, eX, ← F.integral_comp_comm iX]
    rfl
  have gi : G (Y ^ s) = ∫ t in Ioi 0, g t ∂μ := by
    change G (Y ^ (p : ℝ)) = _
    rw [← CFC.nnrpow_eq_rpow (a := Y) hp.1, eY, ← G.integral_comp_comm iY]
    rfl
  rw [fi,gi]
  have hfg := integral_mono_ae hf hg hle
  refine ⟨hfg, fun hrev => ?_⟩
  have he := (integral_eq_iff_of_ae_le hf hg hle).mp (le_antisymm hfg hrev)
  obtain ⟨t,hte,ht⟩ := (he.and (ae_restrict_mem (μ := μ) measurableSet_Ioi)).exists
  refine ⟨t, ht, ?_⟩
  dsimp only [f, g] at hte
  rw [kernel_repr hX hs ht, kernel_repr hY hs ht, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hte
  exact (mul_left_cancel₀ (Real.rpow_pos_of_pos ht s).ne' hte).ge

lemma pow_plus {X : M} (hX : 0 ≤ X) {s : ℝ} (hs : 0 < s) :
    X ^ (1 + s) = X * X ^ s := by
  let p : ℝ≥0 := ⟨s, hs.le⟩
  have hp : 0 < p := hs
  have he : (1 + s) = ((1 + p : ℝ≥0) : ℝ) := by rfl
  rw [he, ← CFC.nnrpow_eq_rpow (show 0 < 1+p by positivity), CFC.nnrpow_add zero_lt_one hp,
    CFC.nnrpow_one X hX, CFC.nnrpow_eq_rpow hp]
  rfl

lemma kernel_le {X A B C Y : M} (hA : A.PosSemidef) (hC : C.PosSemidef)
    (hY : Y.PosSemidef) (hAB : A+B=1) (hX : X = C * A * C)
    (hsum : C*C = X+Y) {t : ℝ} (ht : 0 < t) :
    trMap X B (t⁻¹ • (1 : M) - (t • (1 : M) + X)⁻¹) ≤
    trMap X 1 (t⁻¹ • (1 : M) - (t • (1 : M) + Y)⁻¹) ∧
    (trMap X 1 (t⁻¹ • (1 : M) - (t • (1 : M) + Y)⁻¹) ≤
     trMap X B (t⁻¹ • (1 : M) - (t • (1 : M) + X)⁻¹) → Y * X = 0) := by
  have hr := resolvent_trace hA hC hY hAB hX hsum ht
  have hab : (X*A).trace.re + (X*B).trace.re = X.trace.re := by
    rw [← Complex.add_re, ← trace_add, ← mul_add, hAB, mul_one]
  simp only [trMap_apply, mul_sub, sub_mul, mul_one, Matrix.mul_smul, Matrix.smul_mul,
    trace_sub, trace_smul, Complex.sub_re, Complex.smul_re, smul_eq_mul]
  constructor
  · apply le_of_mul_le_mul_left _ ht
    simp only [mul_sub, ← mul_assoc t t⁻¹, mul_inv_cancel₀ ht.ne', one_mul]
    linarith [hr.1]
  · intro hrev
    apply hr.2
    have hm := mul_le_mul_of_nonneg_left hrev ht.le
    simp only [mul_sub, ← mul_assoc t t⁻¹, mul_inv_cancel₀ ht.ne', one_mul] at hm
    linarith

omit [DecidableEq n] in
lemma psd_sandwich {C X : M} (hC : C.PosSemidef) (hX : X.PosSemidef) :
    (C * X * C).PosSemidef := by
  simpa only [hC.isHermitian.eq] using hX.mul_mul_conjTranspose_same C

omit [DecidableEq n] in
lemma real_trace {P Q : M} (hP : P.IsHermitian) (hQ : Q.IsHermitian) :
    (P*Q).trace.im = 0 := by
  apply Complex.conj_eq_iff_im.mp
  change star (P*Q).trace = _
  rw [← trace_conjTranspose, conjTranspose_mul, hP.eq, hQ.eq, trace_mul_comm]

lemma right_zero {X Y : M} {s : ℝ} (hY : Y.PosSemidef) (hs : s ∈ Ioo 0 1)
    (hxy : X * Y = 0) : ((Y ^ s) * X).trace.re ≤ 0 := by
  have hy : 0 ≤ Y := nonneg_iff_posSemidef.mpr hY
  have hz : ∀ t : ℝ, 0 < t →
      trMap X 1 (t⁻¹ • (1 : M) - (t • (1 : M) + Y)⁻¹) ≤
      (0 : M →L[ℝ] ℝ) (t⁻¹ • (1 : M) - (t • (1 : M) + Y)⁻¹) := by
    intro t ht
    let W := t • (1 : M) + Y
    have hw : W.PosDef := q_shift_def ht hY
    have hm : X * W = t • X := by
      dsimp [W]
      rw [mul_add, Matrix.mul_smul, mul_one, hxy, add_zero]
    have hxi : X * W⁻¹ = t⁻¹ • X := by
      calc
        _ = (t⁻¹ • (X * W)) * W⁻¹ := by rw [hm, inv_smul_smul₀ ht.ne']
        _ = _ := by rw [Matrix.smul_mul, mul_assoc, pd_mul_inv hw, mul_one]
    rw [trMap_apply, mul_one, mul_sub, Matrix.mul_smul, mul_one, hxi, sub_self, trace_zero]
    exact le_rfl
  have hf := (integrate_eq hy hy hs hz).1
  rw [trMap_apply, mul_one, trace_mul_comm] at hf
  exact hf

lemma psd_product {P Q : M} (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    0 ≤ (P*Q).trace.re := by
  let L := CFC.sqrt P
  have hL : L.PosSemidef := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P)
  have hL2 : L * L = P := CFC.sqrt_mul_sqrt_self P (nonneg_iff_posSemidef.mpr hP)
  have ht := (psd_sandwich hL hQ).trace_nonneg
  rw [trace_mul_cycle, hL2] at ht
  exact (Complex.nonneg_iff.mp ht).1

end MO431996
end
