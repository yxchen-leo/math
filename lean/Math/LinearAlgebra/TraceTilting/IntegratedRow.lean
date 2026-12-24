module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.LinearAlgebra.TraceTilting.Weighted

/-!
# A single entry of the integrated cutoff estimate

The powers are real functional-calculus powers. All integrals over the
positive ray include an integrability statement.
-/

@[expose] public section
noncomputable section

open Matrix MeasureTheory Set TraceStrong Filter Topology
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace TraceBridge

set_option maxHeartbeats 850000

variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "Mat" => Matrix n n ℂ

private def scalarPart (s x t : ℝ) := t^(s-1) * (1 - min x t / x)

private lemma pow_integrable {a : ℝ} (ha : 0 < a) (b p : ℝ) :
    IntegrableOn (fun t => t^p) (Ioc a b) := by
  have h : ContinuousOn (fun t => t^p) (Icc a b) := continuousOn_id.rpow_const
    fun _ ht => .inl (ne_of_gt (ha.trans_le ht.1))
  exact h.integrableOn_Icc.mono_set Ioc_subset_Icc_self

private lemma part_integrable {a x : ℝ} (ha : 0 < a) (_hx : 0 < x) (s b : ℝ) :
    IntegrableOn (scalarPart s x) (Ioc a b) := by
  have h : ContinuousOn (scalarPart s x) (Icc a b) := by
    intro t ht
    have ht' := ha.trans_le ht.1
    apply ContinuousAt.continuousWithinAt
    exact (Real.continuousAt_rpow_const t (s-1) (.inl ht'.ne')).mul
      (continuousAt_const.sub ((continuousAt_const.min continuousAt_id).div_const x))
  exact h.integrableOn_Icc.mono_set Ioc_subset_Icc_self

private lemma part_zero {x a : ℝ} (hx : 0 < x) (h : x ≤ a) (s b : ℝ) :
    (∫ t in Ioc a b, scalarPart s x t) = 0 := by
  have he : EqOn (scalarPart s x) (fun _ => 0) (Ioc a b) := by
    intro t ht
    simp only [scalarPart, min_eq_left (h.trans ht.1.le), div_self hx.ne',
      sub_self, mul_zero]
  rw [setIntegral_congr_fun measurableSet_Ioc he, integral_zero]

private lemma scalar_integral {a x b s : ℝ} (ha : 0 < a) (hx : 0 < x)
    (hb : x ≤ b) (hs : 0 < s) :
    (1+s) * (∫ t in Ioc a b, scalarPart s x t) =
      s⁻¹ * (if a < x then x^s - (1+s)*a^s + s*a^(s+1)/x else 0) := by
  by_cases h : a < x
  · have he : EqOn (scalarPart s x) (fun t => t^(s-1) - t^s * x⁻¹) (Ioc a x) := by
      intro t ht
      have ht' := ha.trans ht.1
      simp only [scalarPart,min_eq_right ht.2,Real.rpow_sub_one ht'.ne']
      field_simp
    have hj : Disjoint (Ioc a x) (Ioc x b) :=
      Ioc_disjoint_Ioc.mpr ((min_le_left _ _).trans (le_max_right _ _))
    rw [ite_eq_left h, ← Ioc_union_Ioc_eq_Ioc h.le hb, setIntegral_union hj measurableSet_Ioc
      (part_integrable ha hx s x) (part_integrable hx hx s b), part_zero hx le_rfl,add_zero,
      setIntegral_congr_fun measurableSet_Ioc he,
      integral_sub (pow_integrable ha x _) (Integrable.mul_const (pow_integrable ha x _) _),
      integral_mul_const, ← intervalIntegral.integral_of_le h.le, integral_rpow (.inl (by linarith)),
      ← intervalIntegral.integral_of_le h.le, integral_rpow (.inl (by linarith)),
      sub_add_cancel, Real.rpow_add hx s 1,Real.rpow_one]
    field_simp
    ring
  · rw [ite_eq_right h, part_zero hx (le_of_not_gt h), mul_zero,mul_zero]

private def cutH (K : Mat) (x : n → ℝ) (u : ℝ) (j : n) (t : ℝ) :=
  ((K + u • dg (fun i => min (x i) t / x i))⁻¹ j j - (K + u • (1 : Mat))⁻¹ j j).re / u

private lemma cutH_integrable {K : Mat} (hk : K.PosDef) {x : n → ℝ} (hx : ∀ i, 0 < x i)
    {u : ℝ} (hu : 0 < u) (j : n) (s b : ℝ) :
    IntegrableOn (fun t => t^(s-1)*cutH K x u j t) (Ioc (x j) b) := by
  have he : Continuous (fun t => dg (fun i => min (x i) t / x i)) := by
    refine Continuous.matrix_diagonal (continuous_pi fun i => ?_)
    exact Complex.continuous_ofReal.comp ((continuous_const.min continuous_id).div_const (x i))
  have hh : ContinuousOn (fun t => t^(s-1)*cutH K x u j t) (Icc (x j) b) := by
    intro t ht
    have hp := (hx j).trans_le ht.1
    have hj : ∀ i, 0 < min (x i) t / x i := fun i => div_pos (lt_min (hx i) hp) (hx i)
    have hw : Continuous (fun z => K + u • dg (fun i => min (x i) z / x i)) :=
      continuous_const.add (he.const_smul u)
    have hr := (inv_cont (pd_plus hk hj hu)).comp (x:=t) (f:=fun z =>
      K + u • dg (fun i => min (x i) z / x i)) hw.continuousAt
    have helem := (continuous_id.matrix_elem j j).continuousAt.comp hr
    exact ((Real.continuousAt_rpow_const t (s-1) (.inl hp.ne')).mul
      ((Complex.continuous_re.continuousAt.comp
        (helem.sub continuousAt_const)).div_const u)).continuousWithinAt
  exact hh.integrableOn_Icc.mono_set Ioc_subset_Icc_self

private lemma entry_lower {K : Mat} (hk : K.PosDef) {x : n → ℝ} (hx : ∀ i, 0 < x i)
    {u t : ℝ} (hu : 0 < u) (ht : 0 < t) (j : n) (s : ℝ) :
    let R := (K + u • (1 : Mat))⁻¹
    ∑ i, scalarPart s (x i) t * en (R i j) ≤ t^(s-1) * cutH K x u j t := by
  have he (i : n) : 0 < min (x i) t / x i := div_pos (lt_min (hx i) ht) (hx i)
  have ha := hk.add_posSemidef (PosSemidef.one.smul hu.le)
  have hh := inv_tangent ha (pd_plus hk he hu) j
  have hl : 1 - dg (fun i => min (x i) t / x i) = dg (fun i => 1 - min (x i) t / x i) := by
    rw [← dg_sub (fun _ => 1), dg_const, one_smul]
  rw [add_sub_add_left_eq_sub, ← smul_sub, hl, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.smul_apply,Complex.smul_re,smul_eq_mul,hentry ha.inv.isHermitian] at hh
  rw [mul_comm] at hh
  have he' := (le_div_iff₀ hu).mpr hh
  dsimp only
  rw [cutH, Complex.sub_re]
  apply le_trans _ (mul_le_mul_of_nonneg_left he' (Real.rpow_nonneg ht.le _))
  rw [Finset.mul_sum]
  refine le_of_eq (Finset.sum_congr rfl ?_)
  intro i _
  rw [scalarPart, en_symm ha.inv.isHermitian i j, mul_assoc]

/-- Equation (3.5). The upper endpoint can be any common upper bound. -/
theorem cutoff_row {K : Mat} (hk : K.PosDef) {x : n → ℝ} (hx : ∀ i, 0 < x i)
    {u b s : ℝ} (hu : 0 < u) (hb : ∀ i, x i ≤ b) (hs : 0 < s) (j : n) :
    let R := (K + u • (1 : Mat))⁻¹
    let h := fun t : ℝ =>
      let E := diagonal fun i => ((min (x i) t / x i : ℝ) : ℂ)
      ((K + u • E)⁻¹ j j - R j j).re / u
    IntegrableOn (fun t => t^(s-1)*h t) (Ioc (x j) b) ∧
    s⁻¹ * (∑ i, Complex.normSq (R i j) * (if x j < x i then
      (x i)^s - (1+s)*(x j)^s + s*(x j)^(s+1)/x i else 0)) ≤
        (1+s) * ∫ t in Ioc (x j) b, t^(s-1)*h t := by
  let R := (K + u • (1 : Mat))⁻¹
  let f := fun i t => scalarPart s (x i) t * en (R i j)
  have hh := cutH_integrable hk hx hu j s b
  have hf (i : n) (_ : i ∈ Finset.univ) : IntegrableOn (f i) (Ioc (x j) b) :=
    Integrable.mul_const (part_integrable (hx j) (hx i) s b) _
  have hle := setIntegral_mono_on (integrable_finsetSum Finset.univ hf) hh measurableSet_Ioc
    (fun _ ht => entry_lower hk hx hu ((hx j).trans ht.1) j s)
  refine ⟨hh, le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 1+s))⟩
  rw [integral_finsetSum _ hf, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  change s⁻¹ * (en (R i j) * _) =
    (1+s) * (∫ t in Ioc (x j) b, scalarPart s (x i) t * en (R i j))
  rw [integral_mul_const,← mul_assoc (1+s), scalar_integral (hx j) (hx i) (hb i) hs]
  ring


end TraceBridge
end
