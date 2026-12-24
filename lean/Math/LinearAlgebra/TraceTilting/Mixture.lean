module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.LinearAlgebra.TraceTilting.Weighted

/-!
# The two mixture inequalities with the original variable

The powers are real functional-calculus powers. All integrals over the
positive ray include an integrability statement.
-/

@[expose] public section
noncomputable section

open Matrix MeasureTheory Set TraceStrong
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace TraceBridge

variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "Mat" => Matrix n n ℂ

private lemma invert_mass {f : ℝ → ℝ} {m : ℝ} (hf : Mass f m) :
    Mass (fun r : ℝ => (r^2)⁻¹ * f r⁻¹) m := by
  have hd : ∀ x ∈ Ioi (0:ℝ),
      HasDerivWithinAt (fun y : ℝ => y⁻¹) (-(x^2)⁻¹) (Ioi 0) x :=
    fun x hx => (hasDerivAt_inv (mem_Ioi.mp hx).ne').hasDerivWithinAt
  have hi : InjOn (fun x : ℝ => x⁻¹) (Ioi 0) :=
    fun _ _ _ _ he => inv_injective he
  have he : (fun x : ℝ => x⁻¹) '' Ioi (0:ℝ) = Ioi 0 := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact inv_pos.mpr (mem_Ioi.mp hy)
    · intro hx
      exact ⟨x⁻¹, inv_pos.mpr (mem_Ioi.mp hx),inv_inv x⟩
  have hi₁ := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hd hi f
  have hi₂ := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd hi f
  have hm (x : ℝ) : |(x^2)⁻¹| = (x^2)⁻¹ := abs_of_nonneg (inv_nonneg.mpr (sq_nonneg x))
  simp only [he, abs_neg, hm,
    smul_eq_mul] at hi₁ hi₂
  exact ⟨hi₁.mp hf.1, hi₂.symm.trans hf.2⟩

private def traceH (X Y : Mat) (s r : ℝ) : ℝ :=
  logForm (X + r • Y) (X^(1+s/2))

private lemma change_parameter {X Y : Mat} (hx : X.PosDef) (hy : Y.PosSemidef)
    {s : ℝ} (hs : s ∈ Ioo 0 1) :
    Mass (fun r : ℝ => r^(-1-s) * (traceH X Y s 0 - traceH X Y s r))
      (∫ t in Ioi 0, deficit s X Y (X^(1+s/2)) t) := by
  refine (invert_mass (Mass.eval (deficit_integrable hx hy hs))).cong ?_ rfl
  intro r hr
  have hh := log_scale (hx.add_posSemidef (hy.smul hr.le))
    (pow_ps X (1+s/2)).isHermitian (inv_pos.mpr hr)
  rw [smul_add, inv_smul_smul₀ hr.ne', add_comm] at hh
  have hp : (r^2)⁻¹ * (r⁻¹)^(s-1) = r^(-1-s) := by
    rw [← Real.rpow_two r, ← Real.rpow_neg hr.le, ← Real.rpow_neg_eq_inv_rpow,
      ← Real.rpow_add hr, show -(2:ℝ) + -(s-1) = -1-s by ring]
  rw [deficit, hh, ← mul_assoc, hp, traceH, zero_smul, add_zero, traceH]

private lemma constant_power {v : ℝ} (hv : 0 < v) (p : ℝ) :
    (v • (1 : Mat))^p = v^p • (1 : Mat) := by
  let U : unitaryGroup n ℂ := 1
  have he : rot U (v • (1 : Mat)) = dg (fun _ => v) := by
    rw [rot_smul,rot_one,dg_const]
  apply rot_inj U
  rw [rot_pow (PosSemidef.one.smul hv.le) he, rot_smul,rot_one,dg_const]

private lemma majorize {X Y : Mat} (hx : X.PosDef) (hy : Y.PosSemidef)
    {s : ℝ} (hs : s ∈ Ioo 0 1) :
    (∫ t in Ioi 0, deficit s X Y (X^(1+s/2)) t) ≤ betaC s * rt (X * Y^s) := by
  have hg := gap_product hx hy hs
  have hh := major_mass hy X hs
  rw [← hg.2, ← hh.2, quadrant, integral_prod_symm _ hg.1]
  exact setIntegral_mono_on hg.1.integral_prod_right hh.1 measurableSet_Ioi
    (fun _ hv => (gap_slice hx hy hs hv).2)

/-- Equations (4.6) and (4.7), in the paper's parameter r with its actual
weight r^(-1-s). Both integrals are finite, including when Y is singular. -/
theorem mixture_bounds {X Y : Mat} (hx : X.PosDef) (hy : Y.PosSemidef)
    {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
    let β := ∫ t in Ioi (0:ℝ), t^(s-1)/(t+1)
    let W := X^(1+s/2)
    let h := fun r : ℝ => ∫ t in Ioi (0:ℝ),
      let R := (X + r • Y + t • (1 : Mat))⁻¹
      (W * R * W * R).trace.re
    let f := fun r : ℝ => r^(-1-s) * (h 0 - h r)
    let g := fun v : ℝ =>
      (X * (v^(s-1) • (1 : Mat) - (Y+v • (1 : Mat))^(s-1))).trace.re
    0 < β ∧ h 0 = (X^(1+s)).trace.re ∧
    IntegrableOn f (Ioi 0) ∧ IntegrableOn g (Ioi 0) ∧
    h 0 - h 1 ≤ (s^s*(1-s)^(1-s))*β⁻¹ * (∫ r in Ioi (0:ℝ), f r) ∧
    β⁻¹ * (∫ r in Ioi (0:ℝ), f r) ≤ s * (∫ v in Ioi (0:ℝ), g v) ∧
    s * (∫ v in Ioi (0:ℝ), g v) = (X * Y^s).trace.re := by
  have h : s ∈ Ioo (0:ℝ) 1 := ⟨hs,hs'⟩
  let f := fun r : ℝ => r^(-1-s) * (traceH X Y s 0 - traceH X Y s r)
  let g := fun v : ℝ => rt (X * (v^(s-1) • (1 : Mat) - (Y+v • (1 : Mat))^(s-1)))
  let m := ∫ t in Ioi 0, deficit s X Y (X^(1+s/2)) t
  have hf : Mass f m := change_parameter hx hy h
  have hb := beta_pos h
  have hg : Mass g (s⁻¹ * rt (X * Y^s)) := by
    refine ((major_mass hy X h).mul ((s * betaC s)⁻¹)).cong ?_ ?_
    · intro v hv
      rw [major, inv_mul_cancel_left₀ (mul_pos hs hb).ne', constant_power hv, shift]
      dsimp only [g]
      rw [mul_sub, rt_sub]
    · field_simp
  have hz : traceH X Y s 0 = rt (X^(1+s)) := by
    rw [traceH, zero_smul, add_zero, log_X hx]
  have ho : traceH X Y s 1 = logForm (X+Y) (X^(1+s/2)) := by
    rw [traceH, one_smul]
  dsimp only
  rw [(beta_eq h).2]
  refine ⟨hb,hz,hf.1,hg.1,?_,?_,?_⟩
  · change traceH X Y s 0 - traceH X Y s 1 ≤
      kappa s * (betaC s)⁻¹ * (∫ r in Ioi (0:ℝ), f r)
    rw [hz, ho, hf.2, mul_comm (kappa s), mul_assoc, le_inv_mul_iff₀ hb]
    exact log_mixture hx hy h
  · change (betaC s)⁻¹ * (∫ r in Ioi (0:ℝ), f r) ≤ s * (∫ v in Ioi (0:ℝ), g v)
    rw [hf.2,hg.2,mul_inv_cancel_left₀ hs.ne',inv_mul_le_iff₀ hb]
    exact majorize hx hy h
  · change s * (∫ v in Ioi (0:ℝ), g v) = _
    rw [hg.2, mul_inv_cancel_left₀ hs.ne']
    rfl


end TraceBridge
end
