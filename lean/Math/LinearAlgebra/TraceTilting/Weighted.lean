module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.LinearAlgebra.TraceTilting.Strong.Equality

/-!
# The weighted integral in Lemma 3.1

The cutoff argument bounds a trace with inverse pencil P + u X.
Congruence by the square root of X changes that pencil to K + u I.
Cyclicity of the trace then gives the integral in the paper.
-/

@[expose] public section
noncomputable section

open Matrix MeasureTheory Set TraceStrong
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace TraceBridge

variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "Mat" => Matrix n n ℂ

private lemma pencil_change {X P : Mat} (hx : X.PosDef) (hp : P.PosDef)
    {u : ℝ} (hu : 0 < u) (s : ℝ) :
    let K := X ^ (-(1:ℝ)/2) * P * X ^ (-(1:ℝ)/2)
    let Z := X ^ (s/2)
    weight s X P u = u^s * kernel Z (K + u • (1 : Mat))⁻¹ := by
  let D := X ^ (-(1:ℝ)/2)
  let H := X ^ ((1:ℝ)/2)
  let Z := X ^ (s/2)
  let B := P + u • X
  have h0 := nonneg_iff_posSemidef.mpr hx.posSemidef
  have hdh : D * H = 1 := by
    dsimp [D,H]
    rw [← CFC.rpow_add hx.isUnit, show -(1:ℝ)/2+1/2 = 0 by norm_num, CFC.rpow_zero X h0]
  have hhd : H * D = 1 := mul_eq_one_comm.mp hdh
  have hxh : H * H = X := by
    dsimp [H]
    rw [← CFC.rpow_add hx.isUnit, show (1:ℝ)/2+1/2 = 1 by norm_num, CFC.rpow_one X h0]
  have hdx : D * X * D = 1 := by rw [← hxh, ← mul_assoc D H H, hdh, one_mul, hhd]
  have he : D * B * D = D * P * D + u • (1 : Mat) := by
    rw [show B = P + u • X from rfl, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, hdx]
  have hB : B.PosDef := hp.add_posSemidef (hx.posSemidef.smul hu.le)
  have hi : (D * P * D + u • (1 : Mat))⁻¹ = H * B⁻¹ * H := by
    rw [← he]
    apply Matrix.inv_eq_right_inv
    rw [← mul_assoc, ← mul_assoc, mul_assoc (D * B) D H, hdh, mul_one,
      mul_assoc D B B⁻¹, pd_right hB, mul_one, hdh]
  have hz : H * Z * H = X ^ (1+s/2) := by
    dsimp [H,Z]
    rw [← CFC.rpow_add hx.isUnit, ← CFC.rpow_add hx.isUnit,
      show (1:ℝ)/2+s/2+1/2 = 1+s/2 by ring]
  change u^s * kernel (X ^ (1+s/2)) B⁻¹ =
    u^s * kernel Z (D * P * D + u • (1 : Mat))⁻¹
  rw [hi, ← hz, kernel, kernel]
  congr 1
  simp only [← mul_assoc]
  rw [rt_mul _ H]
  simp only [← mul_assoc]

/-- Lemma 3.1, with the exact resolvent, normalization and integration domain. -/
theorem weighted_integral {X P : Mat} (hx : X.PosDef) (hp : P.PosDef)
    {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
    let K := X ^ (-(1:ℝ)/2) * P * X ^ (-(1:ℝ)/2)
    let Z := X ^ (s/2)
    let g := fun u : ℝ =>
      let R := (K + u • (1 : Mat))⁻¹
      u^s * (Z * R * Z * R).trace.re
    let β := ∫ u in Ioi (0:ℝ), u^(s-1)/(u+1)
    0 < β ∧ IntegrableOn g (Ioi 0) ∧
      s * (X * P^(s-1)).trace.re ≤ β⁻¹ * ∫ u in Ioi (0:ℝ), g u := by
  have h : s ∈ Ioo (0:ℝ) 1 := ⟨hs,hs'⟩
  obtain ⟨w, hw, hle, _⟩ := weighted hx hp h
  let K := X ^ (-(1:ℝ)/2) * P * X ^ (-(1:ℝ)/2)
  let Z := X ^ (s/2)
  let g := fun u : ℝ => u^s * kernel Z (K + u • (1 : Mat))⁻¹
  have hg : Mass g w := hw.cong (fun u hu => pencil_change hx hp hu s) rfl
  have hb := beta_pos h
  change 0 < (∫ u in Ioi (0:ℝ), u^(s-1)/(u+1)) ∧ IntegrableOn g (Ioi 0) ∧
    s * rt (X * P^(s-1)) ≤ (∫ u in Ioi (0:ℝ), u^(s-1)/(u+1))⁻¹ * ∫ u in Ioi (0:ℝ), g u
  rw [(beta_eq h).2, hg.2]
  refine ⟨hb, hg.1, ?_⟩
  rw [le_inv_mul_iff₀ hb, ← mul_assoc, mul_comm (betaC s)]
  exact hle

end TraceBridge
end
