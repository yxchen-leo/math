module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.LinearAlgebra.TraceTilting.Equality
public import Math.LinearAlgebra.TraceTilting.Strong.Equality

/-!
# Passing from the intermediate comparisons to the original problem

The first theorem undoes the rearrangement by the trace of X in the direct
resolvent proof. The last theorem gives the inequality from the sharp bound,
using only positivity of the correction term and the coefficient estimate.
-/

@[expose] public section

open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder NNReal
noncomputable section
namespace TraceBridge
variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "Mat" => Matrix n n ℂ

private lemma factor {X : Mat} (hx : X.PosSemidef) {t : ℝ} (ht : 0 < t) :
    X * (t • (1 : Mat) + X)⁻¹ = 1 - t • (t • (1 : Mat) + X)⁻¹ := by
  apply eq_sub_iff_add_eq.mpr
  rw [add_comm]
  simpa only [add_mul, Matrix.smul_mul, one_mul] using
    MO431996.pd_mul_inv (MO431996.q_shift_def ht hx)

/-- Proposition 2.1 in the order used in the paper. -/
theorem resolvent {A B C : Mat} (ha : A.PosSemidef) (hb : B.PosSemidef)
    (hc : C.PosSemidef) (hab : A+B=1) {t : ℝ} (ht : 0 < t) :
    let X := C*A*C
    let Y := C*B*C
    let L := (X^2 * (t • (1 : Mat) + X)⁻¹ * B).trace.re
    let R := (X * Y * (t • (1 : Mat) + Y)⁻¹).trace.re
    L ≤ R ∧ (L = R → X * Y = 0) := by
  let X := C*A*C
  let Y := C*B*C
  have hx : X.PosSemidef := MO431996.psd_sandwich hc ha
  have hy : Y.PosSemidef := MO431996.psd_sandwich hc hb
  have hsum : C*C = X+Y := by
    dsimp only [X, Y]
    rw [← add_mul, ← mul_add, hab, mul_one]
  have h := MO431996.resolvent_trace (X := X) ha hc hy hab rfl hsum ht
  have htr : (X*A).trace.re + (X*B).trace.re = X.trace.re := by
    rw [← Complex.add_re, ← trace_add, ← mul_add, hab, mul_one]
  have here :
      (X^2 * (t • (1 : Mat) + X)⁻¹ * B).trace.re =
      (X*B).trace.re - t * (X * (t • (1 : Mat) + X)⁻¹ * B).trace.re := by
    rw [sq, mul_assoc X X]
    nth_rw 1 [factor hx ht]
    rw [mul_sub, mul_one, sub_mul,
      Matrix.mul_smul, Matrix.smul_mul, trace_sub, trace_smul, Complex.sub_re,
      Complex.smul_re, smul_eq_mul]
  have there :
      (X * Y * (t • (1 : Mat) + Y)⁻¹).trace.re =
      X.trace.re - t * (X * (t • (1 : Mat) + Y)⁻¹).trace.re := by
    rw [mul_assoc X Y, factor hy ht, mul_sub, mul_one, Matrix.mul_smul,
      trace_sub, trace_smul, Complex.sub_re, Complex.smul_re, smul_eq_mul]
  dsimp only
  refine ⟨?_, ?_⟩
  · change (X^2 * (t • (1 : Mat) + X)⁻¹ * B).trace.re ≤
      (X * Y * (t • (1 : Mat) + Y)⁻¹).trace.re
    linarith only [here, there, htr, h.1]
  · intro he
    change (X^2 * (t • (1 : Mat) + X)⁻¹ * B).trace.re =
      (X * Y * (t • (1 : Mat) + Y)⁻¹).trace.re at he
    have hz := congrArg Matrix.conjTranspose (h.2 (by linarith only [he, here, there, htr]))
    rw [conjTranspose_mul, hy.isHermitian.eq, hx.isHermitian.eq, conjTranspose_zero] at hz
    exact hz

/-- Theorem 1.2 also gives the inequality of Theorem 1.1. -/
theorem from_sharp {A B C : Mat} (ha : A.PosSemidef) (hb : B.PosSemidef)
    (hc : C.PosSemidef) (hab : A+B=1) {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
    ((C*A*C) ^ (1+s) * B).trace ≤ ((C*B*C)^s * (C*A*C)).trace := by
  let X := C*A*C
  let Y := C*B*C
  let M := ‖C*C‖ + 1
  have hm : 0 < M := by dsimp [M]; positivity
  have hM : ‖C*C‖ ≤ M := le_add_of_nonneg_right zero_le_one
  have h := (TraceStrong.theorem12 ha hb hc hab ⟨hs,hs'⟩ hm hM).1
  have hxy : 0 ≤ (X * Y^s).trace.re :=
    MO431996.psd_product (MO431996.psd_sandwich hc ha)
      (nonneg_iff_posSemidef.mp CFC.rpow_nonneg)
  have hk : (s^s * (1-s)^(1-s)) ≤ 1 := by
    have hp := sub_pos.mpr hs'
    exact (mul_le_of_le_one_left (Real.rpow_nonneg hp.le _)
      (Real.rpow_le_one hs.le hs'.le hs.le)).trans
        (Real.rpow_le_one hp.le (by linarith) hp.le)
  let W := X ^ (1+s/2)
  let D := W * Y - Y * W
  have hd : 0 ≤ (Dᴴ * D).trace.re / (24*M^3) := by
    exact div_nonneg (Complex.nonneg_iff.mp
      (posSemidef_conjTranspose_mul_self D).trace_nonneg).1 (by positivity)
  change (X ^ (1+s) * B).trace.re + (Dᴴ * D).trace.re / (24*M^3) ≤
      (s^s * (1-s)^(1-s)) * (X * Y^s).trace.re at h
  change (X ^ (1+s) * B).trace ≤ (Y^s * X).trace
  rw [trace_mul_comm (Y^s) X]
  have hx := MO431996.psd_sandwich hc ha
  refine Complex.le_def.mpr ⟨?_, ?_⟩
  · exact (le_add_of_nonneg_right hd).trans (h.trans (mul_le_of_le_one_left hxy hk))
  · exact (MO431996.real_trace (nonneg_iff_posSemidef.mp CFC.rpow_nonneg).isHermitian
      hb.isHermitian).trans
      (MO431996.real_trace hx.isHermitian
        (nonneg_iff_posSemidef.mp CFC.rpow_nonneg).isHermitian).symm

end TraceBridge
end
