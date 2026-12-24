module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.LinearAlgebra.TraceTilting.Bridge

/-!
# The diagonal trace comparison and the spectral form of the commutator

The powers are real functional-calculus powers. All integrals over the
positive ray include an integrability statement.
-/

@[expose] public section
noncomputable section

open Matrix MeasureTheory Set TraceStrong
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace TraceBridge

set_option maxHeartbeats 850000

variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "Mat" => Matrix n n ℂ

/-- Equation (2.2), before trace rearrangement. The strictness conclusion is
phrased as the necessary vanishing of the product. -/
theorem diagonal_trace {A B C : Mat} (ha : A.PosSemidef) (hb : B.PosSemidef)
    (hc : C.PosSemidef) (hab : A+B=1) {t : ℝ} (ht : 0 < t) :
    let X := C*A*C
    let Y := C*B*C
    let R := CFC.sqrt A * C
    let D := R * CFC.sqrt A
    let G := R * (t • (1 : Mat) + X)⁻¹ * Rᴴ
    let T := R * (t • (1 : Mat) + Y)⁻¹ * Rᴴ
    t * T.trace.re ≤ t * G.trace.re + (D*G*D).trace.re ∧
    (t * T.trace.re = t * G.trace.re + (D*G*D).trace.re → X*Y=0) := by
  let X := C*A*C
  let Y := C*B*C
  let L := CFC.sqrt A
  let R := L*C
  let D := R*L
  let G := R * (t • (1 : Mat) + X)⁻¹ * Rᴴ
  let T := R * (t • (1 : Mat) + Y)⁻¹ * Rᴴ
  have hy := sandwich_ps hc hb
  have hl : L.IsHermitian :=
    (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian
  have hd : D.IsHermitian := (sandwich_ps (nonneg_iff_posSemidef.mp
    (CFC.sqrt_nonneg A)) hc).isHermitian
  have hl₂ : L * L = A := CFC.sqrt_mul_sqrt_self A (nonneg_iff_posSemidef.mpr ha)
  have hg : Rᴴ * R = X := by
    dsimp only [R,X]
    rw [conjTranspose_mul, hc.isHermitian.eq, hl.eq, mul_assoc, ← mul_assoc L L,
      hl₂, mul_assoc]
  have hsum : C*C = Rᴴ*R + Y := by
    rw [hg]
    dsimp only [X,Y]
    rw [← add_mul, ← mul_add,hab,mul_one]
  have hw := MO431996.q_shift_def ht hy
  have hT : T.IsHermitian := (hw.posSemidef.inv.mul_mul_conjTranspose_same R).isHermitian
  have h : t*T.trace.re ≤ (t • G + Dᴴ*G*D).trace.re ∧
      ((t • G + Dᴴ*G*D).trace.re ≤ t*T.trace.re → Y*Rᴴ = 0) := by
    refine MO431996.sum_trace hT ?_
    intro e l he hev
    rw [MO431996.q_add, MO431996.q_smul]
    exact MO431996.diag_comparison ht hc hy hl rfl rfl hsum (by rw [hg]) rfl rfl rfl he hev
  rw [hd.eq,trace_add,trace_smul,Complex.add_re,Complex.smul_re,smul_eq_mul] at h
  refine ⟨h.1,fun he => ?_⟩
  have hm := h.2 he.ge
  change X*Y=0
  have hz : Y*X=0 := by rw [← hg, ← mul_assoc, hm, zero_mul]
  simpa only [conjTranspose_mul, (sandwich_ps hc ha).isHermitian.eq, hy.isHermitian.eq,
    conjTranspose_zero, X, Y] using congrArg Matrix.conjTranspose hz

/-- The diagonal sum in (4.5) is exactly the squared Hilbert--Schmidt norm.
This identity does not require X to be invertible. -/
theorem spectral_commutator {X Y : Mat} (hx : X.PosSemidef) (s : ℝ)
    {U : unitaryGroup n ℂ} {a : n → ℝ}
    (hU : (U : Mat)ᴴ * (X + Y) * (U : Mat) = diagonal (fun i => (a i : ℂ))) :
    let W := X^(1+s/2)
    let V := W*Y-Y*W
    let D := W*(X+Y)-(X+Y)*W
    (∑ i, ∑ j, (a i - a j)^2 * Complex.normSq (((U : Mat)ᴴ*W*(U : Mat)) i j)) =
      (Dᴴ*D).trace.re ∧ D = V ∧ (Dᴴ*D).trace.re = (Vᴴ*V).trace.re := by
  let W := X^(1+s/2)
  have hg : W*(X+Y)-(X+Y)*W = W*Y-Y*W := by
    rw [mul_add, add_mul, show W*X = X*W from power_self hx _]
    abel
  refine ⟨?_,hg,congrArg (fun V : Mat => (Vᴴ*V).trace.re) hg⟩
  change rot U (X+Y) = dg a at hU
  change (∑ i, ∑ j, (a i-a j)^2 * en (rot U W i j)) = hsSq (adR W (X+Y) 1)
  rw [← hs_rot U, rot_ad,hU, hs_formula]
  simp_rw [ad_diagonal, pow_one]

/-- The exact sum of squares used for the second comparison in (4.4). -/
theorem exchange_identity {X D : Mat} (hx : X.PosDef) (hd : D.IsHermitian) (s : ℝ)
    {U : unitaryGroup n ℂ} {x : n → ℝ}
    (hu : (U : Mat)ᴴ * X * (U : Mat) = diagonal (fun i => (x i : ℂ))) :
    let W := X^(1+s/2)
    (X^(1+s)*D*X*D).trace.re - (W*D*W*D).trace.re =
      1/2 * ∑ i, ∑ j, x i*x j*(x i^(s/2) - x j^(s/2))^2 *
        Complex.normSq (((U : Mat)ᴴ*D*(U : Mat)) i j) := by
  change rot U X = dg x at hu
  have h := rot_herm U hd
  have hp := pd_values hx hu
  let f := fun i j => x i^(1+s) * x j * en (rot U D i j)
  let g := fun i j => x i^(1+s/2) * x j^(1+s/2) * en (rot U D i j)
  let k := fun i j => x i*x j*(x i^(s/2) - x j^(s/2))^2 * en (rot U D i j)
  have he (i j : n) : k i j = f i j + f j i - 2*g i j := by
    dsimp only [k,f,g]
    rw [en_symm h j i,Real.rpow_add (hp i), Real.rpow_add (hp j),
      Real.rpow_add (hp i), Real.rpow_add (hp j), Real.rpow_one, Real.rpow_one,
      ← pow_split (hp i) s, ← pow_split (hp j) s]
    ring
  change rt (X^(1+s)*D*X*D) - rt (X^(1+s/2)*D*X^(1+s/2)*D) =
    1/2 * ∑ i, ∑ j, k i j
  rw [← rt_rot U, ← rt_rot U (X^(1+s/2)*D*X^(1+s/2)*D)]
  simp only [rot_mul,rot_pow hx.posSemidef hu,hu,dg_sandwich _ _ h]
  change (∑ i, ∑ j, f i j) - ∑ i, ∑ j, g i j = _
  have hc : (∑ i, ∑ j, f j i) = ∑ i, ∑ j, f i j := Finset.sum_comm
  simp_rw [he, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hc]
  ring


end TraceBridge
end
