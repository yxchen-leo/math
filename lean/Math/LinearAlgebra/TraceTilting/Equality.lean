module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.LinearAlgebra.TraceTilting.FractionalPowers

-- Reorganized for Lean 4.35.0. See NOTICE for sources and credits.

@[expose] public section

open Matrix MeasureTheory Set
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder NNReal
noncomputable section
namespace MO431996
variable {n : Type*} [Fintype n]
local notation "M" => Matrix n n ℂ
variable [DecidableEq n]

/-- The noncommutative trace inequality asked in MathOverflow 431996.
The inequality on complex numbers includes equality of the imaginary parts. -/
theorem comparison_iff {A B C : M} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hC : C.PosSemidef) (hAB : A+B=1) {s : ℝ} (hs : 0<s) (hs' : s<1) :
    ((C*A*C) ^ (1+s) * B).trace ≤ ((C*B*C)^s * (C*A*C)).trace ∧
    (((C*A*C) ^ (1+s) * B).trace = ((C*B*C)^s * (C*A*C)).trace ↔
      (C*A*C) * (C*B*C) = 0) := by
  let X := C*A*C
  let Y := C*B*C
  have px : X.PosSemidef := psd_sandwich hC hA
  have py : Y.PosSemidef := psd_sandwich hC hB
  have hx : 0 ≤ X := nonneg_iff_posSemidef.mpr px
  have hy : 0 ≤ Y := nonneg_iff_posSemidef.mpr py
  have hsxy : C*C = X+Y := by
    dsimp only [X,Y]
    rw [← add_mul, ← mul_add, hAB, mul_one]
  have hsI : s ∈ Ioo 0 1 := ⟨hs, hs'⟩
  have kr (t : ℝ) (ht : 0 < t) := kernel_le (X := X) hA hC py hAB rfl hsxy ht
  obtain ⟨h,he⟩ := integrate_eq hx hy hsI (F := trMap X B) (G := trMap X 1)
    (fun t ht => (kr t ht).1)
  rw [trMap_apply, trMap_apply, mul_one, ← pow_plus hx hs, trace_mul_comm X (Y^s)] at h he
  have hx' : (X ^ (1+s)).IsHermitian :=
    (nonneg_iff_posSemidef.mp CFC.rpow_nonneg).isHermitian
  have hy' : (Y ^ s).IsHermitian :=
    (nonneg_iff_posSemidef.mp CFC.rpow_nonneg).isHermitian
  have him := (real_trace hx' hB.isHermitian).trans (real_trace hy' px.isHermitian).symm
  refine ⟨Complex.le_def.mpr ⟨h, him⟩, ?_⟩
  constructor
  · intro heq
    obtain ⟨t,ht,hr⟩ := he (congrArg Complex.re heq).ge
    have hz := (kr t ht).2 hr
    have hz' := congrArg Matrix.conjTranspose hz
    rw [conjTranspose_mul, px.isHermitian.eq, py.isHermitian.eq, conjTranspose_zero] at hz'
    exact hz'
  · intro hz
    have h0 := right_zero py hsI (show X*Y = 0 from hz)
    have hn := psd_product (P := X ^ (1+s)) (nonneg_iff_posSemidef.mp CFC.rpow_nonneg) hB
    exact Complex.ext (le_antisymm h (h0.trans hn)) him

/-- Inequality as posed. -/
theorem mo431996 {A B C : M} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hC : C.PosSemidef) (hAB : A+B=1) {s : ℝ} (hs : 0<s) (hs' : s<1) :
    ((C*A*C) ^ (1+s) * B).trace ≤ ((C*B*C)^s * (C*A*C)).trace := by
  exact (comparison_iff hA hB hC hAB hs hs').1

/-- Equality occurs exactly when the two sandwiched matrices have orthogonal supports. -/
theorem mo431996_equality {A B C : M} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hC : C.PosSemidef) (hAB : A+B=1) {s : ℝ} (hs : 0<s) (hs' : s<1) :
    ((C*A*C) ^ (1+s) * B).trace = ((C*B*C)^s * (C*A*C)).trace ↔
      (C*A*C) * (C*B*C) = 0 :=
  (comparison_iff hA hB hC hAB hs hs').2

end MO431996
end
