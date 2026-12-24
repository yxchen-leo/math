module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.LinearAlgebra.TraceTilting.Strong.Equality
public import Mathlib.Tactic.FinCases

/-!
# Two rank-one matrices

The parameters p and q are real. All scalar powers below are real
spectral powers, including those of the singular rank-one matrices.
-/

@[expose] public section
noncomputable section

open Matrix TraceStrong
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace TraceExamples

local notation "Mat" => Matrix (Fin 2) (Fin 2) ℂ

private lemma scaled_power {X : Mat} {r : ℝ} (hx : X.PosSemidef) (hr : 0 < r)
    (h : X * X = r • X) {z : ℝ} (hz : 0 < z) : X ^ z = r^(z-1) • X := by
  obtain ⟨U,x,hu,_⟩ := resolve hx.isHermitian
  have he := congrArg (rot U) h
  rw [rot_mul, rot_smul, hu, dg_mul, dg_smul] at he
  apply rot_inj U
  rw [rot_pow hx hu, rot_smul, hu, dg_smul]
  congr 1
  funext i
  have hh := congrArg (fun A : Mat => (A i i).re) he
  simp [dg] at hh
  by_cases h0 : x i = 0
  · simp [h0, Real.zero_rpow hz.ne']
  have h1 := hh.resolve_right h0
  rw [h1, Real.rpow_sub_one hr.ne', div_mul_cancel₀ _ hr.ne']

private lemma symmetric_norm (r d : ℝ) (hr : 0 ≤ r) (hd : 0 ≤ d) :
    ‖(!![(r:ℂ), (d:ℂ); d, r] : Mat)‖ = r + d := by
  let E : Mat := !![0,1;1,0]
  let J : Mat := !![1,1;1,1]
  have he : Eᴴ * E = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [E, Matrix.mul_apply, Fin.sum_univ_two]
  have hn : ‖E‖ = 1 := by
    have h := Matrix.l2_opNorm_conjTranspose_mul_self E
    rw [he, norm_one] at h
    nlinarith [norm_nonneg E]
  have hj : 0 < ‖J‖ := by
    apply norm_pos_iff.mpr
    intro h
    have := congrArg (fun A : Mat => A 0 0) h
    simp [J] at this
  have heJ : E * J = J := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [E,J,Matrix.mul_apply,Fin.sum_univ_two]
  have hs : (!![(r:ℂ), (d:ℂ); d, r] : Mat) = r • (1 : Mat) + d • E := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [E,Complex.real_smul]
  rw [hs]
  apply le_antisymm
  · refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, hn, norm_one, Real.norm_of_nonneg hr,
      Real.norm_of_nonneg hd, mul_one, mul_one]
  · apply le_of_mul_le_mul_right _ hj
    have h := norm_mul_le (r • (1 : Mat) + d • E) J
    rw [add_mul, Matrix.smul_mul, one_mul, Matrix.smul_mul, heJ, ← add_smul,
      norm_smul, Real.norm_of_nonneg (add_nonneg hr hd)] at h
    exact h

private lemma symmetric_psd (p q : ℝ) (hq : 0 ≤ q) (hle : q ≤ p) :
    (!![(p:ℂ),(q:ℂ);q,p] : Mat).PosSemidef := by
  let v : Fin 2 → ℂ := fun _ => 1
  have e : (!![(p:ℂ),(q:ℂ);q,p] : Mat) =
      (p-q) • (1 : Mat) + q • vecMulVec v (star v) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [v,vecMulVec,Complex.real_smul]
  rw [e]
  exact (PosSemidef.one.smul (sub_nonneg.mpr hle)).add
    ((posSemidef_vecMulVec_self_star v).smul hq)

/-- Matrix identities underlying the rank-one example of Section 5. -/
theorem matrix_example (p q : ℝ) (hp : 0 < p) (hq : 0 ≤ q) (hle : q ≤ p) :
    let A : Matrix (Fin 2) (Fin 2) ℂ := !![1,0;0,0]
    let B := 1 - A
    let C := !![(p:ℂ),(q:ℂ);q,p]
    let X := C * A * C
    let Y := C * B * C
    let r := p^2 + q^2
    let d := 2*p*q
    let D := X * Y - Y * X
    A.PosSemidef ∧ B.PosSemidef ∧ C.PosSemidef ∧
    ‖X + Y‖ = r + d ∧
    (X * B).trace = (q:ℂ)^2 ∧ (X * Y).trace = (d:ℂ)^2 ∧
    (Dᴴ * D).trace.re = 2*d^2*(r^2-d^2) ∧
    (∀ z : ℝ, 0 < z → X^z = r^(z-1) • X ∧ Y^z = r^(z-1) • Y) ∧
    (X * Y = 0 ↔ q = 0) ∧ (X = Y ↔ q = p) ∧
    X = vecMulVec (fun i => C i 0) (star (fun i => C i 0)) ∧
    Y = vecMulVec (fun i => C i 1) (star (fun i => C i 1)) ∧
    (0 < q → q < p → 0 < (Dᴴ * D).trace.re) := by
  let A : Mat := !![1,0;0,0]
  let B := 1 - A
  let C : Mat := !![(p:ℂ),(q:ℂ);q,p]
  let X := C * A * C
  let Y := C * B * C
  let r := p^2 + q^2
  let d := 2*p*q
  have hr : 0 < r := by dsimp [r]; positivity
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hb0 : B = !![0,0;0,1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [B,A]
  have ha : A.PosSemidef := by
    have e : A = diagonal ![(1:ℂ),0] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [A]
    rw [e]
    apply PosSemidef.diagonal
    intro i
    fin_cases i <;> simp
  have hb : B.PosSemidef := by
    have e : B = diagonal ![(0:ℂ),1] := by
      rw [hb0]
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    rw [e]
    apply PosSemidef.diagonal
    intro i
    fin_cases i <;> simp
  have hc : C.PosSemidef := symmetric_psd p q hq hle
  have hx : X = !![(p:ℂ)^2, (p:ℂ)*q; (p:ℂ)*q, (q:ℂ)^2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [X,A,C,pow_two,mul_comm]
  have hy : Y = !![(q:ℂ)^2, (p:ℂ)*q; (p:ℂ)*q, (p:ℂ)^2] := by
    dsimp only [Y]
    rw [hb0]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [C,Matrix.mul_apply,Fin.sum_univ_two,pow_two,mul_comm]
  have hxy : (X*Y).trace = (d:ℂ)^2 := by
    rw [hx, hy]
    simp [trace, Fin.sum_univ_two, d]
    ring
  have hD : ((X*Y-Y*X)ᴴ * (X*Y-Y*X)).trace.re = 2*d^2*(r^2-d^2) := by
    let c := d*(p^2-q^2)
    have e : X*Y-Y*X = !![(0:ℂ),c;-(c:ℂ),0] := by
      rw [hx,hy]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [c,d] <;> ring
    rw [e]
    simp [trace,Fin.sum_univ_two,Matrix.mul_apply]
    dsimp [c,r,d]
    ring
  refine ⟨ha,hb,hc,?_,?_,hxy,hD,?_,?_,?_,?_,?_,?_⟩
  · change ‖X+Y‖ = r+d
    have e : X + Y = !![(r:ℂ),(d:ℂ);d,r] := by
      rw [hx,hy]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [r,d] <;> ring
    rw [e, symmetric_norm r d hr.le hd]
  · change (X*B).trace = (q:ℂ)^2
    rw [hx,hb0]
    simp [trace,Fin.sum_univ_two]
  · intro z hz
    have hxx : X*X = r • X := by
      rw [hx]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply,Fin.sum_univ_two,Complex.real_smul,r] <;> ring
    have hyy : Y*Y = r • Y := by
      rw [hy]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply,Fin.sum_univ_two,Complex.real_smul,r] <;> ring
    exact ⟨scaled_power (sandwich_ps hc ha) hr hxx hz,
      scaled_power (sandwich_ps hc hb) hr hyy hz⟩
  · change X*Y = 0 ↔ q = 0
    constructor
    · intro e
      rw [e,trace_zero] at hxy
      have e0 : (d:ℂ) = 0 := sq_eq_zero_iff.mp hxy.symm
      simpa [d,hp.ne'] using e0
    · intro e
      rw [hx,hy,e]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two]
  · change X = Y ↔ q = p
    rw [hx,hy]
    constructor
    · intro e
      have hh := congrArg (fun A : Mat => (A 0 0).re) e
      simp [pow_two] at hh
      nlinarith
    · rintro rfl
      rfl

  · change X = vecMulVec (fun i => C i 0) (star (fun i => C i 0))
    rw [hx]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [C,vecMulVec,pow_two,mul_comm]
  · change Y = vecMulVec (fun i => C i 1) (star (fun i => C i 1))
    rw [hy]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [C,vecMulVec,pow_two,mul_comm]
  · intro hq0 hlt
    change 0 < ((X*Y-Y*X)ᴴ * (X*Y-Y*X)).trace.re
    rw [hD]
    have hd0 : 0 < d := by dsimp [d]; positivity
    have hdr : d < r := by
      dsimp [d,r]
      nlinarith [sq_pos_of_pos (sub_pos.mpr hlt)]
    have hpos : 0 < r^2-d^2 := sub_pos.mpr (by gcongr)
    positivity

/-- Multiplying the two sides of (1.1) by the square root of r gives
the two rational expressions of Section 5 for every real p and q in range. -/
theorem matrix_reduction (p q : ℝ) (hp : 0 < p) (hq : 0 ≤ q) (hle : q ≤ p) :
    let A : Matrix (Fin 2) (Fin 2) ℂ := !![1,0;0,0]
    let B := 1 - A
    let C := !![(p:ℂ),(q:ℂ);q,p]
    let X := C * A * C
    let Y := C * B * C
    let s := (1:ℝ)/2
    let W := X^(1+s/2)
    let D := W * Y - Y * W
    let r := p^2 + q^2
    let d := 2*p*q
    let M := r + d
    Real.sqrt r * ((X^(1+s)*B).trace.re + (Dᴴ * D).trace.re / (24*M^3)) =
        r*q^2 + r*d^2*(r^2-d^2)/(12*M^3) ∧
    Real.sqrt r * ((s^s * (1-s)^(1-s)) * (X * Y^s).trace.re) = d^2/2 := by
  intro A B C X Y s W D r d M
  obtain ⟨_,_,_,_,hxb,hxy,hd,hw,_⟩ := matrix_example p q hp hq hle
  change (X*B).trace = (q:ℂ)^2 at hxb
  change (X*Y).trace = (d:ℂ)^2 at hxy
  change ((X*Y-Y*X)ᴴ * (X*Y-Y*X)).trace.re = 2*d^2*(r^2-d^2) at hd
  change ∀ z : ℝ, 0 < z → X^z = r^(z-1) • X ∧ Y^z = r^(z-1) • Y at hw
  have hr : 0 < r := by dsimp [r]; positivity
  have hs : 0 < s := by dsimp [s]; norm_num
  have hw' : W = r^(s/2) • X := by
    simpa only [add_sub_cancel_left] using (hw (1+s/2) (by positivity)).1
  have hD : D = r^(s/2) • (X*Y-Y*X) := by
    dsimp only [D]
    rw [hw', Matrix.smul_mul, Matrix.mul_smul, smul_sub]
  have he1 : r^s * r^s = r := by
    rw [← Real.rpow_add hr, show s+s = 1 by norm_num [s], Real.rpow_one]
  have he2 : r^(s/2) * r^(s/2) = r^s := by
    rw [← Real.rpow_add hr, add_halves]
  have he3 : r^s * r^(s-1) = 1 := by
    rw [← Real.rpow_add hr, show s+(s-1) = 0 by norm_num [s], Real.rpow_zero]
  have hk : s^s * (1-s)^(1-s) = 1/2 := by
    rw [show 1-s=s by norm_num [s], ← Real.rpow_add hs, show s+s = 1 by norm_num [s],
      Real.rpow_one]
  rw [Real.sqrt_eq_rpow]
  constructor
  · rw [(hw (1+s) (by positivity)).1, add_sub_cancel_left, Matrix.smul_mul, trace_smul,
      hxb, Complex.smul_re, smul_eq_mul, ← Complex.ofReal_pow, Complex.ofReal_re,
      hD, conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      he2, trace_smul, Complex.smul_re, smul_eq_mul, hd]
    change r^s * (r^s * q^2 + r^s * (2*d^2*(r^2-d^2)) / (24*M^3)) = _
    rw [mul_add, ← mul_assoc, he1, ← mul_div_assoc, ← mul_assoc, he1]
    have hM : 0 < M := by dsimp [M,d]; positivity
    field_simp
    ring
  · rw [hk, (hw s hs).2, Matrix.mul_smul, trace_smul, hxy, Complex.smul_re, smul_eq_mul,
      ← Complex.ofReal_pow, Complex.ofReal_re]
    change r^s * (1/2 * (r^(s-1) * d^2)) = _
    rw [mul_left_comm, ← mul_assoc (r^s), he3]
    ring

end TraceExamples
end
