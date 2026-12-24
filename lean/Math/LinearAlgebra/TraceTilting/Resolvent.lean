module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.LinearAlgebra.TraceTilting.QuadraticForms

-- Reorganized for Lean 4.35.0. See NOTICE for sources and credits.

@[expose] public section

open Matrix MeasureTheory Set
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder NNReal
noncomputable section
namespace MO431996
variable {n : Type*} [Fintype n]
local notation "M" => Matrix n n ℂ
variable [DecidableEq n]

/-- The diagonal comparison in an eigenbasis of R (tI + Y)⁻¹ Rᴴ. -/
lemma diag_comparison {C Y L R D V W G T : M} {t l : ℝ} {e : n → ℂ}
    (ht : 0 < t) (hC : C.PosSemidef) (hY : Y.PosSemidef)
    (hL : L.IsHermitian) (hR : R = L * C) (hD : D = L * C * L)
    (hC2 : C*C = Rᴴ * R + Y)
    (hV : V = t • (1 : M) + Rᴴ * R) (hW : W = t • (1 : M) + Y)
    (hG : G = R * V⁻¹ * Rᴴ) (hT : T = R * W⁻¹ * Rᴴ)
    (he : ip e e = 1) (hev : T *ᵥ e = l • e) :
    t * q T e ≤ t * q G e + q (Dᴴ * G * D) e ∧
    (t * q G e + q (Dᴴ * G * D) e ≤ t * q T e → (Y * Rᴴ) *ᵥ e = 0) := by
  have pv : V.PosDef := hV.symm ▸ q_shift_def ht (posSemidef_conjTranspose_mul_self R)
  have pw : W.PosDef := hW.symm ▸ q_shift_def ht hY
  have pg : G.PosSemidef := hG.symm ▸ pv.posSemidef.inv.mul_mul_conjTranspose_same R
  have hte : q T e = l := by rw [q, hev, ip_smul, he, mul_one]
  rw [q_mul, hte]
  by_cases hl : 0 < l
  · let v := l⁻¹ • (W⁻¹ *ᵥ (Rᴴ *ᵥ e))
    have hr : R *ᵥ v = e := by
      dsimp only [v]
      rw [mulVec_smul, mulVec_mulVec, mulVec_mulVec, ← hT, hev,
        inv_smul_smul₀ hl.ne']
    have hw : W *ᵥ v = l⁻¹ • (Rᴴ *ᵥ e) := by
      dsimp only [v]
      rw [mulVec_smul, mulVec_mulVec, pd_mul_inv pw, one_mulVec]
    have hx : q (Rᴴ * R) v = 1 := by rw [q_star, hr, he]
    have hv : q V v = 1 + t * ip v v := by rw [hV, q_shift, hx, add_comm]
    have heq : t * ip v v + q Y v = l⁻¹ := by
      rw [← q_shift, ← hW, q, hw, ip_smul, ← ip_move, hr, he, mul_one]
    have hc : q (C*C) v = 1 + q Y v := by rw [hC2, q_add, hx]
    have h1 : 1 ≤ q D e * q C v := by
      have h := q_cs hC (L *ᵥ e) v
      rw [ip_move, hL.eq, mulVec_mulVec, ← hR, hr, he, one_pow,
        ← q_mul, hL.eq, ← hD] at h
      exact h
    have h2 : t * q C v ^ 2 ≤ (t * ip v v) * (1 + q Y v) := by
      have h := q_cs (PosSemidef.one (n := n) (R := ℂ)) v (C *ᵥ v)
      rw [one_mulVec, q_one, q_one, ip_move C, hC.isHermitian.eq,
        mulVec_mulVec, ← q, ← q, hc] at h
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left h ht.le
    have hg := energy_cs pv hr e
    rw [he, one_pow, hv, ← hG] at hg
    have hd := energy_cs pv hr (D *ᵥ e)
    rw [hv, ← hG] at hd
    have hn : 0 ≤ ip v v := (Complex.nonneg_iff.mp (dotProduct_star_self_nonneg v)).1
    obtain ⟨hle,hzero⟩ := scalar_bound ht (mul_nonneg ht.le hn) (q_nn hY v) hl heq h1 h2 hg hd
    refine ⟨hle, fun hrev => ?_⟩
    have hz : Y *ᵥ v = 0 := q_zero_vec hY v (hzero hrev)
    have hve : Rᴴ *ᵥ e = l • (t • v) := by
      rw [hW, add_mulVec, smul_mulVec, one_mulVec, hz, add_zero] at hw
      rw [hw, smul_inv_smul₀ hl.ne']
    rw [← mulVec_mulVec, hve, mulVec_smul, mulVec_smul, hz, smul_zero, smul_zero]
  · refine ⟨(mul_nonpos_of_nonneg_of_nonpos ht.le (le_of_not_gt hl)).trans
      (add_nonneg (mul_nonneg ht.le (q_nn pg e)) (q_nn pg _)), fun _ => ?_⟩
    rw [hT, q_congr] at hte
    have hn : Rᴴ *ᵥ e = 0 := by
      by_contra hne
      have hpos : 0 < q W⁻¹ (Rᴴ *ᵥ e) := pw.inv.re_dotProduct_pos hne
      exact hl (hte ▸ hpos)
    rw [← mulVec_mulVec, hn, mulVec_zero]

omit [DecidableEq n] in
/-- Real trace as a sum of real quadratic forms over the columns of a unitary. -/
lemma q_col (H U : M) (j : n) : q H (U.col j) = ((Uᴴ * H * U) j j).re := by
  rw [mul_assoc]
  simp only [q, ip, mul_apply, conjTranspose_apply, mulVec, dotProduct, Matrix.col, Pi.star_apply, transpose_apply]

lemma column_unit (U : Matrix.unitaryGroup n ℂ) (j : n) :
    ip ((U : M).col j) ((U : M).col j) = 1 := by
  have hu : (U : M)ᴴ * (U : M) = 1 := U.property.1
  rw [← q_one, q_col, mul_one, hu, one_apply_eq, Complex.one_re]

lemma sum_diag (H : M) (U : Matrix.unitaryGroup n ℂ) :
    H.trace.re = ∑ i, q H ((U : M).col i) := by
  have hu : (U : M) * (U : M)ᴴ = 1 := U.property.2
  have hs : ((U : M)ᴴ * H * (U : M)).trace = H.trace := by
    rw [trace_mul_cycle, hu, one_mul]
  simp only [q_col]
  conv_lhs => rw [← hs]
  rw [trace, Complex.re_sum]
  rfl

theorem sum_trace {T H Z : M} {t : ℝ} (hT : T.IsHermitian)
    (h : ∀ (e : n → ℂ) (l : ℝ), ip e e = 1 → T *ᵥ e = l • e →
      t * q T e ≤ q H e ∧ (q H e ≤ t * q T e → Z *ᵥ e = 0)) :
    t * T.trace.re ≤ H.trace.re ∧ (H.trace.re ≤ t * T.trace.re → Z = 0) := by
  let U : M := hT.eigenvectorUnitary
  have hu : U * Uᴴ = 1 := hT.eigenvectorUnitary.property.2
  have he (i : n) := h (U.col i) (hT.eigenvalues i)
    (column_unit hT.eigenvectorUnitary i) (hT.mulVec_eigenvectorBasis i)
  have hh : ∀ i ∈ Finset.univ, t * q T (U.col i) ≤ q H (U.col i) :=
    fun i _ => (he i).1
  rw [sum_diag T hT.eigenvectorUnitary, sum_diag H hT.eigenvectorUnitary, Finset.mul_sum]
  have hl := Finset.sum_le_sum hh
  refine ⟨hl, fun hr => ?_⟩
  have hz := (Finset.sum_eq_sum_iff_of_le hh).mp (le_antisymm hl hr)
  have hf : Z * U = 0 := by
    ext i j
    have hc := (he j).2 (hz j (Finset.mem_univ j)).ge
    exact congrFun hc i
  calc
    Z = Z * (U * Uᴴ) := by rw [hu, mul_one]
    _ = 0 := by rw [← mul_assoc, hf, zero_mul]

omit [DecidableEq n] in
lemma cycle_gram (R H : M) : (R * H * Rᴴ).trace = (Rᴴ * R * H).trace :=
  Matrix.trace_mul_cycle _ _ _

omit [DecidableEq n] in
lemma trace_sandwich {R D A G : M} (hD : D * Dᴴ = R * A * Rᴴ) :
    (Dᴴ * G * D).trace = (Rᴴ * G * R * A).trace := by
  calc
    _ = (D * Dᴴ * G).trace := trace_mul_cycle _ _ _
    _ = (R * A * Rᴴ * G).trace := by rw [hD]
    _ = ((R*A) * (Rᴴ * G)).trace := by rw [mul_assoc]
    _ = _ := by rw [trace_mul_comm, mul_assoc (Rᴴ * G)]

lemma rearrange_trace {t : ℝ} {A B X V : M}
    (hAB : A+B = 1) (hv : V = t • (1 : M) + X) (pv : V.PosDef) :
    t * (X * V⁻¹).trace.re + (X * V⁻¹ * X * A).trace.re =
    (X*A).trace.re + t * (X * V⁻¹ * B).trace.re := by
  have h1 : X * V⁻¹ * X = X - t • (X * V⁻¹) := by
    have h2 : X * V⁻¹ * V = X := by
      rw [mul_assoc, nonsing_inv_mul _ (V.isUnit_iff_isUnit_det.mp pv.isUnit), mul_one]
    have h3 : X * V⁻¹ * (t • (1 : M) + X) = X := by rw [← hv, h2]
    rw [mul_add, Matrix.mul_smul, mul_one, add_comm] at h3
    exact eq_sub_of_add_eq h3
  have h2 : (X * V⁻¹ * A).trace.re + (X * V⁻¹ * B).trace.re =
      (X * V⁻¹).trace.re := by
    rw [← Complex.add_re, ← trace_add, ← mul_add, hAB, mul_one]
  rw [h1, sub_mul, Matrix.smul_mul, trace_sub, trace_smul, Complex.sub_re, Complex.smul_re,
    smul_eq_mul, ← h2]
  ring

/-- Trace estimate for the two resolvents, allowing noninvertible inputs. -/
theorem resolvent_trace {A B C X Y : M} {t : ℝ}
    (hA : A.PosSemidef) (hC : C.PosSemidef) (hY : Y.PosSemidef) (hAB : A+B = 1)
    (hX : X = C * A * C) (hsum : C*C = X+Y) (ht : 0 < t) :
    t * (X * (t • (1 : M) + Y)⁻¹).trace.re ≤
      (X * A).trace.re + t * (X * (t • (1 : M) + X)⁻¹ * B).trace.re ∧
    ((X * A).trace.re + t * (X * (t • (1 : M) + X)⁻¹ * B).trace.re ≤
     t * (X * (t • (1 : M) + Y)⁻¹).trace.re → Y * X = 0) := by
  let L := CFC.sqrt A
  let R := L * C
  let D := L * C * L
  let V := t • (1 : M) + X
  let W := t • (1 : M) + Y
  let G := R * V⁻¹ * Rᴴ
  let T := R * W⁻¹ * Rᴴ
  have hL : L.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian
  have hL2 : L * L = A := CFC.sqrt_mul_sqrt_self A (nonneg_iff_posSemidef.mpr hA)
  have hgram : Rᴴ * R = X := by
    dsimp only [R]
    rw [conjTranspose_mul, hC.isHermitian.eq, hL.eq, mul_assoc, ← mul_assoc L L,
      hL2, hX, mul_assoc]
  have hd : D * Dᴴ = R * A * Rᴴ := by
    change (R * L) * (R * L)ᴴ = _
    rw [conjTranspose_mul, hL.eq, mul_assoc, ← mul_assoc L L, hL2]
    simp only [mul_assoc]
  have hv : V.PosDef := q_shift_def ht (hgram ▸ posSemidef_conjTranspose_mul_self R)
  have hw : W.PosDef := q_shift_def ht hY
  have hT : T.IsHermitian := (hw.posSemidef.inv.mul_mul_conjTranspose_same R).isHermitian
  have h : t * T.trace.re ≤ (t • G + Dᴴ * G * D).trace.re ∧
      ((t • G + Dᴴ * G * D).trace.re ≤ t * T.trace.re → Y * Rᴴ = 0) := by
    refine sum_trace hT ?_
    intro e l he hev
    rw [q_add, q_smul]
    exact diag_comparison ht hC hY hL rfl rfl (by rw [hgram, hsum]) (by rw [hgram])
      rfl rfl rfl he hev
  have hprod : Rᴴ * G * R * A = X * V⁻¹ * X * A := by
    dsimp only [G]
    rw [← hgram]
    simp only [mul_assoc]
  have hG : G.trace = (X * V⁻¹).trace := by rw [← hgram]; exact cycle_gram R _
  have hT' : T.trace = (X * W⁻¹).trace := by rw [← hgram]; exact cycle_gram R _
  rw [hT', trace_add, Complex.add_re, trace_smul, Complex.smul_re, smul_eq_mul,
    hG, trace_sandwich hd, hprod, rearrange_trace hAB rfl hv] at h
  refine ⟨h.1, fun he => ?_⟩
  rw [← hgram, ← mul_assoc, h.2 he, zero_mul]

end MO431996
end
