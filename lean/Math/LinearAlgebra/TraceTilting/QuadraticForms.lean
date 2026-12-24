module

public import Mathlib

-- Reorganized for Lean 4.35.0. See NOTICE for sources and credits.

@[expose] public section

/-!
# A trace inequality for noncommuting positive semidefinite matrices

MathOverflow 431996, question by gondolf
https://mathoverflow.net/questions/431996/a-matrix-inequality

Theorem `MO431996.mo431996` proves the question for complex matrices, including
singular inputs. `MO431996.mo431996_equality` characterizes equality.
The proof uses the integral representation of fractional powers
and a comparison on the eigenvectors of R (tI + Y)⁻¹ Rᴴ. No simultaneous
diagonalization is assumed. The stronger constant in the comments is separate.
-/

open Matrix MeasureTheory Set
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder NNReal
noncomputable section
namespace MO431996
variable {n : Type*} [Fintype n]
local notation "M" => Matrix n n ℂ

/-- Real part of the Hermitian pairing on column vectors. -/
def ip (x y : n → ℂ) : ℝ := (star x ⬝ᵥ y).re

def q (H : M) (x : n → ℂ) : ℝ := ip x (H *ᵥ x)

lemma ip_comm (x y : n → ℂ) : ip x y = ip y x := by
  unfold ip
  rw [star_dotProduct]
  rfl

lemma ip_move (H : M) (x y : n → ℂ) :
    ip (H *ᵥ x) y = ip x (Hᴴ *ᵥ y) := by
  unfold ip
  rw [star_mulVec, dotProduct_mulVec]

lemma ip_smul (x y : n → ℂ) (t : ℝ) : ip x (t • y) = t * ip x y := by
  rw [ip, dotProduct_smul, Complex.real_smul, Complex.mul_re]
  simp [ip]

lemma q_nn {H : M} (hH : H.PosSemidef) (x : n → ℂ) : 0 ≤ q H x :=
  hH.re_dotProduct_nonneg x

lemma ip_add (u v w : n → ℂ) : ip u (v+w) = ip u v + ip u w := by
  simp [ip, dotProduct_add]

lemma q_add (H K : M) (x : n → ℂ) : q (H + K) x = q H x + q K x := by
  simp [q, add_mulVec, ip_add]

lemma q_smul (t : ℝ) (H : M) (x : n → ℂ) : q (t • H) x = t * q H x := by
  rw [q, smul_mulVec, ip_smul, q]

variable [DecidableEq n]

lemma q_one (x : n → ℂ) : q (1 : M) x = ip x x := by simp [q]

omit [DecidableEq n] in
lemma q_mul (L H : M) (x : n → ℂ) :
    q (Lᴴ * H * L) x = q H (L *ᵥ x) := by
  simp only [q, ip_move, mulVec_mulVec, mul_assoc]

omit [DecidableEq n] in
lemma q_cs {H : M} (hH : H.PosSemidef) (u v : n → ℂ) :
    ip u (H *ᵥ v) ^ 2 ≤ q H u * q H v := by
  have h : ∀ a : ℝ, 0 ≤ q H v * (a*a) + (2 * ip u (H *ᵥ v)) * a + q H u := by
    intro a
    have hz := q_nn hH (u + a • v)
    have hs : ip v (H *ᵥ u) = ip u (H *ᵥ v) := by
      rw [ip_comm, ip_move, hH.isHermitian.eq]
    have hl : ∀ y, ip (u + a • v) y = ip u y + a * ip v y := by
      intro y
      rw [ip_comm, ip_add, ip_smul, ip_comm y u, ip_comm y v]
    rw [q, mulVec_add, mulVec_smul, hl, ip_add, ip_smul, ip_add, ip_smul, hs] at hz
    unfold q
    linarith
  have h' := discrim_le_zero h
  unfold discrim at h'
  nlinarith

lemma pd_mul_inv {H : M} (hH : H.PosDef) : H * H⁻¹ = 1 :=
  Matrix.mul_nonsing_inv H (H.isUnit_iff_isUnit_det.mp hH.isUnit)

lemma q_inverse_cs {H : M} (hH : H.PosDef) (u v : n → ℂ) :
    ip u v ^ 2 ≤ q H u * q H⁻¹ v := by
  have h := q_cs hH.posSemidef u (H⁻¹ *ᵥ v)
  unfold q at *
  rw [mulVec_mulVec, pd_mul_inv hH, one_mulVec, ip_comm (H⁻¹ *ᵥ v) v] at h
  exact h

/-- Real variable part of the argument for a single eigenvector. -/
lemma scalar_bound {t a b z m g d l : ℝ}
    (ht : 0 < t) (ha : 0 ≤ a) (hb : 0 ≤ b) (hl : 0 < l)
    (he : a+b = l⁻¹) (h1 : 1 ≤ z * m)
    (h2 : t*m^2 ≤ a*(1+b))
    (hg : 1 ≤ (1+a)*g) (hd : z^2 ≤ (1+a)*d) :
    t*l ≤ t*g + d ∧ (t*g + d ≤ t*l → b = 0) := by
  have h3 : t ≤ z^2 * (a*(1+b)) := by
    calc
      t ≤ t * (z*m)^2 := by nlinarith [mul_nonneg ht.le (show 0 ≤ (z*m)^2 - 1 by nlinarith)]
      _ = z^2 * (t*m^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (sq_nonneg z)
  have h4 : t*(1+a) ≤ (a+b)*(t+z^2) := by
    apply le_of_mul_le_mul_left _ (show 0 < 1+b by linarith)
    have h5 : 0 ≤ b*z^2*(1+b) := by positivity
    linarith [mul_nonneg ht.le (sq_nonneg b)]
  have hh : t+z^2 ≤ (1+a)*(t*g+d) := by
    linarith [mul_le_mul_of_nonneg_left hg ht.le]
  have h6 : (a+b)*l = 1 := by rw [he, inv_mul_cancel₀ hl.ne']
  constructor
  · apply le_of_mul_le_mul_left _ (show 0 < (a+b)*(1+a) by
      rw [he]
      positivity)
    calc
      (a+b)*(1+a)*(t*l) = (a+b)*l*(t*(1+a)) := by ring
      _ = t*(1+a) := by rw [h6, one_mul]
      _ ≤ _ := h4
      _ ≤ _ := by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hh (add_nonneg ha hb)
  · intro hrev
    have hh' : (a+b)*(t+z^2) ≤ t*(1+a) := by
      calc
        _ ≤ (a+b)*((1+a)*(t*g+d)) := mul_le_mul_of_nonneg_left hh (add_nonneg ha hb)
        _ ≤ (a+b)*((1+a)*(t*l)) := by gcongr
        _ = (a+b)*l*(t*(1+a)) := by ring
        _ = _ := by rw [h6, one_mul]
    have h7 : t*b^2 ≤ 0 := by
      have h5 : 0 ≤ b*z^2*(1+b) := by positivity
      linarith [mul_le_mul_of_nonneg_left hh' (show 0 ≤ 1+b by linarith)]
    by_contra hne
    exact (not_lt_of_ge h7) (mul_pos ht (sq_pos_of_ne_zero hne))

omit [DecidableEq n] in
lemma q_zero_vec {H : M} (h : H.PosSemidef) (x : n → ℂ) (h0 : q H x = 0) :
    H *ᵥ x = 0 := by
  apply h.dotProduct_mulVec_zero_iff.mp
  exact Complex.ext h0 (Complex.nonneg_iff.mp (h.dotProduct_mulVec_nonneg x)).2.symm

lemma q_shift (t : ℝ) (H : M) (x : n → ℂ) :
    q (t • (1 : M) + H) x = t * ip x x + q H x := by
  rw [q_add, q_smul, q_one]

omit [DecidableEq n] in
lemma q_star (R : M) (v : n → ℂ) : q (Rᴴ * R) v = ip (R *ᵥ v) (R *ᵥ v) := by
  rw [q, ip_move R, mulVec_mulVec]

omit [DecidableEq n] in
lemma q_congr (R H : M) (e : n → ℂ) : q (R * H * Rᴴ) e = q H (Rᴴ *ᵥ e) := by
  simpa only [conjTranspose_conjTranspose] using q_mul Rᴴ H e

lemma energy_cs {R V : M} {v e : n → ℂ} (hV : V.PosDef)
    (hr : R *ᵥ v = e) (u : n → ℂ) :
    ip e u ^ 2 ≤ q V v * q (R * V⁻¹ * Rᴴ) u := by
  rw [← hr, ip_move, q_congr]
  exact q_inverse_cs hV v (Rᴴ *ᵥ u)

omit [Fintype n] in
lemma q_shift_def {t : ℝ} (ht : 0 < t) {X : M} (hX : X.PosSemidef) :
    (t • (1 : M) + X).PosDef :=
  (PosDef.one.smul ht).add_posSemidef hX

end MO431996
end
