module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

/-!
# Finite sums of tensor powers of real vectors

The columns are the summands. Orders two and above are compared in Frobenius norm.
Definitions follow @yhay81's statement of MO 256897-C2 in lefttosolve2/open-math-agents,
blob 871eeb58524df211ac625d36db72f9d031e5da92.
-/

@[expose] public section
noncomputable section

namespace SymmetricPowerSums

/-- Coefficient of the sum of the order-h tensor powers of the columns. -/
def tensorSum {n k : ℕ} (M : Matrix (Fin n) (Fin k) ℝ) (h : ℕ) (a : Fin h → Fin n) : ℝ :=
  ∑ i, ∏ r, M (a r) i

/-- Euclidean norm of the difference of two tensor power sums. -/
noncomputable def frobDist {n k l : ℕ} (h : ℕ) (M : Matrix (Fin n) (Fin k) ℝ)
    (N : Matrix (Fin n) (Fin l) ℝ) : ℝ :=
  Real.sqrt (∑ a : Fin h → Fin n, (tensorSum M h a - tensorSum N h a) ^ 2)

/-- Minimization is over matrices with full column rank. -/
def IsMinimizer {n k l : ℕ} (h : ℕ) (M : Matrix (Fin n) (Fin k) ℝ)
    (N : Matrix (Fin n) (Fin l) ℝ) : Prop :=
  N.rank = l ∧ ∀ N' : Matrix (Fin n) (Fin l) ℝ, N'.rank = l → frobDist h M N ≤ frobDist h M N'

open Finset Matrix

variable {n k l : ℕ}

abbrev A (n k : ℕ) := Matrix (Fin n) (Fin k) ℝ

/-- Tensor inner product computed from the cross Gram matrix. -/
def overlap (h : ℕ) (M : A n k) (N : A n l) : ℝ :=
  ∑ j, ∑ i, ((Mᵀ * N) i j) ^ h

/-- A matrix whose columns form an orthonormal family. -/
def Frame (N : A n l) : Prop := Nᵀ * N = 1

-- Compute Frobenius products by separating the tensor coordinates.
lemma dot (h : ℕ) (M : A n k) (N : A n l) :
    ∑ a, tensorSum M h a * tensorSum N h a = overlap h M N := by
  simp only [tensorSum, Fintype.sum_mul_sum, ← prod_mul_distrib, overlap, mul_apply, transpose_apply]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simpa using (Fintype.prod_sum (fun (_ : Fin h) (r : Fin n) => M r i * N r j)).symm

lemma frame_norm {N : A n l} (e : Frame N) {h : ℕ} (a : h ≠ 0) :
    overlap h N N = l := by
  simp [overlap, show Nᵀ * N = 1 from e, one_apply, ite_pow, zero_pow a]

lemma energy (h : ℕ) (M : A n k) (N : A n l) :
    frobDist h M N ^ 2 = overlap h M M - 2 * overlap h M N + overlap h N N := by
  rw [frobDist, Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, mul_assoc, ← mul_sum]
  simp only [sq, dot]

lemma scale (h : ℕ) (M : A n k) (N : A n l) (s : ℝ) :
    overlap h M (s • N) = s ^ h * overlap h M N ∧
    overlap h (s • N) (s • N) = (s ^ h) ^ 2 * overlap h N N := by
  simp [overlap, mul_pow, ← mul_sum, sq, mul_assoc]

theorem frame_rank {P : A n l} (p : Frame P) : P.rank = l :=
  P.rank_le_width.antisymm (by simpa [show Pᵀ * P = 1 from p] using rank_mul_le_right Pᵀ P)

-- The squared Gram defect is bounded by the excess at order two.
lemma quadratic {M : A n k} {P : A n l}
    (p : Frame P) (e : overlap 2 M P = l)
    (c : ∀ (N : A n l) j, ∑ i, ((Mᵀ * N) i j) ^ 2 ≤ (Nᵀ * N) j j) :
    IsMinimizer 2 M P ∧ ∀ N : A n l, IsMinimizer 2 M N → Frame N := by
  have r := frame_rank p
  have d : frobDist 2 M P ^ 2 = overlap 2 M M - l := by
    rw [energy, frame_norm p (by decide), e]
    ring
  let D (N : A n l) := ∑ j, ∑ i, ((Nᵀ * N) i j - (1 : A l l) i j) ^ 2
  have t (N) : 0 ≤ D N := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have u (N) : frobDist 2 M P ^ 2 + D N ≤ frobDist 2 M N ^ 2 := by
    have h : overlap 2 M N ≤ ∑ j, (Nᵀ * N) j j := sum_le_sum fun j _ => c N j
    have v : D N = overlap 2 N N - 2 * (∑ j, (Nᵀ * N) j j) + l := by
      simp [D, overlap, sub_sq, one_apply, ite_pow, mul_ite, sum_add_distrib, sum_sub_distrib, mul_sum]
    linarith only [d, energy 2 M N, h, v]
  refine ⟨⟨r, fun N _ => le_of_sq_le_sq ((le_add_of_nonneg_right (t N)).trans (u N)) (Real.sqrt_nonneg _)⟩,
    fun N h => ?_⟩
  have v := pow_le_pow_left₀ (Real.sqrt_nonneg _) (h.2 _ r) 2
  have z : D N = 0 := by linarith only [(u N).trans v, t N]
  ext i j
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp
    ((sum_eq_zero_iff_of_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _).mp z j (mem_univ _))
    i (mem_univ _)))

/-- Under contraction and a strict column bound, every frame admits a
rank-preserving improvement by the indicated squared-distance margin. -/
theorem improve {M : A n k} {q : ℝ}
    (c : ∀ (N : A n l) j, ∑ i, ((Mᵀ * N) i j) ^ 2 ≤ (Nᵀ * N) j j)
    (u : 0 < q) (v : q < 1) (w : ∀ i, ∑ r, M r i ^ 2 ≤ q ^ 2)
    {N : A n l} (f : Frame N) {h : ℕ} (hh : 2 < h) :
    ∃ R : A n l, R.rank = l ∧
      frobDist h M R ^ 2 + l * (1 - q) ^ 2 ≤ frobDist h M N ^ 2 := by
  have g : Nᵀ * N = 1 := f
  -- Strict loss in the overlap, followed by a competitive scaling.
  have hB : overlap h M N ≤ q * l := by
    have C : overlap 2 M N ≤ l := calc
      _ ≤ ∑ j, (Nᵀ * N) j j := sum_le_sum fun j _ => c N j
      _ = _ := by simp [g]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left C u.le)
    simp only [overlap, mul_sum]
    refine sum_le_sum fun j _ => sum_le_sum fun i _ => ?_
    have d : ∑ r, N r j ^ 2 = 1 := by simpa [mul_apply, sq] using congrArg (fun X => X j j) g
    let x := (Mᵀ * N) i j
    have hx : |x| ≤ q := abs_le_of_sq_le_sq ((sum_mul_sq_le_sq_mul_sq univ
      (fun r => M r i) (fun r => N r j)).trans (by simpa [d] using w i)) u.le
    refine (le_abs_self (x ^ h)).trans ?_
    rw [abs_pow, show |x| ^ h = |x| ^ (h - 2) * |x| ^ 2 by rw [← pow_add, Nat.sub_add_cancel hh.le], sq_abs]
    exact mul_le_mul_of_nonneg_right
      ((pow_le_of_le_one (abs_nonneg _) (hx.trans v.le) (by omega)).trans hx) (sq_nonneg _)
  let s := q ^ (h : ℝ)⁻¹
  have y : 0 < s := Real.rpow_pos_of_pos u _
  have j : s ^ h = q := Real.rpow_inv_natCast_pow u.le (by omega)
  refine ⟨s • N, (N.rank_smul_of_mem_nonZeroDivisors
    (mem_nonZeroDivisors_of_ne_zero y.ne')).trans (frame_rank f), ?_⟩
  rw [energy, energy, (scale h M N s).1, (scale h M N s).2, frame_norm f (by omega), j]
  linarith only [mul_le_mul_of_nonneg_left hB (sub_nonneg.mpr v.le)]

end SymmetricPowerSums
end
