module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Geometry.RecordTriangles.UniformCutoff
public import Mathlib.NumberTheory.ArithmeticFunction.Zeta
public import Mathlib.Tactic.IntervalCases

/-!
# Local factors in the error sum for marked vectors

The increment at exponent e is the sum of the first e+1 weighted
coefficients. At a split prime the coefficients are 1, 3, 4, 4, ...
and x is the reciprocal square root of the prime. Taking x = 0
also handles the nonsplit factors without a separate recurrence.
-/

@[expose] public section
namespace LatticeTriangles.ErrorSum
open Real Finset
set_option autoImplicit false

noncomputable def step (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 1 + 3*x
  | e+2 => (1+x)^2 + x * step x (e+1)

noncomputable def cost (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | e+1 => cost x e + step x (e+1)

def coefficient (j : ℕ) : ℝ :=
  if j = 0 then 1 else if j = 1 then 3 else 4

theorem step_next (x : ℝ) (e : ℕ) :
    step x (e+1) = step x e + coefficient (e+1) * x^(e+1) := by
  induction e with
  | zero => simp [step, coefficient]
  | succ e ih =>
    cases e with
    | zero => norm_num [step, coefficient]; ring
    | succ e =>
      have h : step x (e+1+1) = step x (e+1) + 4*x^(e+1+1) := by
        simpa [coefficient] using ih
      rw [step]
      conv => rhs; lhs; rw [step]
      simp only [coefficient, Nat.succ_ne_zero, Nat.succ_inj, ↓reduceIte]
      rw [h,pow_succ _ (e+1+1)]
      ring

theorem cost_sum (x : ℝ) (e : ℕ) :
    cost x e = ∑ j ∈ range (e+1), ((e:ℝ)+1-j)*coefficient j*x^j := by
  have he : ∀ k : ℕ, step x k = ∑ j ∈ range (k+1), coefficient j*x^j := by
    intro k
    induction k with
    | zero => simp [step, coefficient]
    | succ k ih => rw [step_next, ih, sum_range_succ _ (k+1)]
  induction e with
  | zero => simp [cost, coefficient]
  | succ e ih =>
    rw [cost, ih, he, sum_range_succ (fun j => coefficient j*x^j),
      add_assoc _ _ (coefficient (e+1)*x^(e+1)) |>.symm, ← sum_add_distrib,
      sum_range_succ _ (e+1)]
    congr 1
    · apply sum_congr rfl
      intro j _
      push_cast
      ring
    · push_cast
      ring

variable {x y : ℝ} {e : ℕ}

theorem step_bounds (hx : 0 ≤ x) (hu : x ≤ 9/20) (e : ℕ) :
    1 ≤ step x e ∧ step x e ≤ 4 := by
  induction e with
  | zero => norm_num [step]
  | succ k ih =>
    cases k with
    | zero => rw [step]; constructor <;> linarith
    | succ k =>
      rw [step]
      constructor
      · nlinarith [ih.1]
      · nlinarith [ih.2, mul_le_mul_of_nonneg_left ih.2 hx]

theorem cost_lower (hx : 0 ≤ x) (hu : x ≤ 9/20) (e : ℕ) :
    (e:ℝ)+1 ≤ cost x e := by
  induction e with
  | zero => simp [cost]
  | succ e ih =>
    rw [cost, Nat.cast_succ]
    linarith only [ih, (step_bounds hx hu (e+1)).1]

theorem cost_mono (hx : 0 ≤ x) (h : x ≤ y) (e : ℕ) : cost x e ≤ cost y e := by
  rw [cost_sum, cost_sum]
  apply sum_le_sum
  intro j hj
  have he : (j:ℝ) < e+1 := by exact_mod_cast (mem_range.mp hj)
  have hc : 0 ≤ coefficient j := by unfold coefficient; split_ifs <;> norm_num
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx h j)
    (mul_nonneg (by linarith) hc)

theorem nonsplit (e : ℕ) : cost 0 e = (e:ℝ)+1 := by
  have h (k : ℕ) : step 0 k = 1 := by
    match k with
    | 0 | 1 | _+2 => simp [step]
  induction e with
  | zero => simp [cost]
  | succ e ih => rw [cost, ih, h, Nat.cast_succ]

end LatticeTriangles.ErrorSum
end
