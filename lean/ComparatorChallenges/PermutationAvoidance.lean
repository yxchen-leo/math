module

public import Mathlib

/-!
# Challenge for the paper

Independent statements for comparison. The placeholders specify proof obligations.
See NOTICE for the external statements and contributions.
-/

@[expose] public section
noncomputable section
namespace PermutationAvoidanceClaim

open Finset

def occurrences {n : ℕ} (σ : Equiv.Perm (Fin n)) (q : Fin 4 → ℕ) : ℕ :=
  (univ.filter (fun idx : Fin 4 → Fin n =>
    (∀ i j : Fin 4, i < j → idx i < idx j) ∧
    ∀ i j : Fin 4, (σ (idx i) < σ (idx j) ↔ q i < q j))).card

def count (n : ℕ) : ℕ :=
  (univ.filter (fun σ : Equiv.Perm (Fin n) =>
    occurrences σ ![1, 2, 3, 4] = 0 ∧ occurrences σ ![1, 3, 2, 4] = 0)).card

variable (K : Type*) [Field K]

def series : PowerSeries K := PowerSeries.mk fun n => (count n : K)

variable [CharZero K]

theorem no_recurrence (N r : ℕ) (p : ℕ → Polynomial ℚ) (hp : p r ≠ 0) :
    ¬ ∀ n : ℕ, N ≤ n →
      ∑ i ∈ range (r+1), (p i).eval (n : ℚ) * (count (n+i) : ℚ) = 0 := by
  sorry

theorem no_polynomial_rhs (r : ℕ) (p : ℕ → Polynomial K) (q : Polynomial K) (hp : p r ≠ 0) :
    (∑ i ∈ range (r+1), (p i : PowerSeries K) *
      (PowerSeries.derivative (R := K))^[i] (series K)) ≠ (q : PowerSeries K) := by
  sorry

theorem not_d_finite :
    ¬ ∃ (r : ℕ) (p : ℕ → Polynomial K), p r ≠ 0 ∧
      (∑ i ∈ range (r+1), (p i : PowerSeries K) *
        (PowerSeries.derivative (R := K))^[i] (series K)) = 0 := by
  sorry

theorem no_field_recurrence (N r : ℕ) (p : ℕ → Polynomial K) (hp : p r ≠ 0) :
    ¬ ∀ n : ℕ, N ≤ n →
      ∑ i ∈ range (r+1), (p i).eval (n : K) * (count (n+i) : K) = 0 := by
  sorry

def rationalRecurrence (a : ℕ → ℕ) : Prop :=
  ∃ (r : ℕ) (p : ℕ → Polynomial ℚ), p r ≠ 0 ∧
    ∀ n : ℕ, ∑ i ∈ range (r+1), (p i).eval (n : ℚ) * (a (n+i) : ℚ) = 0

theorem original : ¬ rationalRecurrence count := by
  sorry

theorem dfinite_iff (a : ℕ → ℕ) :
    (∃ (r : ℕ) (p : ℕ → Polynomial K), p r ≠ 0 ∧
      (∑ i ∈ range (r+1), (p i : PowerSeries K) *
        (PowerSeries.derivative (R := K))^[i]
          (PowerSeries.mk fun n => (a n : K))) = 0) ↔ rationalRecurrence a := by
  sorry

theorem eventual_iff (a : ℕ → ℕ) :
    (∃ (N r : ℕ) (p : ℕ → Polynomial K), p r ≠ 0 ∧
      ∀ n : ℕ, N ≤ n → ∑ i ∈ range (r+1), (p i).eval (n : K) * (a (n+i) : K) = 0) ↔
        rationalRecurrence a := by
  sorry

theorem polynomial_rhs (a : ℕ → ℕ) (r : ℕ) (p : ℕ → Polynomial K)
    (q : Polynomial K) (hp : p r ≠ 0)
    (heq : (∑ i ∈ range (r+1), (p i : PowerSeries K) *
      (PowerSeries.derivative (R := K))^[i]
        (PowerSeries.mk fun n => (a n : K))) = (q : PowerSeries K)) :
    rationalRecurrence a := by
  sorry

open scoped Classical PowerSeries.WithPiTopology

def rectangle {n : ℕ} (π : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j k l : Fin n, i < j → j < k → k < l →
    π l < π j → π j < π i → π l < π k → π k < π i → False

theorem complement (n : ℕ) :
    count n = (univ.filter (@rectangle n)).card := by
  sorry

def substitution : PowerSeries ℤ :=
  PowerSeries.X * PowerSeries.invOfUnit (1 + PowerSeries.X ^ 2) 1

def transformed : PowerSeries ℤ :=
  ∑' j, (count j : PowerSeries ℤ) * (substitution ^ 2) ^ j

def finiteSupport {R : Type} [Semiring R] (f : PowerSeries R) : Prop :=
  ∃ d, ∀ n, d ≤ n → PowerSeries.coeff n f = 0

def reduction : PowerSeries (ZMod 2) :=
  PowerSeries.map (Int.castRingHom (ZMod 2)) transformed

theorem quadratic_mod_two {f g h : PowerSeries (ZMod 2)}
    (hf : finiteSupport f) (hg : finiteSupport g) (hh : finiteSupport h)
    (eq : f + g * reduction + h * reduction ^ 2 = 0) :
    f = 0 ∧ g = 0 ∧ h = 0 := by
  sorry

theorem quadratic {f g h : PowerSeries ℤ}
    (hf : finiteSupport f) (hg : finiteSupport g) (hh : finiteSupport h)
    (eq : f + g * transformed + h * transformed ^ 2 = 0) :
    f = 0 ∧ g = 0 ∧ h = 0 := by
  sorry

theorem hankel {F : Type} [Field F] (f : PowerSeries F) (N : ℕ)
    (h : ∀ n ≥ N, (Matrix.of (fun i j : Fin n =>
      PowerSeries.coeff (i.val + j.val) f)).det = 0) :
    ∃ p : PowerSeries F, p ≠ 0 ∧ finiteSupport p ∧ finiteSupport (p * f) := by
  sorry

end PermutationAvoidanceClaim
end
