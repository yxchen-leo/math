module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Combinatorics.PermutationAvoidance.Development

/-!
# Solution for the paper

Complete proofs of the statements compared with the separate challenge.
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
  exact A053617.no_eventual_recurrence N r p hp

theorem no_polynomial_rhs (r : ℕ) (p : ℕ → Polynomial K) (q : Polynomial K) (hp : p r ≠ 0) :
    (∑ i ∈ range (r+1), (p i : PowerSeries K) *
      (PowerSeries.derivative (R := K))^[i] (series K)) ≠ (q : PowerSeries K) := by
  exact A053617.no_polynomial_rhs K r p q hp

theorem not_d_finite :
    ¬ ∃ (r : ℕ) (p : ℕ → Polynomial K), p r ≠ 0 ∧
      (∑ i ∈ range (r+1), (p i : PowerSeries K) *
        (PowerSeries.derivative (R := K))^[i] (series K)) = 0 := by
  exact A053617.not_d_finite K

theorem no_field_recurrence (N r : ℕ) (p : ℕ → Polynomial K) (hp : p r ≠ 0) :
    ¬ ∀ n : ℕ, N ≤ n →
      ∑ i ∈ range (r+1), (p i).eval (n : K) * (count (n+i) : K) = 0 :=
  A053617.no_field_recurrence K N r p hp

def rationalRecurrence (a : ℕ → ℕ) : Prop :=
  ∃ (r : ℕ) (p : ℕ → Polynomial ℚ), p r ≠ 0 ∧
    ∀ n : ℕ, ∑ i ∈ range (r+1), (p i).eval (n : ℚ) * (a (n+i) : ℚ) = 0

theorem original : ¬ rationalRecurrence count :=
  OMA.S_oeis_a053617.main

theorem dfinite_iff (a : ℕ → ℕ) :
    (∃ (r : ℕ) (p : ℕ → Polynomial K), p r ≠ 0 ∧
      (∑ i ∈ range (r+1), (p i : PowerSeries K) *
        (PowerSeries.derivative (R := K))^[i]
          (PowerSeries.mk fun n => (a n : K))) = 0) ↔ rationalRecurrence a :=
  RecurrenceSeries.dfinite_iff (K := K) a

theorem eventual_iff (a : ℕ → ℕ) :
    (∃ (N r : ℕ) (p : ℕ → Polynomial K), p r ≠ 0 ∧
      ∀ n : ℕ, N ≤ n → ∑ i ∈ range (r+1), (p i).eval (n : K) * (a (n+i) : K) = 0) ↔
        rationalRecurrence a :=
  RecurrenceSeries.eventual_iff (K := K) a

theorem polynomial_rhs (a : ℕ → ℕ) (r : ℕ) (p : ℕ → Polynomial K)
    (q : Polynomial K) (hp : p r ≠ 0)
    (heq : (∑ i ∈ range (r+1), (p i : PowerSeries K) *
      (PowerSeries.derivative (R := K))^[i]
        (PowerSeries.mk fun n => (a n : K))) = (q : PowerSeries K)) :
    rationalRecurrence a :=
  RecurrenceSeries.of_polynomial_rhs a K r p q hp heq

open scoped Classical PowerSeries.WithPiTopology

def rectangle {n : ℕ} (π : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j k l : Fin n, i < j → j < k → k < l →
    π l < π j → π j < π i → π l < π k → π k < π i → False

theorem complement (n : ℕ) :
    count n = (univ.filter (@rectangle n)).card :=
  Avoidance.count_good n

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
    f = 0 ∧ g = 0 ∧ h = 0 :=
  Avoidance.quad_mod_two hf hg hh eq

theorem quadratic {f g h : PowerSeries ℤ}
    (hf : finiteSupport f) (hg : finiteSupport g) (hh : finiteSupport h)
    (eq : f + g * transformed + h * transformed ^ 2 = 0) :
    f = 0 ∧ g = 0 ∧ h = 0 :=
  Avoidance.no_quadratic hf hg hh eq

theorem hankel {F : Type} [Field F] (f : PowerSeries F) (N : ℕ)
    (h : ∀ n ≥ N, (Matrix.of (fun i j : Fin n =>
      PowerSeries.coeff (i.val + j.val) f)).det = 0) :
    ∃ p : PowerSeries F, p ≠ 0 ∧ finiteSupport p ∧ finiteSupport (p * f) :=
  Avoidance.Arithmetic.hank_rational f N h

end PermutationAvoidanceClaim
end
