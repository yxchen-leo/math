module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Combinatorics.PermutationAvoidance.Obstruction
public import Math.Combinatorics.PermutationAvoidance.Recurrence

-- Reorganized for Lean 4.35.0. See NOTICE for sources and credits.

/-!
# The generating function of A053617 is not D-finite

Use the general equivalences of Recurrence to pass from the recurrence
obstruction to ordinary generating series in characteristic zero.
-/

@[expose] public section
noncomputable section
open Finset
open OMA.S_oeis_a053617 (a)
namespace A053617

/-- Removing finitely many initial equations does not help. -/
theorem no_eventual_recurrence (N r : ℕ) (p : ℕ → Polynomial ℚ) (hp : p r ≠ 0) :
    ¬ ∀ n : ℕ, N ≤ n →
       ∑ i ∈ range (r+1), (p i).eval (n : ℚ) * (a (n+i) : ℚ) = 0 :=
  fun h => OMA.S_oeis_a053617.main
    (RecurrenceSeries.from_tail (u := fun n => (a n : ℚ)) N r p hp h)

variable (K : Type*) [Field K]

/-- Ordinary generating function of the permutation counts, starting at n = 0. -/
def series : PowerSeries K := RecurrenceSeries.series K a

@[simp] lemma coeff_series (n : ℕ) :
    PowerSeries.coeff n (series K) = (a n : K) :=
  RecurrenceSeries.coeff_series a K n

variable [CharZero K]

/-- Extending the field and dropping the first N equations still does not help. -/
theorem no_field_recurrence (N r : ℕ) (p : ℕ → Polynomial K) (hp : p r ≠ 0) :
    ¬ ∀ n : ℕ, N ≤ n →
      ∑ i ∈ range (r+1), (p i).eval (n : K) * (a (n+i) : K) = 0 :=
  fun h => OMA.S_oeis_a053617.main
    ((RecurrenceSeries.eventual_iff (K := K) a).mp ⟨N, r, p, hp, h⟩)

/-- Even allowing a polynomial right side, no nonzero linear differential
operator with polynomial coefficients annihilates the tail of this series. -/
theorem no_polynomial_rhs (r : ℕ) (p : ℕ → Polynomial K) (q : Polynomial K)
    (hp : p r ≠ 0) :
    (∑ i ∈ range (r+1),
      (p i : PowerSeries K) * (PowerSeries.derivative (R := K))^[i] (series K)) ≠
      (q : PowerSeries K) :=
  fun h => OMA.S_oeis_a053617.main (RecurrenceSeries.of_polynomial_rhs a K r p q hp h)

/-- D-finiteness in the usual formal differential-equation convention. -/
def IsDFinite (f : PowerSeries K) : Prop :=
  ∃ (r : ℕ) (p : ℕ → Polynomial K), p r ≠ 0 ∧
    (∑ i ∈ range (r+1), (p i : PowerSeries K) * (PowerSeries.derivative (R := K))^[i] f) = 0

/-- This applies in particular to K = ℚ and K = ℂ. -/
theorem not_d_finite : ¬ IsDFinite K (series K) :=
  fun h => OMA.S_oeis_a053617.main ((RecurrenceSeries.dfinite_iff (K := K) a).mp h)

end A053617
end
