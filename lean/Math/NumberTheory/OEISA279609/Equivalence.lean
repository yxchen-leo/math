module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.NumberTheory.OEISA279609.Oscillation
public import Math.NumberTheory.OEISA279609.ForwardCore
public import Math.NumberTheory.OEISA279609.Extended
public import Math.External.Robin1984.Equivalence.LargeHeightRobin

@[expose] public section

/-!
# The Riemann hypothesis and OEIS A279609
Uses only the high-logarithm part of the forward implication in Robin1984.
The interval up to that cutoff is covered by a separate Lean certificate.
-/

namespace A279609Equivalence
open Real OMA.S_oeis_a279609 A279609Converse
open ArithmeticFunction (sigma)

theorem monotonicity_of_rh (h : RiemannHypothesis) :
    OMA.S_oeis_a279609.Monotonicity := by
  apply A279609Forward.monotonicity A279609Extended.factors
    A279609Extended.ordered.1 A279609Extended.steps
    A279609Extended.v_log A279609Extended.v_pos
  intro n hn
  have hn0 : (0 : ℝ) < n := by
    have : n ≠ 0 := by
      intro hz
      subst n
      norm_num at hn
    exact_mod_cast Nat.pos_of_ne_zero this
  apply (div_le_iff₀ hn0).mpr
  rw [mul_right_comm]
  exact (Robin1984.nativeRobinInequality_of_RH_large_log h hn).le

theorem rh_iff_monotonicity :
    RiemannHypothesis ↔ OMA.S_oeis_a279609.Monotonicity :=
  ⟨monotonicity_of_rh, rh_of_monotonicity⟩

theorem rh_iff_eventuallyNondecreasing :
    RiemannHypothesis ↔ EventuallyNondecreasing :=
  ⟨fun h => eventually_of_monotone (monotonicity_of_rh h), rh_of_eventuallyNondecreasing⟩

theorem rh_iff_boundedBelow : RiemannHypothesis ↔ BoundedBelow :=
  ⟨fun h => bounded_of_eventual_monotonicity (rh_iff_eventuallyNondecreasing.mp h),
    rh_of_boundedBelow⟩

theorem main :
    (RiemannHypothesis ↔ OMA.S_oeis_a279609.Monotonicity) ∧
    (RiemannHypothesis ↔ A279609Converse.EventuallyNondecreasing) ∧
    (RiemannHypothesis ↔ A279609Converse.BoundedBelow) :=
  ⟨rh_iff_monotonicity, rh_iff_eventuallyNondecreasing, rh_iff_boundedBelow⟩

end A279609Equivalence

#print RiemannHypothesis
#print OMA.S_oeis_a279609.IsCA
#print OMA.S_oeis_a279609.F
#print OMA.S_oeis_a279609.Monotonicity
#print A279609Converse.EventuallyNondecreasing
#print A279609Converse.B
#print A279609Converse.D
#print A279609Converse.BoundedBelow
#print OMA.R_oeis_a279609_R1.H3
#check A279609Converse.proposition5
#check A279609Growth.equation12
#check A279609Equivalence.main
#print axioms A279609Converse.proposition5
#print axioms A279609Growth.equation12
#print axioms A279609Equivalence.monotonicity_of_rh
#print axioms A279609Converse.rh_of_monotonicity
#print axioms A279609Equivalence.rh_iff_monotonicity
#print axioms A279609Equivalence.rh_iff_eventuallyNondecreasing
#print axioms A279609Equivalence.rh_iff_boundedBelow
#print axioms A279609Equivalence.main
