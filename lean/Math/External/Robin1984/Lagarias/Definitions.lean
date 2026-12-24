/- Adapted for Lean 4.35.0 from Robin1984 at 5ce18bf3487c68d9353276ef5811057f60d17808.
   See PORTING.md for the source, changes, attribution and Apache-2.0 terms. -/
module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.NumberTheory.LSeries.RiemannZeta

@[expose] public section

/-!
## Provenance

- Classification: **Direct source formalization**.
- Mathematical source: Jeffrey C. Lagarias, An Elementary Problem Equivalent
  to the Riemann Hypothesis (2001).
- Formalization note: The criterion is stated with Mathlib's harmonic numbers,
  divisor sum, and Riemann-hypothesis predicate.
- PROVENANCE-END
-/

/-!
# Lagarias' elementary criterion

This is the project-local statement corresponding to Problem E in Lagarias
(2001).
-/

namespace Robin1984

open scoped ArithmeticFunction.sigma

/-- Lagarias' elementary divisor-sum criterion. -/
def LagariasElementaryCriterion : Prop :=
  forall n : Nat,
    0 < n ->
      ((ArithmeticFunction.sigma 1 n : Nat) : Real) <=
        (harmonic n : Real) +
          Real.exp (harmonic n : Real) * Real.log (harmonic n : Real)

end Robin1984
