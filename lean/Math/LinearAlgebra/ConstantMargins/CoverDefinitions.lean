module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.Subadditive
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FinCases
public import Mathlib.Combinatorics.Hall.Basic
public import Mathlib.Topology.Order.LiminfLimsup
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section
/- Shared rational functions for the profile identity. -/

namespace CoverMass
set_option autoImplicit false

/-- One factorial ratio in the coefficient. -/
def factor (n d : ℕ) : ℚ := ((n-d).factorial : ℚ) / d.factorial

variable {I : Type*} [Fintype I]

/-- The coefficient for an arbitrary finite set of entries. -/
def coeff (k n : ℕ) (d : I → ℕ) : ℚ :=
  (n.factorial : ℚ) ^ (2*(k : ℤ)-(k : ℤ)^2) * ∏ i, factor n (d i)

end CoverMass

/- The two problem definitions below adapt @caprest's statement for mo-198423
   at lefttosolve2/open-math-agents, commit 7a565c6b4cad04e0ae5bdeca9ca0a252ec228be6.
   Changes include the namespace, documentation and local use of Classical.
   See UPSTREAM-NOTICE.txt and the repository NOTICE. -/
namespace Margin
open Finset
set_option autoImplicit false

/-- Every row and every column has the same prescribed sum. -/
def hasMargins {k : ℕ} (m : ℕ) (A : Fin k → Fin k → ℕ) : Prop :=
  (∀ i, (∑ j, A i j) = m) ∧ ∀ j, (∑ i, A i j) = m

/-- Matrices dominated by B with the given common margin. -/
noncomputable def lowerMatrices {k : ℕ} (m : ℕ) (B : Fin k → Fin k → ℕ) :
    Finset (Fin k → Fin k → Fin (m + 1)) :=
  open scoped Classical in
    Finset.univ.filter fun A =>
      hasMargins m (fun i j => (A i j).val) ∧ ∀ i j, (A i j).val ≤ B i j

variable {k m n : ℕ}

/-- The entries of a bounded matrix, regarded as natural numbers. -/
def entries (A : Fin k → Fin k → Fin (m+1)) : Fin k → Fin k → ℕ :=
  fun i j => (A i j).val

/-- One summand in the unnormalized question. -/
def weight (m n : ℕ) (B : Fin k → Fin k → ℕ) (A : Fin k → Fin k → Fin (m+1)) : ℚ :=
  ∏ i, ∏ j, ((B i j).choose (A i j).val : ℚ) / ((n-B i j).choose (m-(A i j).val) : ℚ)

/-- The sum on the right of the catalogue's lower bound. -/
noncomputable def total (m n : ℕ) (B : Fin k → Fin k → ℕ) : ℚ :=
  ∑ A ∈ lowerMatrices m B, weight m n B A

/-- The coefficient c(B) of (1.3), indexing entries by pairs. -/
def coeff (n : ℕ) (B : Fin k → Fin k → ℕ) : ℚ :=
  CoverMass.coeff k n (fun ij : Fin k × Fin k => B ij.1 ij.2)

/-- The coefficient convolution for a split at m. -/
noncomputable def convolution (m n : ℕ) (B : Fin k → Fin k → ℕ) : ℚ :=
  ∑ A ∈ lowerMatrices m B, coeff m (entries A) *
    coeff (n-m) (fun i j => B i j - (A i j).val)

/-- All matrices with the specified margins, each encoded once. -/
noncomputable def matrices (k n : ℕ) : Finset (Fin k → Fin k → Fin (n+1)) :=
  lowerMatrices n (fun _ _ => n)

/-- The monomial of the given exponent matrix at X. -/
noncomputable def monomial (X : Fin k → Fin k → ℝ) (B : Fin k → Fin k → ℕ) : ℝ :=
  ∏ i, ∏ j, X i j ^ B i j

/-- Evaluate the finite polynomial of (1.3). -/
noncomputable def evaluate (n : ℕ) (X : Fin k → Fin k → ℝ) : ℝ :=
  ∑ B ∈ matrices k n, (coeff n (entries B) : ℝ) * monomial X (entries B)

/-- Entry at (i,j) in n times the permutation matrix of p. -/
def scaled (p : Equiv.Perm (Fin k)) (n : ℕ) (i j : Fin k) : ℕ :=
  if j = p i then n else 0

/-- A permutation is supported when all its chosen entries are nonzero. -/
def supports (X : Fin k → Fin k → ℝ) (p : Equiv.Perm (Fin k)) : Prop :=
  ∀ i, X i (p i) ≠ 0

/-- A coefficient inequality on the support with its equality criterion. -/
def sharp (m n : ℕ) (X : Fin k → Fin k → ℝ) : Prop :=
  ∀ B : Fin k → Fin k → ℕ, hasMargins n B → monomial X B ≠ 0 →
    coeff n B ≤ convolution m n B ∧
      (coeff n B = convolution m n B ↔ ∃ p, B = scaled p n)

/-- The degree-n root, used only at positive n in the limit and tail statements. -/
noncomputable def degreeRoot (X : Fin k → Fin k → ℝ) (n : ℕ) : ℝ :=
  evaluate n X ^ (n : ℝ)⁻¹

end Margin
