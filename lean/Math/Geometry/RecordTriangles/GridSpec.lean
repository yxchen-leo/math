module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Geometry.RecordTriangles.RayData
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Finset.Prod

@[expose] public section
/-!
Coordinate definitions adapted from AlfredMelson's A372916 Lean statement,
Apache-2.0. See NOTICE. The original proof placeholder is excluded.
Source: https://github.com/lefttosolve2/open-math-agents/pull/111678
Conjectures: Felix Huber, https://oeis.org/A372916
-/

namespace OMA.S_oeis_a372916

abbrev GridPoint (n : ℕ) := Fin (n + 1) × Fin (n + 1)

def twiceArea {n : ℕ} (a b c : GridPoint n) : ℕ :=
  Int.natAbs
    (((b.1.val : ℤ) - a.1.val) * ((c.2.val : ℤ) - a.2.val) -
      ((b.2.val : ℤ) - a.2.val) * ((c.1.val : ℤ) - a.1.val))

def squaredLength {n : ℕ} (a b : GridPoint n) : ℕ :=
  Int.natAbs ((a.1.val : ℤ) - b.1.val) ^ 2 +
    Int.natAbs ((a.2.val : ℤ) - b.2.val) ^ 2

def triangleSignature {n : ℕ} (a b c : GridPoint n) : List ℕ :=
  [squaredLength a b, squaredLength a c, squaredLength b c].mergeSort (· ≤ ·)

def triangleCount (n : ℕ) : ℕ :=
  let triples : Finset (GridPoint n × GridPoint n × GridPoint n) := Finset.univ
  ((triples.filter fun (a, b, c) => 0 < n ∧ twiceArea a b c = 2 * n).image
    fun (a, b, c) => triangleSignature a b c).card

def IsRecord (n : ℕ) : Prop :=
  ∀ j < n, triangleCount j < triangleCount n

noncomputable def priorRecordCount (n : ℕ) : ℕ := by
  classical
  exact ((Finset.range n).filter IsRecord).card

def RecordConjectures : Prop :=
    IsRecord 5 ∧ priorRecordCount 5 = 4 ∧
      (∀ n, IsRecord n → ((¬ 2 ∣ n ∧ ¬ 3 ∣ n) ↔ n = 5)) ∧
      (∀ n, IsRecord n → 32 ≤ priorRecordCount n → 6 ∣ n)

/-- The strict comparison of the paper, stated directly on the grid. -/
def StrictComparison : Prop :=
  ∀ n, 106 ≤ n → ¬ 6 ∣ n →
    ∃ m : ℕ, 0 < m ∧ m < n ∧ 6 ∣ m ∧ triangleCount n < triangleCount m

end OMA.S_oeis_a372916
