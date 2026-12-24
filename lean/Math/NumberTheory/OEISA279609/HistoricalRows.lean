module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.NumberTheory.OEISA279609.OEISAudit

@[expose] public section

/-!
For a fixed list of 22 integer literals, compare the formula with each value.
Here i starts at 0. The paper position is i+1 and the b-file label is i+2.
The provenance of the list is verified externally. No historical table is used
as a premise of the formula evaluation in IndexAudit.first22.
The observed values are from OEIS A279609, revision 14 (OEIS Foundation,
CC BY-SA 4.0). See NOTICE.md for the source and the changes of format.
-/
namespace A279609History
open IndexAudit
set_option maxHeartbeats 1600000
set_option maxRecDepth 10000

/-- The 22 displayed integers in the December 2026 snapshots, in b-file order. -/
def observed : List ℤ :=
  [0, 0, 0, 2, 6, 34, 207, 492, 9051, 143828, 306310, 963859, 5155084, 81053635,
   1334916490, 29106956400, 58655156200, 1817551636000, 56466287472000,
   376943525488000, 1144451930851200, 41803526752345600]

def differences : List ℤ :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   7, 45, 6760, 14283, 438193, 4204347, 8624429, 379280156, 3409908346]

abbrev Row (i : Fin 22) (v : ℤ) : Prop :=
  v - observed[i.val] = differences[i.val] ∧
  (v = observed[i.val] ↔ i.val < 13) ∧
  (observed[i.val] < v ↔ 13 ≤ i.val)

/-- Includes every row and checks each signed difference, not just the first. -/
theorem exact_rows (i : Fin 22) : Row i (a i.val) :=
  let allRows := fun xs : List ℤ => ∀ j : Fin 22, Row j ((xs[j.val]?).getD 0)
  let checked : allRows (entries 0 22) :=
    (congrArg allRows first22).mpr (by decide +kernel)
  let pos : ((entries 0 22)[i.val]?).getD 0 = a i.val :=
    (entries_get 0 22 i.val i.isLt).trans (congrArg a (Nat.zero_add i.val))
  (congrArg (Row i) pos).mp (checked i)

end A279609History

#print axioms A279609History.exact_rows
