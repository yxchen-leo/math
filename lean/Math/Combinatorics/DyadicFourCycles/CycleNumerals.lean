module

public import Mathlib.Basic.Real.Basic

@[expose] public section

/- The same elementary witnesses are needed in several definitions.
Name them so that the statement and proof exports agree even when Lean
would otherwise cache a numeral proof under an earlier definition.
These instances are in scope only in the indicated definitions. -/
namespace CycleComparison.Numerals

scoped instance two : Nat.AtLeastTwo 2 := ⟨Nat.le_refl 2⟩
scoped instance four : NeZero (4 : ℕ) := ⟨Nat.succ_ne_zero 3⟩

end CycleComparison.Numerals
