/- Adapted for Lean 4.35.0 from PrimeNumberTheoremAnd at f8f58c749d6cde8a641348fcd5e4702993651cd6.
   See PORTING.md for the source, changes, attribution and Apache-2.0 terms. -/
module

public import Mathlib.Algebra.Notation.Support

@[expose] public section

namespace Function

variable {α : Type*} [Zero α]

theorem support_id : support (id : α → α) = {0}ᶜ := by
  ext; simp

theorem support_id' {α : Type*} [Zero α] : support (fun x : α ↦ x) = {0}ᶜ :=
  support_id

end Function
