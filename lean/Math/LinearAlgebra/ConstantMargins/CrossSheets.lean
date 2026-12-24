module

public import Math.LinearAlgebra.ConstantMargins.Support
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.BigOperators

/-!
# Two copies joined at a single matrix entry

Rows and columns are indexed by a sheet and a base index. At (r,c) only,
the two nonzero blocks change places. The resulting table has the same
margin. We number the sheets by Bool to make the switch explicit.
-/

@[expose] public section
noncomputable section
namespace Margin.Cross
open Finset
set_option autoImplicit false

variable {k m n : ℕ}
variable {B : Fin k → Fin k → ℕ}


abbrev Cell (k : ℕ) := Fin k × Fin k
abbrev Table (k : ℕ) := Fin k → Fin k → ℕ
abbrev Box (k m : ℕ) := Fin k → Fin k → Fin (m+1)

/-- Use the original numeric order in statements about the lift. -/
def label (k : ℕ) : Bool × Fin k ≃ Fin (2*k) :=
  Fintype.equivOfCardEq (by simp)

/-- Only the selected entry joins opposite sheets. -/
def wire (e : Cell k) (b : Bool) (i j : Fin k) : Bool :=
  if (i,j) = e then !b else b

theorem wire_twice (e : Cell k) (b : Bool) (i j : Fin k) :
    wire e (wire e b i j) i j = b := by
  unfold wire
  split <;> simp

theorem wire_eq (e : Cell k) (a b : Bool) (i j : Fin k) :
    a = wire e b i j ↔ b = wire e a i j := by
  constructor
  · intro h
    rw [h,wire_twice]
  · intro h
    rw [h,wire_twice]

def stitch {V : Type} [Zero V] (e : Cell k) (A : Bool → Fin k → Fin k → V)
    (u v : Fin (2*k)) : V :=
  let p := (label k).symm u
  let q := (label k).symm v
  if q.1 = wire e p.1 p.2 q.2 then A p.1 p.2 q.2 else 0

def lift (e : Cell k) (B : Table k) : Table (2*k) := stitch e (fun _ => B)

theorem stitch_at {V : Type} [Zero V] (e : Cell k) (A : Bool → Fin k → Fin k → V)
    (a b : Bool) (i j : Fin k) :
    stitch e A (label k (a,i)) (label k (b,j)) =
      if b = wire e a i j then A a i j else 0 := by
  simp only [stitch,Equiv.symm_apply_apply]

theorem sum_labels {R : Type} [AddCommMonoid R] (f : Fin (2*k) → R) :
    ∑ x, f x = ∑ i : Fin k, ∑ a : Bool, f (label k (a,i)) := by
  rw [← Equiv.sum_comp (label k) f,Fintype.sum_prod_type,sum_comm]

theorem prod_labels {R : Type} [CommMonoid R] (f : Fin (2*k) → R) :
    ∏ x, f x = ∏ a : Bool, ∏ i : Fin k, f (label k (a,i)) := by
  rw [← Equiv.prod_comp (label k) f,Fintype.prod_prod_type]

theorem lift_margins (e : Cell k) (hb : hasMargins n B) : hasMargins n (lift e B) := by
  constructor
  · intro u
    obtain ⟨⟨a,i⟩,rfl⟩ := (label k).surjective u
    rw [sum_labels]
    simp only [lift,stitch_at,sum_ite_eq',mem_univ,ite_true]
    exact hb.1 i
  · intro v
    obtain ⟨⟨b,j⟩,rfl⟩ := (label k).surjective v
    rw [sum_labels]
    simp only [lift,stitch_at,wire_eq e b,sum_ite_eq',mem_univ,ite_true]
    exact hb.2 j

end Margin.Cross
