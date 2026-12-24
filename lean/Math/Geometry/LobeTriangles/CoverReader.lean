module

/-!
# Counts for the finite cover in Section 8.1

This reader is independent of the test for the geometric inequalities.
It rejects an exhausted depth, a zero trial width and an inconsistent
lower-subtree length. A block must have no remaining nonzero bits.
The root routes are checked with a base-eight stack. A leading one
keeps the length even when some of the initial digits are zero.
-/

@[expose] public section

namespace Lobe.Dual.Survey.Inventory

structure TreeCount where
  bits : Nat
  trials : Nat
  central : Nat

/-- A three-bit leaf is a central test. An explicit leaf has a further
sixteen header bits, six signed numbers, two weights, a table flag and
four indices of length four or ten. -/
def decode : Nat → Nat → Option TreeCount
  | 0, _ => none
  | d+1, n =>
    if Nat.beq (Nat.land n 3) 0 then
      if Nat.beq (Nat.land n 4) 0 then some ⟨3,0,1⟩ else
      let w := Nat.land (Nat.shiftRight n 3) 31
      let e := Nat.land (Nat.shiftRight n 13) 63
      let last := 19 + 6*w + 2*e
      let code := if Nat.beq (Nat.land (Nat.shiftRight n last) 1) 0 then 40 else 16
      if Nat.beq w 0 then none else some ⟨last+1+code,1,0⟩
    else
      let lo := Nat.land (Nat.shiftRight n 2) 16383
      match decode d (Nat.shiftRight n 16) with
      | none => none
      | some l =>
        if Nat.beq l.bits lo then
          match decode d (Nat.shiftRight n (16+lo)) with
          | none => none
          | some u =>
            some ⟨16+lo+u.bits,l.trials+u.trials,l.central+u.central⟩
        else none

/-- Combine sibling roots only when their digits are one of (0,1),
(2,3), (4,5) and their parents agree. -/
def insertRoute (z : Nat) : List Nat → List Nat
  | [] => [z]
  | v::vs =>
    if Nat.ble 8 v && Nat.ble (Nat.land v 7) 4 &&
        Nat.beq (Nat.land v 1) 0 && Nat.beq (v+1) z then
      insertRoute (Nat.shiftRight v 3) vs
    else z :: v :: vs

structure Counts where
  blocks : Nat
  explicitTrials : Nat
  central : Nat
deriving DecidableEq

def Counts.plus (p q : Counts) : Counts :=
  ⟨p.blocks+q.blocks,p.explicitTrials+q.explicitTrials,p.central+q.central⟩

structure Reading where
  totals : Counts
  stack : List Nat

def beginCount : Reading := ⟨⟨0,0,0⟩,[]⟩

def tally (d n h p : Nat) (r : Reading) : Option Reading :=
  let base := Nat.shiftLeft 1 (3*h)
  if Nat.ble base p then none else
  match decode d n with
  | none => none
  | some t =>
    if Nat.beq (Nat.shiftRight n t.bits) 0 then
      some ⟨r.totals.plus ⟨1,t.trials,t.central⟩,insertRoute (base+p) r.stack⟩
    else none

def finish (r : Reading) : Option Counts :=
  if r.stack == [1] then some r.totals else none

end Lobe.Dual.Survey.Inventory
