module

public import Math.Geometry.LobeTriangles.CoverTotals

/-!
# Numerical margins in the finite cover

A lower bound for each corner is required at both possible apex
heights. When both middle masses are positive we also check two
cross products. A side trial needs only one score.
-/

@[expose] public section
noncomputable section
namespace Lobe.Dual.Survey.Inventory
open Real

variable {i j s : Bool}

def cornersGT (b : Rule) (z : Box) (i j : Bool) : Prop :=
  167/10^12 < b.score i j z.s.v z.t.v ∧ 167/10^12 < b.score i j z.s.v z.T.v ∧
  167/10^12 < b.score i j z.S.v z.t.v ∧ 167/10^12 < b.score i j z.S.v z.T.v

def checkCorners (b : Rule) (z : Box) (i j : Bool) : Bool :=
  let low := V.num 167/V.num (10^12)
  V.lt low (b.scoreV i j z.s z.t) && V.lt low (b.scoreV i j z.s z.T) &&
  V.lt low (b.scoreV i j z.S z.t) && V.lt low (b.scoreV i j z.S z.T)

theorem corners_sound {b : Rule} {z : Box} (h : checkCorners b z i j) :
    cornersGT b z i j := by
  simp only [checkCorners,Bool.and_eq_true] at h
  simpa only [cornersGT,Rule.scoreV_eq,V.div_v,V.num_v,Nat.cast_pow,Nat.cast_ofNat]
    using And.intro (V.lt_of h.1.1.1) (And.intro (V.lt_of h.1.1.2)
      (And.intro (V.lt_of h.1.2) (V.lt_of h.2)))

def ratiosGT (x : Sample) (z : Box) (i j : Bool) : Prop :=
  let a := blend x.p x.l x.r z.mid z.y x.e
  let b := blend x.p x.l x.r z.mid z.Y x.E
  546/10^7 < b.u.v*x.e.v-a.u.v*x.E.v ∧
  545/10^7 < a.v.v*x.E.v-b.v.v*x.e.v ∧ cornersGT a z i j ∧ cornersGT b z i j

def checkMid (x : Sample) (z : Box) (i j : Bool) : Bool :=
  let a := blend x.p x.l x.r z.mid z.y x.e
  let b := blend x.p x.l x.r z.mid z.Y x.E
  V.lt (V.num 546/V.num (10^7)) (b.u*x.e-a.u*x.E) &&
  V.lt (V.num 545/V.num (10^7)) (a.v*x.E-b.v*x.e) &&
  checkCorners a z i j && checkCorners b z i j

theorem mid_sound {x : Sample} {z : Box} (h : checkMid x z i j) :
    ratiosGT x z i j := by
  simp only [checkMid,Bool.and_eq_true] at h
  simpa only [ratiosGT,V.div_v,V.mul_v,V.sub_v,V.num_v,Nat.cast_pow,Nat.cast_ofNat]
    using And.intro (V.lt_of h.1.1.1) (And.intro (V.lt_of h.1.1.2)
      (And.intro (corners_sound h.1.2) (corners_sound h.2)))

def sideGT (x : Sample) (z : Box) (i j : Bool) : Prop :=
  let b := blend x.p x.l x.r z.y z.y 0
  147/10^7 < b.level i j z.s.v z.T.v + b.u.v*(log (x.l.v-z.S.v)-log (z.Y.v-z.S.v)) +
    b.v.v*(log (x.r.v-z.S.v)-log (z.Y.v-z.S.v))

def checkSide (x : Sample) (z : Box) (i j : Bool) : Bool :=
  let b := blend x.p x.l x.r z.y z.y 0
  V.lt (V.num 147/V.num (10^7))
    (b.levV i j z.s z.T + b.u*((x.l-z.S).ln-(z.Y-z.S).ln) +
      b.v*((x.r-z.S).ln-(z.Y-z.S).ln))

theorem side_sound {x : Sample} {z : Box} (h : checkSide x z i j) :
    sideGT x z i j := by
  unfold checkSide at h
  simpa only [sideGT,Rule.levV_eq,V.div_v,V.add_v,V.mul_v,V.sub_v,V.ln_v,V.num_v,
    Nat.cast_pow,Nat.cast_ofNat] using V.lt_of h

def margins (i j s : Bool) : ℕ → ℕ → Box → Prop
  | 0,_,_ => False
  | k+1,n,z =>
    let d := Nat.land n 3
    if Nat.beq d 0 then
      if Nat.beq (Nat.land n 4) 0 then True else
      let x := hint (Nat.shiftRight n 3)
      if s then sideGT x z i j else ratiosGT x z i j
    else
      let b := Nat.shiftRight n 16
      let c := Nat.shiftRight b (Nat.land (Nat.shiftRight n 2) 16383)
      margins i j s k b (child z d false) ∧ margins i j s k c (child z d true)

def checkMargins (i j s : Bool) : ℕ → ℕ → Box → Bool
  | 0,_,_ => false
  | k+1,n,z =>
    let d := Nat.land n 3
    if Nat.beq d 0 then
      if Nat.beq (Nat.land n 4) 0 then true else
      let x := hint (Nat.shiftRight n 3)
      if s then checkSide x z i j else checkMid x z i j
    else
      let b := Nat.shiftRight n 16
      let c := Nat.shiftRight b (Nat.land (Nat.shiftRight n 2) 16383)
      checkMargins i j s k b (child z d false) && checkMargins i j s k c (child z d true)

theorem margins_sound {k n : ℕ} {z : Box} (h : checkMargins i j s k n z) :
    margins i j s k n z := by
  induction k generalizing n z with
  | zero => simp [checkMargins] at h
  | succ k ih =>
    simp only [checkMargins] at h
    simp only [margins]
    split at h <;> rename_i he
    · rw [ite_eq_left he]
      split at h <;> rename_i ht
      · rw [ite_eq_left ht]
        trivial
      rw [ite_eq_right ht]
      split at h <;> rename_i hs
      · rw [ite_eq_left hs]
        exact side_sound h
      rw [ite_eq_right hs]
      exact mid_sound h
    rw [ite_eq_right he]
    exact ⟨ih (Bool.and_eq_true .. |>.mp h).1,ih (Bool.and_eq_true .. |>.mp h).2⟩

def blockMargins (a : Block i j s) := margins i j s a.d a.n (route (start i j s) a.h a.p)
def blockTest (a : Block i j s) := checkMargins i j s a.d a.n (route (start i j s) a.h a.p)

theorem tested (a : Block i j s) (h : blockTest a) : blockMargins a :=
  margins_sound h

def tableTest (xs : List (Block i j s)) := xs.all blockTest

theorem table_sound {xs : List (Block i j s)} (h : tableTest xs) :
    ∀ a ∈ xs, blockMargins a := by
  exact fun a ha => tested a (List.all_eq_true.mp h a ha)

theorem append_tests {xs ys : List (Block i j s)}
    (hx : tableTest xs) (hy : tableTest ys) : tableTest (xs ++ ys) := by
  simp only [tableTest] at *
  rw [List.all_append,hx,hy]
  rfl

theorem empty_test : tableTest ([] : List (Block i j s)) := rfl

theorem cons_test {a : Block i j s} {xs : List (Block i j s)}
    (ha : blockTest a) (hx : tableTest xs) : tableTest (a :: xs) := by
  simp only [tableTest,List.all_cons,Bool.and_eq_true]
  exact ⟨ha,hx⟩

end Lobe.Dual.Survey.Inventory
end
