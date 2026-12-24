module

/-!
# A fraction-free sign check for a skew Hilbert section

The coefficient vector is stored from the constant term upwards, with
real and imaginary parts in the integers. Every division is checked by
multiplication before passing to the next row.
-/

@[expose] public section

namespace HilbertEdge.FiniteSigns

abbrev G := Int × Int

def flux (L j : Nat) : List G → G
  | [] => (0,0)
  | z::l =>
    let f := flux L (j+1) l
    let q := (L / j : Nat)
    (f.1 - z.2*q, f.2 + z.1*q)

def mix (e : Int) (b v w : G) : G :=
  (e*v.1 - b.1*w.1 - b.2*w.2, e*v.2 + b.1*w.2 - b.2*w.1)

def quot (d : Int) (z : G) : G := (z.1/d, z.2/d)

def exactAt (d : Int) (z : G) :=
  z.1 == d*(quot d z).1 && z.2 == d*(quot d z).2

def combine (e : Int) (b : G) (l : List G) :=
  List.zipWith (mix e b) ((0,0) :: l) (l.reverse ++ [(0,0)])

def nextMinor (e : Int) (b : G) := e*e - b.1*b.1 - b.2*b.2

def verify (L : Nat) (positive : Bool) : Nat → Int → Int → List G → Bool
  | 0, _, e, _ => if positive then decide (0 < e) else decide (e < 0)
  | n+1, d, e, l =>
    let b := flux L 1 l
    let u := nextMinor e b
    let t := combine e b l
    decide (0 < e) && (u == d*(u/d)) && t.all (exactAt d) &&
      verify L positive n e (u/d) (t.map (quot d))

def test (k L D : Nat) (positive : Bool) :=
  (List.range k).all (fun i => L % (i+1) == 0) &&
    verify L positive k 1 D [(1,0)]

end HilbertEdge.FiniteSigns
