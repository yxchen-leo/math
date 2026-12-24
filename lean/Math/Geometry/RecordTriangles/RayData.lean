module

public import Mathlib.Data.Nat.Pairing
public import Mathlib.Data.Nat.Dist
public import Mathlib.Data.Int.GCD
public import Mathlib.Data.List.Sort
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Data.Nat.GCD.Basic

@[expose] public section
/-! Data from the determinant enumeration of @para1lel, adapted for
the standalone project. See NOTICE for source and license. -/
namespace A372916Box


-- The raw list and the table restate the private definitions of
-- @para1lel in reductions/oeis-a372916.R1.lean.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/297652
def raw (n : ℕ) : List (List ℕ) :=
  ((List.range n).flatMap fun i =>
      let p := i + 1
      (List.range (n+1)).flatMap fun q =>
        let g := Nat.gcd p q
        let u := p / g
        let v := q / g
        let d := 2*n / g
        let a := ((-((d : ℤ) * Nat.gcdB u v)) % (u : ℤ)).toNat
        let b := (v*a+d) / u
        (List.range (n / max u v + 1)).filterMap fun k =>
          let x := a + k*u
          let y := b + k*v
          if g ∣ 2*n ∧ x ≤ n ∧ y ≤ n then
            some ([p^2+q^2,x^2+y^2,(p.dist x)^2+(q.dist y)^2].insertionSort (· ≤ ·))
          else none)

def table : List ℕ :=
  [0, 0, 2, 4, 9, 10, 25, 22, 38, 49, 56, 56,
   111, 71, 119, 141, 153, 126, 249, 166, 244, 299, 279, 244,
   463, 288, 361, 489, 517, 373, 677, 436, 626, 719, 620, 665,
   1078, 604, 811, 936, 1000, 749, 1444, 842, 1221, 1384, 1173, 1016,
   1871, 1261, 1393, 1597, 1566, 1259, 2328, 1566, 2145, 2065, 1790, 1596,
   2898, 1662, 2111, 3006, 2507, 2017, 3392, 2048, 2688, 3023, 3137, 2296,
   4471, 2388, 2920, 3583, 3497, 3387, 4409, 2842, 4027, 4462, 3575, 3160,
   6210, 3435, 4021, 4644, 5043, 3587, 6523, 4362, 5067, 5401, 4805, 4509,
   7511, 4242, 5985, 7088, 5980, 4602, 7510, 4838, 6512, 7986]


def rayCount (n : ℕ) := (raw n).toFinset.card

def recordList : List ℕ :=
  [0,2,3,4,5,6,8,9,10,12,14,15,16,18,21,24,27,28,30,33,36,42,48,54,60,63,66,72,84,90,96,105]

def StrictRecord (n : ℕ) : Prop := ∀ i < n, rayCount i < rayCount n

end A372916Box
