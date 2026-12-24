module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Support.NumberTheory.OEISA279609.RobinReduction

@[expose] public section

/-!
# The integer enclosures in the numerical table

A second calculation in Lean re-evaluates the table from the certified
list, without the Python heap. All endpoints here are nonnegative. In
particular the normalized subtraction is tested before using Nat.sub.
-/
namespace A279609Table
open A279609Product A279609Trace A279609Replay

abbrev Pair := ℕ × ℕ
def Q : ℕ := 79228162514264337593543950336

def up (a b : ℕ) := (a+b-1)/b
def rat (a b : ℕ) : Pair := (a*Q/b,up (a*Q) b)
def add (x y : Pair) : Pair := (x.1+y.1,x.2+y.2)
def sub (x y : Pair) : Pair := (x.1-y.2,x.2-y.1)
def times (x : Pair) (a b : ℕ) : Pair := (x.1*a/b,up (x.2*a) b)
def mul (x y : Pair) : Pair := (x.1*y.1/Q,up (x.2*y.2) Q)

def logSeries (z2 : Pair) : ℕ → ℕ → Pair → Pair
  | 0, _, _ => (0,1)
  | k+1, j, term => add (times term 2 (2*j+1)) (logSeries z2 k (j+1) (mul term z2))

def mant (a b : ℕ) : Pair :=
  let z := rat (a-b) (a+b)
  logSeries (mul z z) 40 0 z

def logTwo : Pair := mant 2 1

def logWith (a b j : ℕ) : Pair :=
  add (times logTwo j 1) (mant a (b <<< j))

def logq (a b : ℕ) := logWith a b (a/b).log2

def rate (p g : ℕ) : Pair :=
  let d := p*g
  let x := mant (d+1) d
  let y := logq p 1
  (x.1*Q/y.2,up (x.2*Q) y.1)

def expSeries (t : Pair) : ℕ → ℕ → Pair → Pair
  | 0, _, term => (term.1,term.2+1)
  | k+1, j, term => add term (expSeries t k (j+1) (times (mul term t) 1 j))

def sq (t : Pair) := mul t t
def expi (x : Pair) : Pair :=
  sq (sq (sq (sq (expSeries (times x 1 16) 32 1 (Q,Q)))))

def hBlock : ℕ → ℕ → Pair
  | 0, b => rat 1 (b+1)
  | k+1, b => add (hBlock k b) (hBlock k (b+2^k))

def h : ℕ → Pair
  | 0 => (0,0)
  | n+1 => add (h n) (rat 1 (n+1))

def gamma : Pair := (45731132049374033313235535117,45732340965970369729474039932)
def cutoff : Pair := rate 65536 1
def margin : ℕ := 207516212545245383375996374
def separation : ℕ := 987584540354195445

def normalized (n s j : ℕ) : Pair :=
  let r := add gamma (0,up Q n)
  let H := if n ≤ 5040 then h n else add (logWith n 1 j) r
  let w := if n ≤ 5040 then times (expi H) 1 n else expi r
  let L := ((logq H.1 Q).1,(logq H.2 Q).2)
  let B := add (times H 1 n) (mul w L)
  let S := rat s n
  if B.1 < S.2 then (0,0) else sub B S

structure Row where
  n : ℕ
  s : ℕ
  p : ℕ
  lo : ℕ
  hi : ℕ

def first : Row := ⟨12,28,2,(rate 2 3).1,(normalized 12 28 3).2⟩

def audit : Row → List ℕ → List ℕ → Bool
  | _, [], _ => true
  | _, _::_, [] => false
  | a, p::ps, c::cs =>
    let g := geom p (c%32)
    let n := a.n*p
    let s := a.s/g*(p*g+1)
    let r := rate p g
    let j := idx c / resolution n
    let d := normalized n s j
    a.p != p && r.1 ≥ cutoff.2 + separation && a.lo ≥ r.2 + separation &&
      (1 <<< j) ≤ n && n < (1 <<< (j+1)) &&
      d.1 ≥ up a.hi p + margin &&
      audit ⟨n,s,p,r.1,d.2⟩ ps cs

/-- Reconstruct the integer and the divisor sum at a chunk boundary. -/
def advanceRows : Row → List ℕ → List ℕ → Row
  | a, [], _ => a
  | a, _::_, [] => a
  | a, p::ps, c::cs =>
    let g := geom p (c%32)
    let n := a.n*p
    let s := a.s/g*(p*g+1)
    let d := normalized n s (idx c / resolution n)
    advanceRows ⟨n,s,p,(rate p g).1,d.2⟩ ps cs

def before (i : ℕ) := advanceRows first ((multipliers.drop 2).take i) codes

def chunk (i : ℕ) : Bool :=
  let b := i*512
  audit (before b) (((multipliers.drop 2).drop b).take 512) (codes.drop b)

/-- The first three products and the sole fallback comparison. -/
theorem initial :
    let x := normalized 2 3 1
    let y := normalized 6 12 2
    let z := normalized 12 28 3
    (rate 2 1).1 ≥ (rate 3 1).2 + separation ∧
    (rate 3 1).1 ≥ (rate 2 3).2 + separation ∧
    (rate 2 3).1 ≥ cutoff.2 + separation ∧
    y.1 ≥ up x.2 3 + margin ∧
    z.1 ≤ up y.2 2 ∧ 6*y.2/Q = 0 ∧ 12*z.1/Q = 0 := by
  decide +kernel

set_option maxRecDepth 22000 in
set_option maxHeartbeats 10000000 in
/-- The reported minima are attained at the last selection. -/
theorem terminal :
    let a := before 6660
    let d := normalized (a.n*2) (a.s/524287*1048575) 94623
    a.n*2 = endpoint ∧ (multipliers.drop 6662 = [2]) ∧
    (rate 2 524287).1 - cutoff.2 = separation ∧
    d.1 - up a.hi 2 = margin ∧
    logWith endpoint 1 94623 =
      (5196401592132500701907068125194283,5196401592132500701907068129452362) := by
  decide +kernel

set_option maxRecDepth 22000 in
set_option maxHeartbeats 15000000 in
theorem constants :
    Q = 2^96 ∧
    gamma = ((hBlock 16 0).1 - (logq 65537 1).2,(hBlock 16 0).2 - (logq 65536 1).1) ∧
    margin * 10000 > 24 * Q ∧ 0 < separation ∧
    (multipliers.drop 2).length = 6661 ∧ 6661 ≤ codes.length := by
  decide +kernel

-- Keep each kernel reduction bounded in size even on smaller machines.
set_option maxRecDepth 26000
set_option maxHeartbeats 150000000

private theorem row0 : chunk 0 = true := by decide +kernel
private theorem row1 : chunk 1 = true := by decide +kernel
private theorem row2 : chunk 2 = true := by decide +kernel
private theorem row3 : chunk 3 = true := by decide +kernel
private theorem row4 : chunk 4 = true := by decide +kernel
private theorem row5 : chunk 5 = true := by decide +kernel
private theorem row6 : chunk 6 = true := by decide +kernel
private theorem row7 : chunk 7 = true := by decide +kernel
private theorem row8 : chunk 8 = true := by decide +kernel
private theorem row9 : chunk 9 = true := by decide +kernel
private theorem row10 : chunk 10 = true := by decide +kernel
private theorem row11 : chunk 11 = true := by decide +kernel
private theorem row12 : chunk 12 = true := by decide +kernel
private theorem row13 : chunk 13 = true := by decide +kernel

theorem all_rows : ∀ i : Fin 14, chunk i.val = true := by
  intro i
  fin_cases i
  · exact row0
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6
  · exact row7
  · exact row8
  · exact row9
  · exact row10
  · exact row11
  · exact row12
  · exact row13

end A279609Table

#print axioms A279609Table.initial
#print axioms A279609Table.constants
#print axioms A279609Table.terminal
#print axioms A279609Table.all_rows
