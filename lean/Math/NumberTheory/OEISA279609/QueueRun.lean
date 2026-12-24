module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.NumberTheory.OEISA279609.QueueHeap
public import Math.NumberTheory.OEISA279609.NumericalTable
public import Math.NumberTheory.OEISA279609.PrimeCount

@[expose] public section

/-! The priority queue of the integer certificate. Rates are recomputed only
for the prime reinserted. The cutoff and both endpoint tests use the same
integer arithmetic as the independent calculation. -/

namespace A279609Queue
open A279609Table A279609Sieve A279609Product

def entry (p s : ℕ) : Entry :=
  let r := rate p s
  ⟨r.2, p, s, r.1⟩

/-- Balanced construction on [a, a + 2^k). -/
def seed : ℕ → ℕ → Heap
  | 0, a => if primeBit a = 1 then .node (entry a 1) [] else .empty
  | k+1, a => (seed k a).link (seed k (a + 2^k))

def initialHeap : Heap := seed 16 1

def push (x : Entry) (r : Heap) : Heap :=
  (Heap.node (entry x.p (x.p*x.s+1)) []).link r

inductive Action
  | halt
  | reject
  | emit (x : Entry) (gap : ℕ) (next : Heap)

/-- The fallback on an empty heap is rejection. At least two primes
are needed to read the second maximum. -/
def choose : Heap → Action
  | .empty => .reject
  | .node x ts =>
    if x.hi < cutoff.1 then .halt else
    match Heap.pairs ts with
    | .empty => .reject
    | .node y ys =>
      let b := max cutoff.2 y.hi
      if b < x.lo then .emit x (x.lo - b) (push x (.node y ys)) else .reject

structure Result where
  factors : List ℕ
  n : ℕ
  total : ℕ
  least : ℕ

def prepend (p gap : ℕ) (r : Result) : Result :=
  { r with factors := p :: r.factors, least := min gap r.least }

/-- Fuel limits the number of selections, not the final cutoff test.
Exhausting the fuel with a live queue, a failed guard or an inexact
division all return none. The program never reads the recorded factors. -/
def run : ℕ → Heap → ℕ → ℕ → Option Result
  | 0, h, n, s => match choose h with
    | .halt => some ⟨[], n, s, Q⟩
    | _ => none
  | k+1, h, n, s => match choose h with
    | .halt => some ⟨[], n, s, Q⟩
    | .reject => none
    | .emit x gap next =>
      if s % x.s = 0 then
        (run k next (n*x.p) (s/x.s*(x.p*x.s+1))).map (prepend x.p gap)
      else none

def enumerate (fuel : ℕ) : Option Result := run fuel initialHeap 1 1

end A279609Queue
