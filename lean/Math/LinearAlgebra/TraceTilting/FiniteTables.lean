module

/-!
# Exact finite checks for the trace and commutator estimates

This file uses only Lean's standard initial environment.
It implements the two enumerations in Section 5 of the trace paper.
The matrices P and Q are 4X and 4Y. For t = u/v, the denominator
matrix for X is vP + 4u I, and similarly for Y. We compare the
integer numerators after multiplication by both positive determinants.
The general matrix proofs are independent of these tests.
-/

@[expose] public section
namespace TraceTable

structure M where
  a : Int
  b : Int
  c : Int
  d : Int
  deriving BEq, DecidableEq

def M.mul (x y : M) : M :=
  ⟨x.a*y.a + x.b*y.c, x.a*y.b + x.b*y.d,
   x.c*y.a + x.d*y.c, x.c*y.b + x.d*y.d⟩

def M.tr (x : M) : Int := x.a + x.d

def M.den (x : M) (u v : Int) : M :=
  ⟨v*x.a + 4*u, v*x.b, v*x.c, v*x.d + 4*u⟩

def M.det (x : M) : Int := x.a*x.d - x.b*x.c

def M.adj (x : M) : M := ⟨x.d, -x.b, -x.c, x.a⟩

def M.complement (x : M) : M := ⟨4-x.a, -x.b, -x.c, 4-x.d⟩

def symmetric (n : Nat) (center : Int) : List M :=
  (List.range n).flatMap fun x =>
    (List.range n).flatMap fun y =>
      (List.range (2*center.toNat+1)).map fun j =>
        let h := Int.ofNat j - center
        ⟨Int.ofNat x,h,h,Int.ofNat y⟩

def testsA : List M :=
  (symmetric 5 2).filter fun x => 0 ≤ x.det && 0 ≤ x.complement.det

def testsC : List M := (symmetric 4 3).filter fun x => 0 ≤ x.det

def shifts : List (Int × Int) := [(1,7), (1,1), (11,2)]

/-- Test counts, equalities and noncommuting pairs, followed by the failure count. -/
structure Counts where
  tested : Nat
  equal : Nat
  noncommuting : Nat
  failed : Nat
  deriving DecidableEq, Repr

def zero : Counts := ⟨0,0,0,0⟩
def Counts.sum (n m : Counts) : Counts :=
  ⟨n.tested+m.tested,n.equal+m.equal,n.noncommuting+m.noncommuting,n.failed+m.failed⟩

def sum {α : Type} (xs : List α) (f : α → Counts) : Counts :=
  xs.foldl (fun n i => n.sum (f i)) zero

/-- P = 4X, Q = 4Y and B₄ = 4B. Multiplication in the order printed in (2.1).
The traces are vℓ/(16 det V) and vr/(4 det W). -/
def check (P Q B₄ : M) (u v : Int) : Counts :=
  let V := P.den u v
  let W := Q.den u v
  let left := ((P.mul P).mul V.adj |>.mul B₄).tr
  let prod := P.mul Q
  let right := (prod.mul W.adj).tr
  let lhs := left*W.det
  let rhs := 4*right*V.det
  let eq := lhs == rhs
  let valid := 0 < u && 0 < v && 0 < V.det && 0 < W.det &&
    0 ≤ lhs && lhs ≤ rhs && (eq == (prod == ⟨0,0,0,0⟩))
  ⟨1,eq.toNat,(prod != Q.mul P).toNat,(!valid).toNat⟩

def checkPair (A₄ C : M) : Counts :=
  let B₄ := A₄.complement
  let P := (C.mul A₄).mul C
  let Q := (C.mul B₄).mul C
  sum shifts fun t => check P Q B₄ t.1 t.2

def grid : Counts :=
  sum testsA fun a => sum testsC (checkPair a)

/-- Integer version of the rank-one test. The squared norm of the
commutator is computed entry by entry before checking the closed form. -/
def rankPair (p q : Int) : Counts :=
  let P : M := ⟨p*p,p*q,p*q,q*q⟩
  let Q : M := ⟨q*q,p*q,p*q,p*p⟩
  let r := p*p+q*q
  let d := 2*p*q
  let m := (p+q)*(p+q)
  let x := P.mul Q
  let y := Q.mul P
  let gap := (x.a-y.a)^2 + (x.b-y.b)^2 + (x.c-y.c)^2 + (x.d-y.d)^2
  let lhs := 24*m^3*r*P.d + r*gap
  let rhs := 12*m^3*x.tr
  let eq := lhs == rhs
  let valid := 0 < m && gap == 2*d*d*(r*r-d*d) && lhs ≤ rhs &&
    (eq == (q == 0 || q == p))
  ⟨1,eq.toNat,(x != y).toNat,(!valid).toNat⟩

def ranks : Counts :=
  sum (List.range 80) fun k =>
    sum (List.range (k+2)) fun j => rankPair (Int.ofNat (k+1)) (Int.ofNat j)

set_option maxHeartbeats 16000000 in
theorem populations : testsA.length = 45 ∧ testsC.length = 44 := by decide +kernel

set_option maxHeartbeats 50000000 in
theorem resolvent_count : grid = ⟨5940,717,2736,0⟩ := by decide +kernel

set_option maxHeartbeats 50000000 in
theorem rank_count : ranks = ⟨3320,160,3160,0⟩ := by decide +kernel
end TraceTable
