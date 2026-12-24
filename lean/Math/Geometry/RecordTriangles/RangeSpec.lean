module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Geometry.RecordTriangles.RayData
public import Math.Geometry.RecordTriangles.DivData
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Data.Finset.Prod
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

@[expose] public section
namespace OMA.R_oeis_a372916_R1_H2_R1

open A372916Box (rayCount)
open LatticeDivisors (S Witness)

/- Common input functions for the geometric bounds and finite sieve.
D selects the first applicable correction, with 5 taking priority. -/
abbrev clean (n : ℕ) := ∀ p ∈ n.primeFactors, p%4 ≠ 1
def D (n : ℕ) := if 5 ∣ n then 5 else if 13 ∣ n then 13 else 1
def J (p r : ℕ) :=
  (((Finset.Icc 1 r) ×ˢ (Finset.range (r+1))).filter fun z =>
    Nat.Coprime z.1 z.2 ∧
    (p = 1 ∨ if p = 5 then max (2*z.1+z.2) (z.1+2*z.2) ≤ r
     else max (3*z.1+2*z.2) (2*z.1+3*z.2) ≤ r)).card
def C (p n : ℕ) := ∑ g ∈ (2*n/p).divisors, g * J p (n/g)
def U (n : ℕ) := C 1 n - if D n = 1 then 0 else C (D n) n
def H (n : ℕ) := ∑ g ∈ (2*n).divisors.filter clean, 2*n/g

-- Count primitive directions in index 2n lattices, correcting for
-- rotations above 5 or 13. When D exhausts the split part there
-- are no further rotations. H is the lattice term and the number
-- of isosceles classes is bounded by the number of divisors of n^2.
def H1 : Prop :=
  ∀ n : ℕ, 3 ≤ n →
    2*rayCount n + H n ≤ U n + 1 + (n^2).divisors.card ∧
    (clean (n / D n) → U n + 1 ≤ 2*rayCount n + H n)

-- Finite sieve of coprime points in three polygons, using only divisor
-- sums and rational-prime data. No triangle enumeration in this step.
def H2 : Prop :=
  ∀ n : ℕ, 106 ≤ n → n ≤ 5000000 → ¬ 6 ∣ n →
    ∃ m : ℕ, 3 ≤ m ∧ m < n ∧ 6 ∣ m ∧ clean (m / D m) ∧
      U n + (n^2).divisors.card + H m < U m + H n

-- Uniform main term for twice the number of classes. One may take
-- w n = sigma_{-1}((2n)_0) G(split(2n)) / zeta(2) with G the averaged
-- area factor. Error 1/40 follows by the lattice discrepancy bound.
-- The second inequality controls replacing s by a multiple of u.
def H3 : Prop :=
  ∃ w : ℕ → ℝ,
    (∀ n : ℕ, 3 ≤ n → 9/10 ≤ w n ∧
      |(2:ℝ)*rayCount n - (n:ℝ)^2*w n| ≤ (max 5000000 (n:ℝ))^2/40) ∧
    ∀ b s v u k : ℕ, 0 < b → 0 < s → 0 < v → 0 < k →
      u ∈ ([2,3,4,6,8,16] : List ℕ) → u ∣ k → Nat.Coprime u (b*s*v) →
      w (b*s*v) * S (b*u) * s ≤ w (b*k*v) * S (b*s) * u

-- A divisor certificate. Use a prime factor >= 37 if one exists.
-- Otherwise cover the smooth integers by a finite divisibility tree,
-- where q=b*s is an initial divisor, n=q*v and k=u*floor(s/u).
def H4 : Prop :=
  ∀ n : ℕ, 5000000 ≤ n → ¬ 6 ∣ n → Witness n

/-- A larger class count at a positive, earlier multiple of six. -/
def Earlier (n : ℕ) : Prop :=
  ∃ m : ℕ, 0 < m ∧ m < n ∧ 6 ∣ m ∧ rayCount n < rayCount m

end OMA.R_oeis_a372916_R1_H2_R1
