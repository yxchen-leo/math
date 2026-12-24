module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.Subadditive
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FinCases
public import Mathlib.Combinatorics.Hall.Basic
public import Mathlib.Topology.Order.LiminfLimsup
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section
/- Shared rational functions for the profile identity. -/

namespace CoverMass
set_option autoImplicit false

/-- One factorial ratio in the coefficient. -/
def factor (n d : ℕ) : ℚ := ((n-d).factorial : ℚ) / d.factorial

variable {I : Type*} [Fintype I]

/-- The coefficient for an arbitrary finite set of entries. -/
def coeff (k n : ℕ) (d : I → ℕ) : ℚ :=
  (n.factorial : ℚ) ^ (2*(k : ℤ)-(k : ℤ)^2) * ∏ i, factor n (d i)

end CoverMass

/- The two problem definitions below adapt @caprest's statement for mo-198423
   at lefttosolve2/open-math-agents, commit 7a565c6b4cad04e0ae5bdeca9ca0a252ec228be6.
   Changes include the namespace, documentation and local use of Classical.
   See UPSTREAM-NOTICE.txt and the repository NOTICE. -/
namespace Margin
open Finset
set_option autoImplicit false

/-- Every row and every column has the same prescribed sum. -/
def hasMargins {k : ℕ} (m : ℕ) (A : Fin k → Fin k → ℕ) : Prop :=
  (∀ i, (∑ j, A i j) = m) ∧ ∀ j, (∑ i, A i j) = m

/-- Matrices dominated by B with the given common margin. -/
noncomputable def lowerMatrices {k : ℕ} (m : ℕ) (B : Fin k → Fin k → ℕ) :
    Finset (Fin k → Fin k → Fin (m + 1)) :=
  open scoped Classical in
    Finset.univ.filter fun A =>
      hasMargins m (fun i j => (A i j).val) ∧ ∀ i j, (A i j).val ≤ B i j

variable {k m n : ℕ}

/-- The entries of a bounded matrix, regarded as natural numbers. -/
def entries (A : Fin k → Fin k → Fin (m+1)) : Fin k → Fin k → ℕ :=
  fun i j => (A i j).val

/-- One summand in the unnormalized question. -/
def weight (m n : ℕ) (B : Fin k → Fin k → ℕ) (A : Fin k → Fin k → Fin (m+1)) : ℚ :=
  ∏ i, ∏ j, ((B i j).choose (A i j).val : ℚ) / ((n-B i j).choose (m-(A i j).val) : ℚ)

/-- The sum on the right of the catalogue's lower bound. -/
noncomputable def total (m n : ℕ) (B : Fin k → Fin k → ℕ) : ℚ :=
  ∑ A ∈ lowerMatrices m B, weight m n B A

/-- The coefficient c(B) of (1.3), indexing entries by pairs. -/
def coeff (n : ℕ) (B : Fin k → Fin k → ℕ) : ℚ :=
  CoverMass.coeff k n (fun ij : Fin k × Fin k => B ij.1 ij.2)

/-- The coefficient convolution for a split at m. -/
noncomputable def convolution (m n : ℕ) (B : Fin k → Fin k → ℕ) : ℚ :=
  ∑ A ∈ lowerMatrices m B, coeff m (entries A) *
    coeff (n-m) (fun i j => B i j - (A i j).val)

/-- All matrices with the specified margins, each encoded once. -/
noncomputable def matrices (k n : ℕ) : Finset (Fin k → Fin k → Fin (n+1)) :=
  lowerMatrices n (fun _ _ => n)

/-- The monomial of the given exponent matrix at X. -/
noncomputable def monomial (X : Fin k → Fin k → ℝ) (B : Fin k → Fin k → ℕ) : ℝ :=
  ∏ i, ∏ j, X i j ^ B i j

/-- Evaluate the finite polynomial of (1.3). -/
noncomputable def evaluate (n : ℕ) (X : Fin k → Fin k → ℝ) : ℝ :=
  ∑ B ∈ matrices k n, (coeff n (entries B) : ℝ) * monomial X (entries B)

/-- Entry at (i,j) in n times the permutation matrix of p. -/
def scaled (p : Equiv.Perm (Fin k)) (n : ℕ) (i j : Fin k) : ℕ :=
  if j = p i then n else 0

/-- A permutation is supported when all its chosen entries are nonzero. -/
def supports (X : Fin k → Fin k → ℝ) (p : Equiv.Perm (Fin k)) : Prop :=
  ∀ i, X i (p i) ≠ 0

/-- A coefficient inequality on the support with its equality criterion. -/
def sharp (m n : ℕ) (X : Fin k → Fin k → ℝ) : Prop :=
  ∀ B : Fin k → Fin k → ℕ, hasMargins n B → monomial X B ≠ 0 →
    coeff n B ≤ convolution m n B ∧
      (coeff n B = convolution m n B ↔ ∃ p, B = scaled p n)

/-- The degree-n root, used only at positive n in the limit and tail statements. -/
noncomputable def degreeRoot (X : Fin k → Fin k → ℝ) (n : ℕ) : ℝ :=
  evaluate n X ^ (n : ℝ)⁻¹

end Margin

/- Statement comparison only. This file is compiled separately from Solution.
   It contains no proof relied upon by any other local module. -/
set_option autoImplicit false

namespace MatchingSlot

theorem contract (p q A B C D L : ℝ) (hp : 0 < p) (hq : 0 < q) (hpq : p + q = 1)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C) (hd : 0 ≤ D) (h : A * D ≤ B * C)
    (bound : ∀ x y : ℝ, 0 < x → 0 < y →
      L * (x ^ p * y ^ q) ≤ A + B*x + C*y + D*x*y) :
    L ≤ B/p + C/q := by
  sorry

end MatchingSlot

namespace ForestCharge
open Finset

theorem component {I : Type*} (s : Finset I) (x : I → ℝ) (a b : ℕ)
    (ha : 0 < a) (hc : s.card ≤ a*b)
    (hs : ∑ i ∈ s, x i ≤ (a : ℝ)) (ht : ∑ i ∈ s, x i ≤ (b : ℝ)) :
    ∑ i ∈ s, (2*x i - (x i)^2) ≤ (a : ℝ)+b-1 := by
  sorry

theorem residual (w selected x : ℕ → ℝ) (hw : Antitone w) (n : ℕ)
    (hw₀ : 0 ≤ w n) (hp : ∀ t ≤ n,
      (∑ i ∈ range t, (2*x i - (x i)^2)) ≤ ∑ i ∈ range t, selected i) :
    (∑ i ∈ range n, w i*(1-selected i)) ≤
      ∑ i ∈ range n, w i*(1-x i)^2 := by
  sorry

theorem four_rows (L u : ℝ) (A B : Fin 4 → ℝ)
    (h : ∀ r, L ≤ u + A r + ((∑ i, B i)-B r)) :
    4*L ≤ ∑ i, (u + A i + 3*B i) := by
  sorry

theorem curvature (r m t l : ℝ) (hm : r ≤ m) (ht : 0 < t) (hl : l ≤ 7/10) :
    0 < -3*r + (15-18*l)*t + m^2 / t := by
  sorry

end ForestCharge

namespace CoverMass
open Finset
variable {I : Type*} [Fintype I]

theorem profile (k m n : ℕ) (a b : I → ℕ) (hm : m ≤ n)
    (hab : ∀ i, a i ≤ b i) (hma : ∀ i, a i ≤ m)
    (h : ∀ i, m-a i ≤ n-b i) :
    coeff k m a * coeff k (n-m) (fun i => b i-a i) / coeff k n b =
      (n.choose m : ℚ) ^ ((k : ℤ)^2-2*(k : ℤ)) *
        ∏ i, ( (b i).choose (a i) : ℚ) / ((n-b i).choose (m-a i) : ℚ) := by
  sorry

end CoverMass

namespace TailLimit
open Filter Set Topology

theorem log_limit (P : ℕ → ℝ) (L : ℕ) (hL : 0 < L) (h : ℝ) (hh : 0 < h)
    (lo : ∀ n : ℕ, L ≤ n → h^n ≤ P n)
    (hi : ∀ i j, L ≤ i → L ≤ j → P (i+j) ≤ P i * P j) :
    Tendsto (fun n : ℕ => Real.log (P n) / n) atTop
      (𝓝 (sInf ((fun n : ℕ => Real.log (P n) / n) '' Ici L))) := by
  sorry

end TailLimit

namespace Margin
open Finset
set_option autoImplicit false

variable {k m n l : ℕ}
variable {B : Fin k → Fin k → ℕ} {X : Fin k → Fin k → ℝ}

theorem positiveDenom (hm : m ≤ n) (h : hasMargins n B) {A : Fin k → Fin k → Fin (m+1)}
    (ha : A ∈ lowerMatrices m B) (i j : Fin k) :
    0 < (n - B i j).choose (m - (A i j).val) := by
  sorry

theorem symmetric (hm : m ≤ n) (hb : hasMargins n B) :
    total m n B = total (n-m) n B := by
  sorry

theorem profileSum (hm : m ≤ n) (h : hasMargins n B) :
    convolution m n B / coeff n B =
      (n.choose m : ℚ) ^ ((k : ℤ)^2 - 2*(k : ℤ)) * total m n B := by
  sorry

theorem comparison (hm : m ≤ n) (h : hasMargins n B) :
    (n.choose m : ℚ) ^ (2*(k : ℤ) - (k : ℤ)^2) ≤ total m n B ↔
    coeff n B ≤ convolution m n B := by
  sorry

theorem unique_matrix (A : Fin k → Fin k → ℕ) (ha : hasMargins m A) (hab : ∀ i j, A i j ≤ B i j) :
    ∃! U : Fin k → Fin k → Fin (m+1), U ∈ lowerMatrices m B ∧ entries U = A := by
  sorry

theorem expansion (m l : ℕ) (X : Fin k → Fin k → ℝ) :
    evaluate m X * evaluate l X =
    ∑ B ∈ matrices k (m+l), (convolution m (m+l) (entries B) : ℝ) *
      monomial X (entries B) := by
  sorry

theorem pointwise (m l : ℕ) (X : Fin k → Fin k → ℝ) (hx : ∀ i j, 0 ≤ X i j)
    (h : ∀ B : Fin k → Fin k → ℕ, hasMargins (m+l) B → monomial X B ≠ 0 →
      ((m+l).choose m : ℚ) ^ (2*(k : ℤ) - (k : ℤ)^2) ≤ total m (m+l) B) :
    evaluate (m+l) X ≤ evaluate m X * evaluate l X := by
  sorry

theorem perm_equality (p : Equiv.Perm (Fin k)) (hm : m ≤ n) :
    total m n (scaled p n) = (n.choose m : ℚ) ^ (2*(k : ℤ) - (k : ℤ)^2) := by
  sorry

theorem totalTwo (hm : m ≤ n) {C : Fin 2 → Fin 2 → ℕ} (hc : hasMargins n C) :
    total m n C = (min (min m (n-m)) (min (C 0 0) (n-C 0 0)) : ℕ) + (1 : ℚ) := by
  sorry

theorem orderTwo (hp : 0 < m) (hm : m < n) {C : Fin 2 → Fin 2 → ℕ} (hc : hasMargins n C) :
    1 ≤ total m n C ∧ (total m n C = 1 ↔ C 0 0 = 0 ∨ C 0 0 = n) := by
  sorry

theorem smallOrders : ∀ k M N : ℕ, 0 < k → k ≤ 2 → 0 < M → M < N →
    ∀ B : Fin k → Fin k → ℕ, hasMargins N B →
    (N.choose M : ℚ) ^ (2 * (k : ℤ) - (k : ℤ) ^ 2) ≤
      ∑ A ∈ lowerMatrices M B, ∏ i, ∏ j,
        ((B i j).choose (A i j).val : ℚ) / ((N - B i j).choose (M - (A i j).val) : ℚ) := by
  sorry

theorem numericalSmall (hk : 0 < k) (hb : k ≤ 2) (hp : 0 < m) (hl : 0 < l)
    (X : Fin k → Fin k → ℝ) (hx : ∀ i j, 0 ≤ X i j) :
    evaluate (m+l) X ≤ evaluate m X * evaluate l X := by
  sorry

theorem decompose (hb : hasMargins n B) :
    ∃ P : Fin n → Equiv.Perm (Fin k),
      (∀ t i, 0 < B i (P t i)) ∧ ∀ i j, B i j = ∑ t, scaled (P t) 1 i j := by
  sorry

theorem zero_eval (hn : 0 < n) (h : ¬∃ p, supports X p) : evaluate n X = 0 := by
  sorry

theorem evaluated_sharp (hm : 0 < m) (hl : 0 < l) (hx : ∀ i j, 0 ≤ X i j)
    (h : sharp m (m+l) X) :
    evaluate (m+l) X ≤ evaluate m X * evaluate l X ∧
      (evaluate (m+l) X = evaluate m X * evaluate l X ↔
        ∀ p q, supports X p → supports X q → p = q) := by
  sorry

theorem sharpSmall (hk : 0 < k) (hk' : k ≤ 2) (hp : 0 < m) (hm : m < n)
    (X : Fin k → Fin k → ℝ) : sharp m n X := by
  sorry

theorem evaluated_small (hk : 0 < k) (hk' : k ≤ 2) (hm : 0 < m) (hl : 0 < l)
    (hx : ∀ i j, 0 ≤ X i j) :
    evaluate (m+l) X ≤ evaluate m X * evaluate l X ∧
      (evaluate (m+l) X = evaluate m X * evaluate l X ↔
        ∀ p q, supports X p → supports X q → p = q) := by
  sorry

theorem scaled_coeff (p : Equiv.Perm (Fin k)) (n : ℕ) : coeff n (scaled p n) = 1 := by
  sorry

theorem matching_bound (hx : ∀ i j, 0 ≤ X i j) (p : Equiv.Perm (Fin k)) (n : ℕ) :
    (∏ i, X i (p i)) ^ n ≤ evaluate n X := by
  sorry

theorem positive_iff (hn : 0 < n) (hx : ∀ i j, 0 ≤ X i j) :
    0 < evaluate n X ↔ ∃ p, supports X p := by
  sorry

open Filter Set Topology

theorem from_coefficients {L : ℕ} (hL : 0 < L) (hx : ∀ i j, 0 ≤ X i j)
    (h : ∀ i j, L ≤ i → L ≤ j → ∀ C, hasMargins (i+j) C → monomial X C ≠ 0 →
      ((i+j).choose i : ℚ) ^ (2*(k : ℤ) - (k : ℤ)^2) ≤ total i (i+j) C) :
    Tendsto (degreeRoot X) atTop (𝓝 (sInf (degreeRoot X '' Ici L))) := by
  sorry

theorem limit_small (hk : 0 < k) (hk' : k ≤ 2) (hx : ∀ i j, 0 ≤ X i j) {L : ℕ} (hL : 0 < L) :
    Tendsto (degreeRoot X) atTop (𝓝 (sInf (degreeRoot X '' Ici L))) := by
  sorry

theorem from_limsup (X : Fin k → Fin k → ℝ) (b : ℝ)
    (lo : ∀ n, 0 < n → b ≤ degreeRoot X n)
    (bounded : IsBoundedUnder (· ≤ ·) atTop (degreeRoot X))
    (hs : limsup (degreeRoot X) atTop = b) :
    Tendsto (degreeRoot X) atTop (𝓝 b) ∧
      ∀ L : ℕ, 0 < L → sInf (degreeRoot X '' Ici L) = b := by
  sorry

end Margin

/- Statements in Sections 9 and 10. -/
namespace Margin.Cross
open Finset
set_option autoImplicit false
noncomputable section

variable {k m n : ℕ} {B : Fin k → Fin k → ℕ}

abbrev Cell (k : ℕ) := Fin k × Fin k
abbrev Table (k : ℕ) := Fin k → Fin k → ℕ
abbrev Box (k m : ℕ) := Fin k → Fin k → Fin (m+1)

def label (k : ℕ) : Bool × Fin k ≃ Fin (2*k) :=
  Fintype.equivOfCardEq (by simp)

def wire (e : Cell k) (b : Bool) (i j : Fin k) : Bool :=
  if (i,j) = e then !b else b

def stitch {V : Type} [Zero V] (e : Cell k) (A : Bool → Fin k → Fin k → V)
    (u v : Fin (2*k)) : V :=
  let p := (label k).symm u
  let q := (label k).symm v
  if q.1 = wire e p.1 p.2 q.2 then A p.1 p.2 q.2 else 0

def lift (e : Cell k) (B : Table k) : Table (2*k) := stitch e (fun _ => B)

def localMass (m n b a : ℕ) : ℚ :=
  (n.choose m : ℚ) * ((b.choose a : ℚ) / ((n-b).choose (m-a) : ℚ))

def mass (n : ℕ) (B : Table k) (A : Box k m) : ℚ :=
  ∏ i, ∏ j, localMass m n (B i j) (A i j).val

def W (m n : ℕ) (B : Table k) : ℚ := ∑ A ∈ lowerMatrices m B, mass n B A

def reference (k m n : ℕ) : ℚ := (n.choose m : ℚ) ^ (2*k)

def rejected (m : ℕ) (B : Table k) (e : Cell k) :=
  ((lowerMatrices m B) ×ˢ (lowerMatrices m B)).filter
    (fun p => ¬p.1 e.1 e.2 = p.2 e.1 e.2)

def Z (m n : ℕ) (B : Table k) : ℚ := W m n B / reference k m n

def baseline (k m n : ℕ) :=
  (n.choose m : ℚ) ^ (2*(k:ℤ)-(k:ℤ)^2)

def doubledBound (k m n : ℕ) : Prop :=
  ∀ D : Table (2*k), hasMargins n D → baseline (2*k) m n ≤ total m n D

end
end Margin.Cross

namespace Margin.Tilt
open Cross Finset Filter Topology
set_option autoImplicit false

section
variable {m r : ℕ} {I : Type*} {u : Finset I} {a b : I → ℕ} {d : ℕ}

theorem product_ceiling (hm : 0 < m) (hr : 0 < r) (ha : ∑ i ∈ u, a i = d*m)
    (hb : ∑ i ∈ u, b i = d*r) (bound : ∀ i ∈ u, a i ≤ m) :
    (∏ i ∈ u, (a i + b i).choose (a i)) ≤ (m+r).choose m ^ d ∧
    ((∏ i ∈ u, (a i + b i).choose (a i)) = (m+r).choose m ^ d ↔
      ∀ i ∈ u, a i = 0 ∧ b i = 0 ∨ a i = m ∧ b i = r) := by
  sorry

end

section
variable {m n k : ℕ} {B : Fin k → Fin k → ℕ}
variable {A : Box k m}

theorem complement_product (hm : 0 < m) (hn : m < n) (hb : hasMargins n B)
    (ha : A ∈ lowerMatrices m B) (i : Fin k) :
    (∏ j, (n-B i j).choose (m-(A i j).val)) ≤ n.choose m ^ (k-1) ∧
    ((∏ j, (n-B i j).choose (m-(A i j).val)) = n.choose m ^ (k-1) ↔
      ∀ j, B i j = 0 ∨ B i j = n) := by
  sorry

end

section
variable {k m n : ℕ} {B : Table k} {X : Fin k → Fin k → ℝ}

theorem one_exception (hm : 0 < m) (hn : m < n) (hb : hasMargins n B)
    (hs : ∃ r, ∀ i, i ≠ r → (univ.filter fun j => 0 < B i j).card ≤ 2) :
    (n.choose m:ℚ)^(2*(k:ℤ)-(k:ℤ)^2) ≤ total m n B ∧
      (total m n B = (n.choose m:ℚ)^(2*(k:ℤ)-(k:ℤ)^2) ↔ ∃ p, B = scaled p n) := by
  sorry

theorem one_column (hm : 0 < m) (hn : m < n) (hb : hasMargins n B)
    (hs : ∃ c, ∀ j, j ≠ c → (univ.filter fun i => 0 < B i j).card ≤ 2) :
    (n.choose m:ℚ)^(2*(k:ℤ)-(k:ℤ)^2) ≤ total m n B ∧
      (total m n B = (n.choose m:ℚ)^(2*(k:ℤ)-(k:ℤ)^2) ↔ ∃ p, B = scaled p n) := by
  sorry

def thinExceptOne (X : Fin k → Fin k → ℝ) : Prop :=
  ∃ r, ∀ i, i ≠ r → (univ.filter fun j => X i j ≠ 0).card ≤ 2

theorem numerical {l : ℕ} (hm : 0 < m) (hl : 0 < l) (hx : ∀ i j, 0 ≤ X i j)
    (hs : thinExceptOne X) :
    evaluate (m+l) X ≤ evaluate m X * evaluate l X ∧
    (evaluate (m+l) X = evaluate m X * evaluate l X ↔
      ∀ p q, supports X p → supports X q → p = q) := by
  sorry

theorem limit {L : ℕ} (hL : 0 < L) (hx : ∀ i j, 0 ≤ X i j) (hs : thinExceptOne X) :
    Tendsto (degreeRoot X) atTop (𝓝 (sInf (degreeRoot X '' Set.Ici L))) := by
  sorry

end
end Margin.Tilt

namespace Margin.Cross
open Finset
set_option autoImplicit false

variable {k m n : ℕ} {B : Fin k → Fin k → ℕ}

theorem cell_values (hm : m ≤ n) (hb : hasMargins n B) (e : Cell k) (t : ℕ) :
    (∃ A ∈ lowerMatrices m B, (A e.1 e.2).val = t) ↔
      m-(n-B e.1 e.2) ≤ t ∧ t ≤ min m (B e.1 e.2) := by
  sorry

theorem loss_exact (hm : m ≤ n) (B : Table k) (e : Cell k) :
    W m n B ^ 2 = W m n (lift e B) +
      ∑ p ∈ rejected m B e, mass n B p.1 * mass n B p.2 := by
  sorry

theorem normalized_gap (hm : 0 < m) (hn : m < n) (hb : hasMargins n B)
    (e : Cell k) (hp : 0 < B e.1 e.2) (hu : B e.1 e.2 < n) :
    Z m n (lift e B) + 2 / reference k m n ≤ Z m n B ^ 2 := by
  sorry

theorem gap_of_double (hm : 0 < m) (hn : m < n) (hb : hasMargins n B)
    (h : doubledBound k m n) (np : ¬∃ p, B = scaled p n) :
    baseline k m n < total m n B ∧
    1 + 2 / reference k m n ≤ Z m n B ^ 2 := by
  sorry

theorem equality_of_double (hm : 0 < m) (hn : m < n) (hb : hasMargins n B)
    (h : doubledBound k m n) :
    baseline k m n ≤ total m n B ∧
    (total m n B = baseline k m n ↔ ∃ p, B = scaled p n) := by
  sorry

theorem evaluation_of_double {l : ℕ} (hm : 0 < m) (hl : 0 < l)
    {X : Fin k → Fin k → ℝ} (hx : ∀ i j, 0 ≤ X i j) (h : doubledBound k m (m+l)) :
    evaluate (m+l) X ≤ evaluate m X * evaluate l X ∧
    (evaluate (m+l) X = evaluate m X * evaluate l X ↔
      ∀ p q, supports X p → supports X q → p = q) := by
  sorry

end Margin.Cross
