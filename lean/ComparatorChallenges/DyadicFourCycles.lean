module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.Sign.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.Pi

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

@[expose] public section
/-!
Four-cycle approximation. The two formal obstruction statements are
compared directly. The first is OpenAI's PatchCrossing interface. The
second is the five definitions from the readable edition of the
Alpöge–Anonymous–Claude project. Both retain the original quantifiers.
See NOTICE and lean/ALPOGE-NOTICE.txt for attribution. The remaining
definitions give the asymptotic rates and the fixed-split problems.
The external width in the fixed split is u+v. The extensions take it as a
separate parameter. The regular polygon is realized in the complex plane.
No module from the solution is imported.
-/

noncomputable section

open Filter

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

namespace Crossing

/-- Colors of a wire of bit width `w`. -/
abbrev Label (w : ℕ) := Fin (2 ^ w)

/-- A local array at one terminal, meeting internal wires of widths `u` and `v`. -/
abbrev Table (w u v : ℕ) := Label w → Label u → Label v → ℤ

/-- One summand of a wire replacement. -/
structure Term (w : ℕ) where
  u : ℕ
  v : ℕ
  width : u + v ≤ w
  t₁ : Table w u v
  t₂ : Table w u v
  t₃ : Table w u v
  t₄ : Table w u v
  e : ℤ

/-- Contract around the square 1-2-3-4. -/
def Term.contract {w} (t : Term w) (x₁ x₂ x₃ x₄ : Label w) : ℤ :=
  ∑ i, ∑ j, ∑ a, ∑ b,
    t.t₁ x₁ i b * t.t₂ x₂ i a * t.t₃ x₃ j a * t.t₄ x₄ j b

/-- Exponential bound with rate `C` on the heights used in this replacement. -/
def Term.Small {w} (t : Term w) (C : ℕ) : Prop :=
  |t.e| ≤ (C * w : ℕ) ∧
  (∀ x i a, |t.t₁ x i a| ≤ 2 ^ (C * w)) ∧
  (∀ x i a, |t.t₂ x i a| ≤ 2 ^ (C * w)) ∧
  (∀ x i a, |t.t₃ x i a| ≤ 2 ^ (C * w)) ∧
  (∀ x i a, |t.t₄ x i a| ≤ 2 ^ (C * w))

end Crossing

open Crossing

/-- Asymptotically at all widths, one can resolve a crossing at any
precision rate `A` and (positive) term count exponent `1/D`. The height
rate `C` is allowed to depend on both. -/
def CrossingRule : Prop :=
  ∀ A D : ℕ, 0 < D → ∃ C : ℕ, ∀ᶠ w : ℕ in atTop,
    ∃ (r : ℕ) (t : Fin r → Term w),
      r ≤ 2 ^ (w / D) ∧
      (∀ i, (t i).Small C) ∧
      ∀ x₁ x₂ x₃ x₄ : Label w, ∃ z : ℤ,
        |(if x₁ = x₃ ∧ x₂ = x₄ then (1 : ℝ) else 0)
         - (∑ i, (2 : ℝ) ^ (t i).e * ↑((t i).contract x₁ x₂ x₃ x₄))
         - 2 ^ (A * w) * z| ≤ (2 ^ (A * w))⁻¹

class NoCrossing : Prop where
  impossible : ¬ CrossingRule

end OAI.NumberTheory.Transcendence.Tensor.Diagonal

end

/- The same elementary witnesses are needed in several definitions.
Name them so that the statement and proof exports agree even when Lean
would otherwise cache a numeral proof under an earlier definition.
These instances are in scope only in the indicated definitions. -/
namespace CycleComparison.Numerals

scoped instance two : Nat.AtLeastTwo 2 := ⟨Nat.le_refl 2⟩
scoped instance four : NeZero (4 : ℕ) := ⟨Nat.succ_ne_zero 3⟩

end CycleComparison.Numerals

section
open scoped CycleComparison.Numerals

/- The five declarations below reproduce lines 11--30 of
   AndrewVSutherland/alpoge-anon-claude@91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14
   projects/11-abc-roth-subspace-class-groups/src/P/Framework/TensorValuations/
   DyadicCycleApproximation/DyadicFourCycleTable.lean.
   The declarations are used as targets, with no upstream proof imported.
   Original project attributed to Levent Alpöge, an anonymous collaborator and Claude.
   Imports have been narrowed to the relevant portions of Mathlib. -/
namespace ArithmeticProofFramework

def oppositePairIndicator (N : ℕ) (x : Fin 4 → Fin (2 ^ N)) : ℤ :=
  if x 0 = x 2 ∧ x 1 = x 3 then 1 else 0

structure DyadicFourCycleTable (N : ℕ) where
  p : ℕ
  hp : p ≤ N
  h : ℕ
  table : Fin 4 → Fin (2 ^ N) → Fin (2 ^ p) → Fin (2 ^ (N - p)) → SignType

noncomputable def DyadicFourCycleTable.contract {N : ℕ} (t : DyadicFourCycleTable N) (x : Fin 4 → Fin (2 ^ N)) : ℝ :=
  (∑ hAbel, ∑ i₂₃, ∑ signType_10, ∑ signType_9, (t.table 0 (x 0) hAbel signType_10 : ℝ) * (t.table 1 (x 1) hAbel signType_9 : ℝ) *
    (t.table 2 (x 2) i₂₃ signType_9 : ℝ) * (t.table 3 (x 3) i₂₃ signType_10 : ℝ)) / 2 ^ t.h

def HasDyadicCycleApproximation (N J : ℕ) (θ acc : ℝ) : Prop :=
  ∃ (t : Fin J → DyadicFourCycleTable N) (Z : (Fin 4 → Fin (2 ^ N)) → ℤ), ∀ x,
    |θ * oppositePairIndicator N x - ∑ j, (t j).contract x - Z x| ≤ acc

def DyadicCycleLowerBound : Prop :=
  ∃ (δ : ℝ) (C : ℕ), 0 < δ ∧ ∃ᶠ N : ℕ in Filter.atTop, ∀ J : ℕ, (J : ℝ) ≤ 2 ^ (δ * N) →
    ¬ HasDyadicCycleApproximation N J (1 / 2 ^ (C * N)) (1 / 2 ^ (2 * C * N))

end ArithmeticProofFramework

end

open ArithmeticProofFramework
open OAI.NumberTheory.Transcendence.Tensor.Diagonal
open Filter

set_option autoImplicit false

/- Specification only. Placeholder proofs are deliberate. Never imported by Solution. -/
namespace FourCyclesClaim

theorem equivalence :
    DyadicCycleLowerBound ↔ ¬ OAI.NumberTheory.Transcendence.Tensor.Diagonal.CrossingRule := by
  sorry

theorem lowerBound :
    DyadicCycleLowerBound := by
  sorry

theorem rate {δ : ℝ} (hδ : 0 ≤ δ) (hd : δ < Real.sqrt 2 - 1) {C : ℕ} (hC : 6 ≤ C) :
    ∀ᶠ n : ℕ in atTop, ∀ j : ℕ, (j:ℝ) ≤ (2:ℝ)^(δ*n) →
      ¬ HasDyadicCycleApproximation n j (1 / 2 ^ (C*n)) (1 / 2 ^ (2*C*n)) := by
  sorry

end FourCyclesClaim

noncomputable section

namespace CycleComparison

abbrev Pick (k : ℕ) := Fin (k+1) × Fin (k+1) × Fin (k+1) × Fin (k+1)
abbrev Pieces (N J C : ℕ) := Fin J × Pick (C*N)

theorem exists_digits (k : ℕ) (z : ℤ) (h : |z| ≤ 2^k) :
    ∃ a : Fin (k+1) → SignType, z = ∑ i, 2^i.val * (a i : ℤ) := by
  sorry

theorem pieces (N J C : ℕ) : Fintype.card (Pieces N J C) = J * (C*N+1)^4 := by
  sorry

theorem size_loss {δ : ℝ} (hδ : 0 < δ) {D : ℕ} (hD : 0 < D)
    (hc : 1/(D:ℝ) < δ/2) (C : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ j : ℕ, j ≤ 2^(n/D) →
      (Fintype.card (Pieces n j C):ℝ) ≤ (2:ℝ)^(δ*n) := by
  sorry

end CycleComparison

namespace CycleComparison.Diamond

open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing

section
open scoped CycleComparison.Numerals

/-- Only the denominator is controlled. No upper height bound is put on the
integer tables or on the numerator part of a dyadic coefficient. -/
def Resolves (n j K v : ℕ) : Prop :=
  ∃ t : Fin j → Term n, (∀ i, -((K*n:ℕ):ℤ) ≤ (t i).e) ∧
  ∀ a₀ a₁ a₂ a₃ : Label n, ∃ z : ℤ,
    |(if a₀ = a₂ ∧ a₁ = a₃ then (1:ℝ) else 0)
       - (∑ i, (2:ℝ)^(t i).e * ((t i).contract a₀ a₁ a₂ a₃ : ℤ))
       - 2^(v*n)*(z:ℝ)| ≤ (2^(5*n):ℝ)⁻¹

/-- Four real local arrays. A scalar weight can be included in the first array. -/
structure RealTerm (n : ℕ) where
  u : ℕ
  v : ℕ
  width : u + v ≤ n
  table : Fin 4 → Label n → Label u → Label v → ℝ

namespace RealTerm
variable {n j : ℕ}

def raw (t : RealTerm n) (x y z w : Label n) : ℝ :=
  ∑ i, ∑ k, ∑ r, ∑ l,
    t.table 0 x i l * t.table 1 y i r * t.table 2 z k r * t.table 3 w k l

def Bounded (t : RealTerm n) (B : ℕ) : Prop :=
  ∀ a x i r, |t.table a x i r| ≤ 2^(B*n)

end RealTerm

/-- Approximation with arbitrary real four-cycle tables, with exponential entry bound.
The integer ambiguity can depend arbitrarily on the four external arguments. -/
def RealApprox (n j C B : ℕ) : Prop :=
  ∃ t : Fin j → RealTerm n, (∀ i, (t i).Bounded B) ∧
    ∀ x y z w : Label n, ∃ k : ℤ,
      |(1 / 2^(C*n)) * (if x=z ∧ y=w then (1:ℝ) else 0)
        - (∑ i, (t i).raw x y z w) - k| ≤ 1/2^(C*n+6*n)

end

theorem gap {δ : ℝ} (hd : δ < Real.sqrt 2 - 1) :
    0 < 4 - 2 * Real.sqrt 2 * (1+δ) := by
  sorry

theorem no_resolves {δ : ℝ} (hδ : 0 ≤ δ) (hd : δ < Real.sqrt 2 - 1)
    (K v : ℕ) (hv : 0 < v) :
    ∀ᶠ n : ℕ in atTop, ∀ j : ℕ, (j:ℝ) ≤ (2:ℝ)^(δ*n) → ¬ Resolves n j K v := by
  sorry

theorem two_fifths :
    ∀ᶠ n : ℕ in atTop, ∀ j : ℕ, (j:ℝ) ≤ (2:ℝ)^((2/5:ℝ)*n) →
      ¬ HasDyadicCycleApproximation n j (1 / 2 ^ (6*n)) (1 / 2 ^ (2*6*n)) := by
  sorry

theorem real_rate {δ : ℝ} (hδ : 0 ≤ δ) (hd : δ < Real.sqrt 2 - 1)
    (B C : ℕ) (hC : 0 < C) :
    ∀ᶠ n : ℕ in atTop, ∀ j : ℕ, (j:ℝ) ≤ (2:ℝ)^(δ*n) → ¬ RealApprox n j C B := by
  sorry

end CycleComparison.Diamond

namespace CycleComparison.Fixed
open Matrix

variable {X U V : Type} [Fintype X] [DecidableEq X] [Fintype U] [Fintype V] {j : ℕ}

section
open scoped CycleComparison.Numerals

/-- Four local real arrays, with no simultaneous bound on their heights. -/
structure Term (X U V : Type) where
  a : X → U → V → ℝ
  b : X → U → V → ℝ
  c : X → U → V → ℝ
  d : X → U → V → ℝ

def Term.eval (t : Term X U V) (x y z w : X) : ℝ :=
  ∑ i : U × U, ∑ r : V × V,
    t.a x i.1 r.2 * t.b y i.1 r.1 * t.c z i.2 r.1 * t.d w i.2 r.2

/-- Entrywise equality modulo one to half the crossing tensor. -/
def Exact (t : Fin j → Term X U V) : Prop :=
  ∀ x y z w : X, ∃ c : ℤ, ∑ l, (t l).eval x y z w =
    (if x = z ∧ y = w then (1:ℝ) / 2 else 0) + c

abbrev Word (n : ℕ) := Fin (2 ^ n)

def Attain (n u v j : ℕ) : Prop :=
  ∃ t : Fin j → Term (Word n) (Word u) (Word v), Exact t

/-- At each site the only nonzero entry allowed is a fixed amplitude.
One site carries 1/2 and each of the other three carries 1. -/
def Term.Binary (t : Term X U V) : Prop :=
  ∃ a b c d : ℝ, (a = 1 ∨ a = 1/2) ∧ (b = 1 ∨ b = 1/2) ∧
    (c = 1 ∨ c = 1/2) ∧ (d = 1 ∨ d = 1/2) ∧ a * b * c * d = 1/2 ∧
    ∀ x i r, (t.a x i r = 0 ∨ t.a x i r = a) ∧
      (t.b x i r = 0 ∨ t.b x i r = b) ∧
      (t.c x i r = 0 ∨ t.c x i r = c) ∧
      (t.d x i r = 0 ∨ t.d x i r = d)

def Bits (n u v j : ℕ) : Prop :=
  ∃ t : Fin j → Term (Word n) (Word u) (Word v), Exact t ∧ ∀ i, (t i).Binary

def Term.Bounded (t : Term X U V) (b : ℕ) : Prop :=
  ∀ x i r, |t.a x i r| ≤ 2^b ∧ |t.b x i r| ≤ 2^b ∧
    |t.c x i r| ≤ 2^b ∧ |t.d x i r| ≤ 2^b

/-- A fixed split, with an entry bound and error modulo one. -/
def Approx (n u v j b P : ℕ) : Prop :=
  ∃ t : Fin j → Term (Word n) (Word u) (Word v), (∀ i, (t i).Bounded b) ∧
    ∀ x y z w, ∃ c : ℤ, |(∑ l, (t l).eval x y z w) -
      (if x = z ∧ y = w then (1:ℝ) / 2 else 0) - c| ≤ 1 / 2^P

end

omit [Fintype U] [Fintype V] in
theorem rank_half (A : Matrix X X ℝ)
    (h : ∀ i k, ∃ c : ℤ, A i k = (if i = k then (1:ℝ) else 0) + 2 * c) :
    A.rank = Fintype.card X := by
  sorry

theorem construct (u v : ℕ) : Bits (u+v) u v (2^(2*max u v)) := by
  sorry

theorem optimal (u v : ℕ) :
    IsLeast {j | Attain (u+v) u v j} (2^(2*max u v)) := by
  sorry

theorem packed (u v f P : ℕ) (hf : f ≤ 2 * max u v) (hP : 0 < P) :
    Approx (u+v) u v (2^f) (P * (2^(2*max u v-f)-1)) P := by
  sorry

theorem single (u v P : ℕ) (hP : 0 < P) :
    Approx (u+v) u v 1 (P*(2^(2*max u v)-1)) P := by
  sorry

/-- The external alphabet has size 2^n. Two blocks of length min u v fit. -/
theorem wide_optimal (n u v : ℕ) (hn : 2 * min u v ≤ n) :
    IsLeast {j | Attain n u v j} (2^(2*(n-min u v))) ∧
    Bits n u v (2^(2*(n-min u v))) := by
  sorry

theorem wide_packed (N u v f P : ℕ) (hn : 2 * min u v ≤ N)
    (hf : f ≤ 2*(N-min u v)) (hP : 0 < P) :
    Approx N u v (2^f) (P * (2^(2*(N-min u v)-f)-1)) P := by
  sorry

end CycleComparison.Fixed

end

noncomputable section
open MeasureTheory ProbabilityTheory Real Set
open scoped RealInnerProductSpace CycleComparison.Numerals

namespace CycleComparison.Optimum

/-- The largest edge cost allowed by the set of first-split proportions. -/
def cost (I : Set ℝ) (A B : ℝ) : ℝ :=
  sSup ((fun p => p * A + (1 - p) * B) '' I)

/-- Three candidate values from the square and the two lines. -/
def sharp (I : Set ℝ) : ℝ :=
  max (Real.sqrt 2 - 1) (max (2 * sInf I) (2 * (1 - sSup I)))

variable {I : Set ℝ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def demand (a b c d : E) : ℝ := ‖a - c‖ + ‖b - d‖

def wire (I : Set ℝ) (a b c d : E) : ℝ :=
  cost I (‖a - b‖ + ‖c - d‖) (‖b - c‖ + ‖d - a‖)

def peak (a b c d g : E) : ℝ :=
  max (max ⟪a,g⟫ ⟪b,g⟫) (max ⟪c,g⟫ ⟪d,g⟫)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Normalization in which a line segment has width equal to its length. -/
def width (a b c d : E) : ℝ :=
  Real.sqrt (2*π) * ∫ g, peak a b c d g ∂stdGaussian E

/-- A planar maximizer with a point in both demand segments. -/
def realizes (I : Set ℝ) (r : ℝ) : Prop :=
  ∃ a b c d : EuclideanSpace ℝ (Fin 2), 0 < width a b c d ∧
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ segment ℝ a c ∩ segment ℝ b d ∧
    (demand a b c d - wire I a b c d) / width a b c d = r

theorem width_lower (a b c d : E) :
    (‖(a-c)-(b-d)‖ + ‖(a-c)+(b-d)‖)/2 ≤ width a b c d := by
  sorry

theorem width_symmetric (a b : E) :
    width a b (-a) (-b) = ‖a-b‖ + ‖a+b‖ := by
  sorry

/-- All dimensions give the same upper bound. Equality already occurs in the plane. -/
theorem sharp_geometry (hne : I.Nonempty) (hI : I ⊆ Icc (0:ℝ) 1) :
    realizes I (sharp I) ∧ ∀ a b c d : E, 0 < width a b c d →
    (demand a b c d - wire I a b c d) / width a b c d ≤ sharp I := by
  sorry

theorem first_line (hne : I.Nonempty) (hI : I ⊆ Icc (0:ℝ) 1) :
    realizes I (2 * sInf I) := by
  sorry

theorem second_line (hne : I.Nonempty) (hI : I ⊆ Icc (0:ℝ) 1) :
    realizes I (2 * (1 - sSup I)) := by
  sorry

theorem square (hne : I.Nonempty) (hI : I ⊆ Icc (0:ℝ) 1) :
    realizes I (Real.sqrt 2 - 1) := by
  sorry

theorem all_splits : sharp (Icc (0:ℝ) 1) = Real.sqrt 2 - 1 := by
  sorry

theorem fixed_split {p : ℝ} : sharp {p} = 2 * max p (1-p) := by
  sorry

end CycleComparison.Optimum

namespace CycleComparison.Line

/-- A periodic enumeration describes all vertices, including steps across the cut. -/
structure Placed (m r : ℕ) (x : ℕ → ℝ) (a b c : ℝ) : Prop where
  period : ∀ i, x (i+2*m) = x i
  bounds : ∀ i, a ≤ x i ∧ x i ≤ b
  low : ∃ i, i < 2*m ∧ x i = a
  high : ∃ i, i < 2*m ∧ x i = b
  steps : ∀ i j, i ≤ j → j ≤ i+r → |x j - x i| ≤ c
  tight : ∃ i j, i ≤ j ∧ j ≤ i+r ∧ |x j - x i| = c

def lineWidth (m : ℕ) (x : ℕ → ℝ) : ℝ :=
  Real.sqrt (2*π) * ∫ g : ℝ, sSup ((fun i => g * x i) '' Iio (2*m)) ∂stdGaussian ℝ

def distanceSum (m : ℕ) (x : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range m, |x i - x (i+m)|

def depth (x : ℝ) : ℝ := min x (1-x)

def value (m r l : ℕ) : ℝ :=
  (m:ℝ) - ((m:ℝ) + r * (↑(l^2/2 : ℕ) : ℝ)) / l

def allowed (m r l : ℕ) : Prop := 1 ≤ l ∧ r*(l-1) < m

def crossing (m r k : ℕ) : Prop := 2*r*k^2 < m ∧ m ≤ 2*r*(k+1)^2

def level (r l i : ℕ) : ℕ := min l ((i+r-1)/r)

def stair (r l i : ℕ) : ℝ := (level r l i : ℝ)/l

def folded (m r l i : ℕ) : ℝ :=
  if i/m%2 = 0 then stair r l (i%m) else 1 - stair r l (i%m)

/-- Any path from one endpoint to the other pays this much depth. -/
theorem path_bound {c : ℝ} {r t : ℕ} (hc : 0 ≤ c) (k : ℕ) (x : ℕ → ℝ)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (h0 : x 0 = 0) (h1 : x t = 1)
    (hl : ∀ i j, i ≤ j → j ≤ i+r → x j ≤ x i+c) :
    r * ((k:ℝ) - k^2*c) ≤ ∑ i ∈ Finset.range t, depth (x i) := by
  sorry

variable {m r : ℕ}

theorem find_crossing (hm : 0 < m) (hr : 0 < r) :
    ∃ k, crossing m r k := by
  sorry

theorem grid_le {k l : ℕ} (h : crossing m r k) (hl : 0 < l) :
    value m r l ≤ value m r (2*k+1) := by
  sorry

theorem folded_value {k : ℕ} (hr : 0 < r) (hl : allowed m r (2*k+1)) :
    distanceSum m (folded m r (2*k+1)) - m*(1/(↑(2*k+1:ℕ):ℝ)) =
      value m r (2*k+1) := by
  sorry

theorem width_eq_range {x : ℕ → ℝ} {a b c : ℝ} (h : Placed m r x a b c) :
    lineWidth m x = b-a := by
  sorry

/-- The objective uses the actual largest step of the placement. -/
theorem line_geometry (hm : 2 ≤ m) (hr : 0 < r) (hrm : r ≤ m) :
    ∃ l ∈ Icc 1 ((m+r-1)/r), Odd l ∧
      (∀ j ∈ Icc 1 ((m+r-1)/r), value m r j ≤ value m r l) ∧
      (∀ (p : ℕ → ℝ) (u v C : ℝ), Placed m r p u v C → 0 < lineWidth m p →
        (distanceSum m p - m*C)/lineWidth m p ≤ value m r l) ∧
      ∃ (p : ℕ → ℝ) (u v C : ℝ), Placed m r p u v C ∧ 0 < lineWidth m p ∧
        (∀ i, (u+v)/2 ∈ segment ℝ (p i) (p (i+m))) ∧
        (distanceSum m p - m*C)/lineWidth m p = value m r l := by
  sorry

theorem line_error {k : ℕ} (hr : 0 < r) (h : crossing m r k) :
    let l := 2*k+1
    let z := Real.sqrt (2*(m:ℝ)*r)
    let e := value m r l - (m-z)
    0 ≤ e ∧ e ≤ (r:ℝ)/(2*l) ∧ e*z ≤ (r:ℝ)^2 := by
  sorry

theorem line_table :
    (crossing 2 1 0 ∧ value 2 1 1 = 0) ∧
    (crossing 4 1 1 ∧ value 4 1 3 = 4/3) ∧
    (crossing 9 1 2 ∧ value 9 1 5 = 24/5) ∧
    (crossing 10 1 2 ∧ value 10 1 5 = 28/5) ∧
    (crossing 20 1 3 ∧ value 20 1 7 = 96/7) := by
  sorry

theorem line_rounded :
    |value 2 1 1 - 0| < 1/20000 ∧
    |value 4 1 3 - 13333/10000| < 1/20000 ∧
    |value 9 1 5 - 48000/10000| < 1/20000 ∧
    |value 10 1 5 - 56000/10000| < 1/20000 ∧
    |value 20 1 7 - 137143/10000| < 1/20000 := by
  sorry

theorem eighteen :
    let p := folded 9 1 5
    (List.range 18).map (fun i => 5 * p i) =
      [0,1,2,3,4,5,5,5,5,5,4,3,2,1,0,0,0,0] ∧
    Placed 9 1 p 0 1 (1/5) ∧ 5 * distanceSum 9 p = 33 ∧
    distanceSum 9 p - 9*(1/5) = 24/5 := by
  sorry

end CycleComparison.Line

namespace CycleComparison.Polygon
open CycleComparison.Line

def coefficient (m r : ℕ) : ℝ :=
  (1 - Real.sin (r*π/(2*m))) / Real.sin (π/(2*m))

variable {m r : ℕ}

theorem polygon_table :
    |coefficient 2 1 - 4142/10000| < 1/20000 ∧
    |coefficient 4 1 - 16131/10000| < 1/20000 ∧
    |coefficient 9 1 - 47588/10000| < 1/20000 ∧
    |coefficient 10 1 - 53925/10000| < 1/20000 ∧
    |coefficient 20 1 - 117455/10000| < 1/20000 := by
  sorry

theorem polygon_bounds (hm : 2 ≤ m) (hr : r ≤ m) :
    2*m/π - r ≤ coefficient m r ∧ coefficient m r ≤ 2*m/π + 1/5 := by
  sorry

theorem polygon_wins (hm : 2 ≤ m) (hr : r < m) (h8 : m ≤ 8*r)
    {l : ℕ} (hl : allowed m r l) :
    value m r l < coefficient m r := by
  sorry

theorem polygon_tie (hm : 2 ≤ m) :
    coefficient m m = 0 ∧ value m m 1 = 0 ∧
    ∀ l, allowed m m l → value m m l ≤ 0 := by
  sorry

theorem line_wins (hr : 0 < r) (h9 : 9*r ≤ m) :
    allowed m r 5 ∧ coefficient m r < value m r 5 := by
  sorry

theorem first_line_advantage (hm : 2 ≤ m) :
    (∃ l, allowed m 1 l ∧ coefficient m 1 < value m 1 l) ↔ 9 ≤ m := by
  sorry

theorem coefficient_ne_rat (hm : 4 ≤ m) (hr : r < m) (q : ℚ) :
    coefficient m r ≠ (q:ℝ) := by
  sorry

theorem separation_increases {n : ℕ} (hr : 0 < r) (hm : 8*r ≤ m) (hn : m < n) :
    value m r 5 - coefficient m r < value n r 5 - coefficient n r := by
  sorry

/-- Uniform threshold. Each strict comparison includes every admissible smaller
cycle or every larger cycle, respectively. -/
theorem threshold (hr : 0 < r) :
    ∃! M : ℕ, 8*r < M ∧ M ≤ 9*r ∧
      (∀ m, r < m → m < M → ∀ l, allowed m r l → value m r l < coefficient m r) ∧
      (∀ m, M ≤ m → allowed m r 5 ∧ coefficient m r < value m r 5) := by
  sorry

/-- Angular step for the unit regular polygon on 2m vertices. -/
def angle (m : ℕ) : ℝ := π / m

def vertex (m j : ℕ) : ℂ := Complex.exp ((↑((j:ℝ) * angle m) : ℂ) * Complex.I)

def edge (m i : ℕ) : ℂ := vertex m i - vertex m (i+1)

def support (m : ℕ) (g : ℂ) : ℝ :=
  sSup ((fun i => ⟪vertex m i,g⟫) '' Iio (2*m))

def gaussianWidth (m : ℕ) : ℝ :=
  Real.sqrt (2*π) * ∫ g, support m g ∂stdGaussian ℂ

def geometricValue (m r : ℕ) : ℝ :=
  ((∑ i ∈ Finset.range m, ‖vertex m i - vertex m (i+m)‖) -
    m * ‖vertex m r - vertex m 0‖) / gaussianWidth m

theorem projection_variation (hm : 2 ≤ m) (g : ℂ) :
    support m g = (∑ j ∈ Finset.range m, |⟪edge m j,g⟫|) / 2 := by
  sorry

theorem width_formula (hm : 2 ≤ m) :
    gaussianWidth m = 2 * m * Real.sin (π/(2*m)) := by
  sorry

theorem normalized_objective (hm : 2 ≤ m) (hr : r ≤ m) :
    0 < gaussianWidth m ∧
    (∀ i, vertex m (i+2*m) = vertex m i) ∧
    ∃ c : ℝ, (∀ i j : ℕ, i ≤ j → j ≤ i+r → ‖vertex m j - vertex m i‖ ≤ c) ∧
      (∃ i j : ℕ, i ≤ j ∧ j ≤ i+r ∧ ‖vertex m j - vertex m i‖ = c) ∧
      ((∑ i ∈ Finset.range m, ‖vertex m i - vertex m (i+m)‖) - m*c) /
        gaussianWidth m = coefficient m r := by
  sorry

theorem geometric_eq (hm : 2 ≤ m) (hr : r ≤ m) :
    geometricValue m r = coefficient m r := by
  sorry

theorem placement_threshold (hr : 0 < r) :
    ∃! M : ℕ, 8*r < M ∧ M ≤ 9*r ∧
      (∀ m, r < m → m < M → ∀ (p : ℕ → ℝ) (a b c : ℝ),
        Placed m r p a b c → 0 < lineWidth m p →
          (distanceSum m p - m*c) / lineWidth m p < geometricValue m r) ∧
      (∀ m, M ≤ m → ∃ p : ℕ → ℝ,
        Placed m r p 0 1 (1/5) ∧ 0 < lineWidth m p ∧
        Set.range p = (fun j : ℕ => (j:ℝ)/5) '' Set.Iic 5 ∧
        geometricValue m r < (distanceSum m p - m*(1/5)) / lineWidth m p) := by
  sorry

end CycleComparison.Polygon
end
