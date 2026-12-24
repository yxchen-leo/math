module

public import Mathlib.ModelTheory.Semantics
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.ZMod.Units
public import Mathlib.GroupTheory.Index
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.Algebra.Group.Submonoid.Basic
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.Order.Filter.FilterProduct
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.RingTheory.Algebraic.Basic

@[expose] public section
/-!
# Definability on the natural powers of two in the complex field

MathOverflow question by Noah Schweber. <https://mathoverflow.net/questions/484017>

The two operation symbols are ternary relation symbols for the graphs of addition
and multiplication. The existence assertion of the catalogue is named Target.
Equality is built into first-order logic. The induced structure
restricts both graphs to triples of nonnegative integer powers of two. The ambient
structure has one additional unary relation for that set. The original Target uses a
parameter-free first-order formula of finite arity. The ambient formula is evaluated
on tuples of powers of two, with quantifiers over the complex numbers. In the induced
structure, both free variables and quantified variables range over the powers of two.
-/

namespace OMA.S_mo_484017

open FirstOrder

/-- Two ternary symbols for the operation graphs. -/
inductive ArithmeticRelation : ℕ → Type
  | add : ArithmeticRelation 3
  | mul : ArithmeticRelation 3

/-- Ambient graph symbols together with the distinguished predicate. -/
inductive ExpandedRelation : ℕ → Type
  | arithmetic {n : ℕ} : ArithmeticRelation n → ExpandedRelation n
  | powers : ExpandedRelation 1

/-- Internal language, with no function symbols or named elements. -/
def arithmeticLanguage : Language := ⟨fun _ => Empty, ArithmeticRelation⟩

/-- Ambient language, with no function symbols or named elements. -/
def expandedLanguage : Language := ⟨fun _ => Empty, ExpandedRelation⟩

/-- The powers indexed by all natural numbers, including zero. -/
def powersOfTwo : Set ℂ := Set.range fun n : ℕ => (2 : ℂ) ^ n

/-- Interpret the two ternary symbols on the field. -/
def arithmeticGraph : {n : ℕ} → ArithmeticRelation n → (Fin n → ℂ) → Prop
  | _, .add, v => v 0 + v 1 = v 2
  | _, .mul, v => v 0 * v 1 = v 2

instance : arithmeticLanguage.Structure powersOfTwo where
  funMap f := nomatch f
  RelMap r v := arithmeticGraph r fun i => (v i : ℂ)

/-- Ambient field graphs with a specified unary predicate. -/
@[instance_reducible] def ambientModel (E₀ : Set ℂ) : expandedLanguage.Structure ℂ where
  funMap f := nomatch f
  RelMap
    | .arithmetic r, v => arithmeticGraph r v
    | .powers, v => v 0 ∈ E₀

instance : expandedLanguage.Structure ℂ := ambientModel powersOfTwo

/-- Does the expanded field induce a new parameter-free relation on the powers? -/
def Target : Prop :=
    ∃ (n : ℕ) (φ : expandedLanguage.Formula (Fin n)),
      ¬ ∃ ψ : arithmeticLanguage.Formula (Fin n),
        ∀ v : Fin n → powersOfTwo,
          φ.Realize (fun i => (v i : ℂ)) ↔ ψ.Realize v

end OMA.S_mo_484017

namespace DyadicTrace

variable {A E : Type}

/-- Ring expressions on a parameter space with the indicated generators. -/
inductive Expr (S : (A → ℂ) → Prop) : (A → ℂ) → Prop
  | gen {f} : S f → Expr S f
  | zero : Expr S (fun _ => 0)
  | one : Expr S (fun _ => 1)
  | add {f g} : Expr S f → Expr S g → Expr S (fun a => f a + g a)
  | neg {f} : Expr S f → Expr S (fun a => -f a)
  | mul {f g} : Expr S f → Expr S g → Expr S (fun a => f a * g a)

/-- Adjoin a coordinate of the given sort. -/
def more (S : (A → ℂ) → Prop) (v : E → ℂ) : (A × E → ℂ) → Prop :=
  fun t => t = (fun a => v a.2) ∨ ∃ f, S f ∧ t = (fun a => f a.1)

/-- Regard a witness to the restricted quantifier as a complex number. -/
def point (E₀ : Set ℂ) (u : E₀) : ℂ := u.val

/-- A polynomial test, Boolean operations, and quantification over E₀. -/
inductive BD (E₀ : Set ℂ) : {A : Type} → ((A → ℂ) → Prop) → (A → Prop) → Prop
  | atom {A : Type} {S : (A → ℂ) → Prop} {f} :
      Expr S f → BD E₀ S (fun a => f a = 0)
  | neg {A : Type} {S : (A → ℂ) → Prop} {P} :
      BD E₀ S P → BD E₀ S (fun a => ¬ P a)
  | conj {A : Type} {S : (A → ℂ) → Prop} {P Q} :
      BD E₀ S P → BD E₀ S Q → BD E₀ S (fun a => P a ∧ Q a)
  | someD {A : Type} {S : (A → ℂ) → Prop} {P} :
      BD E₀ (more S (point E₀)) P → BD E₀ S (fun a => ∃ u : ↥E₀, P (a,u))

end DyadicTrace

namespace ExponentPlane

/-- Reduction of the second coordinate, the quotient by {0} × 5ℤ. -/
def project (v : ℤ × ℤ) : ℤ × ZMod 5 := (v.1, v.2)

/-- The image of the monoid of Example 7.6 in its quotient by units. -/
def positive (w : ℤ × ZMod 5) : Prop := 0 < w.1 ∨ w = 0

/-- The proposed symmetry of the quotient. -/
def beta (w : ℤ × ZMod 5) : ℤ × ZMod 5 := (w.1, 2 * w.2)

/-- The candidate lifts multiply only the second exponent. -/
def scale (k : ℕ) (v : ℤ × ℤ) : ℤ × ℤ := (v.1, k * v.2)

/-- The additive homomorphism on the exponent group with second multiplier k. -/
def scaleHom (k : ℕ) : (ℤ × ℤ) →+ (ℤ × ℤ) where
  toFun := scale k
  map_zero' := Prod.ext rfl (mul_zero _)
  map_add' _ _ := Prod.ext rfl (mul_add _ _ _)

end ExponentPlane

/-! # General multiplicative monoids

The internal language has two ternary relation symbols. Complex parameters
are allowed only in the ambient formula in Parameters. The finite-ratio
and Mann properties are explicit hypotheses, with no axioms added.
-/

noncomputable section
namespace MonoidTrace
open FirstOrder FirstOrder.Language OMA.S_mo_484017 Filter
set_option autoImplicit false
variable {ι κ K : Type} [Field K] {D : Submonoid ℂ}

/-- Parameter-free definability for an arbitrary first-order language. -/
def Defined (L : Language.{0,0}) {M : Type} [L.Structure M]
    (P : (ι → M) → Prop) : Prop :=
  ∃ φ : L.Formula ι, ∀ v, φ.Realize v ↔ P v

/-- Both graphs are restricted to triples of elements of the monoid. -/
instance graphModel (D : Submonoid ℂ) : arithmeticLanguage.Structure D where
  funMap f := nomatch f
  RelMap r v := arithmeticGraph r fun i => (v i : ℂ)

/-- The trace property of the manuscript, including arity zero. -/
def Conservative (D : Submonoid ℂ) : Prop :=
  ∀ (n : ℕ) (φ : expandedLanguage.Formula (Fin n)),
    ∃ ψ : arithmeticLanguage.Formula (Fin n), ∀ v : Fin n → D,
      @Formula.Realize expandedLanguage ℂ (ambientModel D) _ φ (fun i => (v i : ℂ)) ↔
        ψ.Realize v

/-- A test using only equality of two finite sums. The variables need not
be distinct. The sums are taken in the field and may leave D. -/
def Sums (D : Submonoid ℂ) : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [Fintype κ],
    Defined arithmeticLanguage (fun v : ι ⊕ κ → D =>
      (∑ i : ι, (v (.inl i) : ℂ)) = ∑ j : κ, (v (.inr j) : ℂ))

def embed (A : Set K) (a : A) : Subfield.closure A :=
  ⟨a,Subfield.subset_closure a.property⟩

/-- The smallest subfield of the complex numbers containing the monoid. -/
def generated (D : Submonoid ℂ) : Subfield ℂ := Subfield.closure (D : Set ℂ)

def includeD (D : Submonoid ℂ) (u : D) : generated D :=
  ⟨u,Subfield.subset_closure u.property⟩

/-- Agreement with the given graph automorphism on all monoid elements. -/
def Extends (e : D ≃[arithmeticLanguage] D) (F : generated D ≃+* generated D) : Prop :=
  ∀ x : D, F (includeD D x) = includeD D (e x)

def balance (s : Finset ι) (c : ι → Bool) (v : ι → D) : ℂ :=
  ∑ i ∈ s, if c i then (v i : ℂ) else -(v i : ℂ)

def minimal (s : Finset ι) (c : ι → Bool) (v : ι → D) : Prop :=
  balance s c v = 0 ∧ ∀ t : Finset ι, t ⊂ s → t.Nonempty → balance t c v ≠ 0

def proportional (s : Finset ι) (u v : ι → D) : Prop :=
  ∀ i : ↥s, ∀ j : ↥s, u i * v j = u j * v i

/-- A concrete instance of the finiteness input in the paper. Only coefficients
of sign plus or minus one are needed. Normalizing uses one selected coordinate. -/
def FiniteRatios (D : Submonoid ℂ) : Prop :=
  ∀ (ι : Type) [Finite ι] (s : Finset ι) (c : ι → Bool) (j : ↥s),
    (Set.range (fun v : {x : ι → D // minimal s c x} =>
      fun i : ↥s => (v.val i : ℂ) / (v.val j : ℂ))).Finite

def AutomorphismsExtend (D : Submonoid ℂ) : Prop :=
  ∀ e : D ≃[arithmeticLanguage] D, ∃ F : generated D ≃+* generated D, Extends e F

def MinimalCover (D : Submonoid ℂ) : Prop :=
  ∀ (ι : Type) [Finite ι] (s : Finset ι) (c : ι → Bool), s.Nonempty →
    ∃ R : (ι → D) → Prop, Defined arithmeticLanguage R ∧
      (∀ x, minimal s c x → R x) ∧ (∀ x, R x → balance s c x = 0)

def SameAlong (L : Language.{0,0}) {M : Type} [L.Structure M] (u : Ultrafilter κ)
    (x y : κ → ι → M) : Prop :=
  ∀ φ : L.Formula ι, ∀ᶠ k in (u : Filter κ), φ.Realize (x k) ↔ φ.Realize (y k)

/-- The ambient ultrapower field. -/
abbrev Ultra (u : Ultrafilter κ) := Germ (u : Filter κ) ℂ

def coord (u : Ultrafilter κ) (x : κ → ι → D) (i : ι) : Ultra u :=
  (fun k => (x k i:ℂ) : κ → ℂ)

def tupleField (u : Ultrafilter κ) (x : κ → ι → D) : Subfield (Ultra u) :=
  Subfield.closure (Set.range (coord u x))

def generator (u : Ultrafilter κ) (x : κ → ι → D) (i : ι) : tupleField u x :=
  embed _ ⟨coord u x i,i,rfl⟩

def UltraCriterion (D : Submonoid ℂ) : Prop :=
  ∀ (ι : Type) [Finite ι] (J : Type) (u : Ultrafilter J) (x y : J → ι → D),
    SameAlong arithmeticLanguage u x y →
      ∃! F : tupleField u x ≃+* tupleField u y, ∀ i, F (generator u x i) = generator u y i

def SequenceTest (D : Submonoid ℂ) (u : Ultrafilter ℕ) : Prop :=
  ∀ (ι : Type) [Finite ι] (x y : ℕ → ι → D), SameAlong arithmeticLanguage u x y →
    ∃! F : tupleField u x ≃+* tupleField u y, ∀ i, F (generator u x i) = generator u y i

def Pointwise (D : Submonoid ℂ) : Prop :=
  ∀ a : D, Defined arithmeticLanguage (fun v : Unit → D => a = v ())

def Parameters (D : Submonoid ℂ) : Prop :=
  ∀ (ι κ : Type) (φ : expandedLanguage.Formula (ι ⊕ κ)) (z : κ → ℂ),
    Defined arithmeticLanguage (fun v : ι → D =>
      @Formula.Realize expandedLanguage ℂ (ambientModel D) _ φ
        (Sum.elim (fun i => (v i : ℂ)) z))

def Rigid (D : Submonoid ℂ) : Prop :=
  ∀ (e : D ≃[arithmeticLanguage] D) (x : D), e x = x

def fractions (D : Submonoid ℂ) : Set ℂ :=
  {z | ∃ a b : D, z = (a:ℂ) / (b:ℂ)}

def nondegenerate (D : Submonoid ℂ) (s : Finset ι) (a x : ι → ℂ) : Prop :=
  (∀ i ∈ s, x i ∈ fractions D) ∧
  (∑ i ∈ s, a i * x i) = 1 ∧
  ∀ t : Finset ι, t ⊆ s → t.Nonempty → (∑ i ∈ t, a i * x i) ≠ 0

/-- The conclusion used from the unit equation theorem. Only coordinates
on the finite support count toward distinct solutions. -/
def Mann (D : Submonoid ℂ) : Prop :=
  ∀ (ι : Type) (s : Finset ι) (a : ι → ℂ), (∀ i ∈ s, a i ≠ 0) →
    (Set.range (fun v : {x : ι → ℂ // nondegenerate D s a x} => fun i : ↥s => v.val i)).Finite

def normalize (s : Finset ι) (j : ↥s) (v : ι → D) : ↥s → ℂ :=
  fun i => (v i : ℂ) / (v j : ℂ)

def Invariant (s : Finset ι) (P : (ι → D) → Prop) : Prop :=
  ∀ v w, proportional s v w → (P v ↔ P w)

def ProjectiveType (s : Finset ι) (x y : ι → D) : Prop :=
  ∀ P : (ι → D) → Prop, Defined arithmeticLanguage P → Invariant s P → (P x ↔ P y)

def AlgebraicClass (s : Finset ι) (j : ↥s) (x : ι → D) : Prop :=
  ∃ P : (ι → D) → Prop, Defined arithmeticLanguage P ∧ Invariant s P ∧ P x ∧
    (Set.range (fun v : {v : ι → D // P v} => normalize s j v.val)).Finite

def AlgebraicRelations (D : Submonoid ℂ) : Prop :=
  ∀ (ι : Type) [Finite ι] (s : Finset ι) (j : ↥s) (c : ι → Bool) (x : ι → D),
    minimal s c x → AlgebraicClass s j x

def ratioField (s : Finset ι) (j : ↥s) (v : ι → D) :=
  Subfield.closure (Set.range (normalize s j v))

def normalized (s : Finset ι) (j : ↥s) (v : ι → D) (i : ↥s) : ratioField s j v :=
  embed _ ⟨normalize s j v i,i,rfl⟩

def Matched (s : Finset ι) (j : ↥s) (x y : ι → D) : Prop :=
  ∃! F : ratioField s j x ≃+* ratioField s j y,
    ∀ i, F (normalized s j x i) = normalized s j y i

def AlgebraicMatches (D : Submonoid ℂ) : Prop :=
  ∀ (ι : Type) [Finite ι] (s : Finset ι) (j : ↥s) (x y : ι → D),
    AlgebraicClass s j x → ProjectiveType s x y → Matched s j x y

/-- Distinct elements are used at most once in each sum. -/
def Dissociated (D : Submonoid ℂ) : Prop :=
  Function.Injective (fun s : Finset D => ∑ z ∈ s, (z:ℂ))

def dyadicGroup : Set ℂ := Set.range (fun i : ℤ => (2:ℂ)^i)

/-- All integer exponents are allowed in the surrounding group. -/
def dyadicLaurent (t : ℂ) : Set ℂ :=
  Set.range (fun p : ℤ × ℤ => (2:ℂ) ^ p.1 * t ^ p.2)

def boundaryMonoid (t : ℂ) (H : AddSubgroup ℤ) (ht : t ≠ 0) : Submonoid ℂ where
  carrier := {x | ∃ m : ℕ, ∃ i : ℤ, (0 < m ∨ i ∈ H) ∧ x = (2:ℂ)^m * t^i}
  one_mem' := ⟨0,0,.inr H.zero_mem,by simp⟩
  mul_mem' := by
    rintro _ _ ⟨m,i,h,rfl⟩ ⟨n,j,q,rfl⟩
    refine ⟨m+n,i+j,?_,?_⟩
    · rcases h with a|a
      · exact .inl (Nat.add_pos_left a n)
      rcases q with b|b
      · exact .inl (Nat.add_pos_right m b)
      exact .inr (H.add_mem a b)
    · rw [pow_add,zpow_add₀ ht,mul_mul_mul_comm]

end MonoidTrace
end

/- Specification only. Solution does not import this file. -/
namespace PowersOfTwoClaim
open OMA.S_mo_484017 FirstOrder

/-- Theorem 2.2. The ambient formula can use any finite tuple of complex parameters. -/
theorem withParameters (n m : ℕ) (φ : expandedLanguage.Formula (Fin n ⊕ Fin m)) (z : Fin m → ℂ) :
    ∃ ψ : arithmeticLanguage.Formula (Fin n), ∀ v : Fin n → powersOfTwo,
      φ.Realize (Sum.elim (fun i => (v i : ℂ)) z) ↔ ψ.Realize v := by
  sorry

/-- With no parameters, the proposed additional relation in MO484017 cannot exist. -/
theorem conservative : ¬ OMA.S_mo_484017.Target := by
  sorry

/-- Lemma 2.1 in the graph language, with all free variables still ranging over ℂ. -/
theorem countablePredicate {ι : Type} (E₀ : Set ℂ) (h : E₀.Countable)
    (φ : expandedLanguage.Formula ι) :
    DyadicTrace.BD E₀ (fun f => ∃ i, f = (fun v : ι → ℂ => v i))
      (fun v => @Language.Formula.Realize expandedLanguage ℂ (ambientModel E₀) ι φ v) := by
  sorry

open ExponentPlane

/-- Example 7.6. Membership is the inverse image of the positive cone. -/
theorem quotientMonoid (v : ℤ × ℤ) :
    positive (project v) ↔ 0 < v.1 ∨ (v.1 = 0 ∧ (5 : ℤ) ∣ v.2) := by
  sorry

/-- The symmetry of the quotient fixes the first axis and respects the cone. -/
theorem quotientAction :
    Function.Bijective beta ∧ (∀ x y, beta (x + y) = beta x + beta y) ∧
    (∀ w, positive (beta w) ↔ positive w) ∧ ∀ m, beta (m, 0) = (m, 0) := by
  sorry

/-- The symmetry has no lift to an additive automorphism of the exponent group. -/
theorem obstruction :
    ¬ ∃ e : (ℤ × ℤ) ≃+ (ℤ × ℤ), ∀ v, project (e v) = beta (project v) := by
  sorry

/-- For each n the symmetry lifts to an embedding with index coprime to n!. -/
theorem finiteLifts (n : ℕ) :
    ∃ k : ℕ, (k : ZMod 5) = 2 ∧ k.Coprime n.factorial ∧
      (scaleHom k).range.index = k ∧ Function.Injective (scale k) ∧
      (∀ v w, scale k (v + w) = scale k v + scale k w) ∧
      (∀ m, scale k (m, 0) = (m, 0)) ∧
      (∀ v, project (scale k v) = beta (project v)) ∧
      (∀ v, positive (project (scale k v)) ↔ positive (project v)) ∧
      ∀ v, (∃ u, scale k u = v) ↔ (k : ℤ) ∣ v.2 := by
  sorry

/-- Two powers with integer exponents sum to one only in the dyadic case. -/
theorem unitEquation {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {x : K} (hx : 2 ≤ x) (a b : ℤ) :
    x ^ a + x ^ b = 1 ↔ x = 2 ∧ a = -1 ∧ b = -1 := by
  sorry

end PowersOfTwoClaim

noncomputable section
namespace MonoidTrace
open FirstOrder FirstOrder.Language OMA.S_mo_484017 Filter
set_option autoImplicit false
variable {ι κ K : Type} [Field K] {D : Submonoid ℂ}

theorem trace_iff_sums (D : Submonoid ℂ) (hc : (D : Set ℂ).Countable) :
    Conservative D ↔ Sums D := by
  sorry

theorem extends_uniquely (D : Submonoid ℂ) (h : Conservative D)
    (e : D ≃[arithmeticLanguage] D) : ∃! F : generated D ≃+* generated D, Extends e F := by
  sorry

theorem generators_orbit (D : Submonoid ℂ) (hz : (0:ℂ) ∉ D) (fg : Monoid.FG D)
    (hu : Finite (↥D)ˣ) [Finite ι] (x : ι → D) :
    Defined arithmeticLanguage (fun v : ι → D =>
      ∃ e : D ≃[arithmeticLanguage] D, ∀ i, e (x i) = v i) := by
  sorry

theorem trace_iff_minimal_cover (D : Submonoid ℂ) (hc : (D : Set ℂ).Countable) :
    Conservative D ↔ MinimalCover D := by
  sorry

theorem finite_unit_criterion (D : Submonoid ℂ) (hz : (0:ℂ) ∉ D)
    (fg : Monoid.FG D) (hu : Finite (↥D)ˣ) (hr : FiniteRatios D) :
    Conservative D ↔ AutomorphismsExtend D := by
  sorry

theorem finite_criterion (D : Submonoid ℂ) (hz : (0:ℂ) ∉ D) [Finite D] :
    Conservative D ↔ AutomorphismsExtend D := by
  sorry

theorem trace_iff_ultra (D : Submonoid ℂ) (hc : (D : Set ℂ).Countable) :
    Conservative D ↔ UltraCriterion D := by
  sorry

theorem trace_iff_sequences (D : Submonoid ℂ) (hc : (D : Set ℂ).Countable)
    (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ atTop) :
    Conservative D ↔ SequenceTest D u := by
  sorry

theorem parameters_iff (D : Submonoid ℂ) (hc : (D : Set ℂ).Countable) :
    Parameters D ↔ Conservative D ∧ Pointwise D := by
  sorry

theorem rigid_iff_pointwise (D : Submonoid ℂ) (hz : (0:ℂ) ∉ D)
    (fg : Monoid.FG D) (hu : Finite (↥D)ˣ) : Rigid D ↔ Pointwise D := by
  sorry

theorem parameters_iff_rigid (D : Submonoid ℂ) (hz : (0:ℂ) ∉ D)
    (fg : Monoid.FG D) (hu : Finite (↥D)ˣ) (hr : FiniteRatios D) :
    Parameters D ↔ Rigid D := by
  sorry

theorem parameters_iff_pointwise (D : Submonoid ℂ) (hz : (0:ℂ) ∉ D)
    (hc : (D : Set ℂ).Countable) (hr : FiniteRatios D) :
    Parameters D ↔ Pointwise D := by
  sorry

theorem mann_finite_units (D : Submonoid ℂ) (hz : (0:ℂ) ∉ D)
    (fg : Monoid.FG D) (hu : Finite (↥D)ˣ) (hm : Mann D) :
    (Conservative D ↔ AutomorphismsExtend D) ∧ (Parameters D ↔ Rigid D) := by
  sorry

theorem Mann.finite_ratios (h : Mann D) (hz : (0:ℂ) ∉ D) : FiniteRatios D := by
  sorry

theorem projective_criterion (D : Submonoid ℂ) (hz : (0:ℂ) ∉ D)
    (hc : (D : Set ℂ).Countable) (hr : FiniteRatios D) :
    Conservative D ↔ AlgebraicRelations D ∧ AlgebraicMatches D := by
  sorry

theorem mann_criterion (D : Submonoid ℂ) (hz : (0:ℂ) ∉ D)
    (hc : (D : Set ℂ).Countable) (hm : Mann D) :
    Conservative D ↔ AlgebraicRelations D ∧ AlgebraicMatches D := by
  sorry

theorem binary_criterion (D : Submonoid ℂ) (hc : (D : Set ℂ).Countable)
    (two : (2:ℂ) ∈ D) (hd : Dissociated D) : Conservative D := by
  sorry

theorem independent_directions (D : Submonoid ℂ) (hc : (D : Set ℂ).Countable)
    (two : (2:ℂ) ∈ D) {b : ι → ℂ} (hb : LinearIndependent ℚ b)
    (h : ∀ x : D, ∃ i : ι, ∃ n : ℤ, (x : ℂ) = 2 ^ n * b i) : Conservative D := by
  sorry

theorem dyadic_all (D : Submonoid ℂ) (two : (2:ℂ) ∈ D)
    (h : (D : Set ℂ) ⊆ dyadicGroup) : Parameters D := by
  sorry

theorem laurent_submonoid (D : Submonoid ℂ) {t : ℂ} (ht : Transcendental ℚ t)
    (two : (2:ℂ) ∈ D) (h : (D : Set ℂ) ⊆ dyadicLaurent t) : Conservative D := by
  sorry

theorem boundary_separation {t : ℂ} (ht : Transcendental ℚ t) (H : AddSubgroup ℤ) :
    Conservative (boundaryMonoid t H ht.ne_zero) ∧ ¬Parameters (boundaryMonoid t H ht.ne_zero) := by
  sorry

end MonoidTrace
end
