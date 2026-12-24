module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Logic.PowersOfTwo.Development

@[expose] public section

namespace PowersOfTwoClaim
open OMA.S_mo_484017 FirstOrder

/-- Theorem 2.2. The ambient formula can use any finite tuple of complex parameters. -/
theorem withParameters (n m : ℕ) (φ : expandedLanguage.Formula (Fin n ⊕ Fin m)) (z : Fin m → ℂ) :
    ∃ ψ : arithmeticLanguage.Formula (Fin n), ∀ v : Fin n → powersOfTwo,
      φ.Realize (Sum.elim (fun i => (v i : ℂ)) z) ↔ ψ.Realize v :=
  (DyadicTrace.with_parameters φ z).elim fun ψ h => ⟨ψ, fun v => (h v).symm⟩

/-- With no parameters, the proposed additional relation in MO484017 cannot exist. -/
theorem conservative : ¬ OMA.S_mo_484017.Target :=
  fun ⟨n, φ, h⟩ => h <|
    (withParameters n 0 (φ.relabel Sum.inl) Fin.elim0).elim fun ψ e =>
      ⟨ψ, fun v => ((e v).symm.trans Language.Formula.realize_relabel).symm⟩

/-- Lemma 2.1 in the graph language, with all free variables still ranging over ℂ. -/
theorem countablePredicate {ι : Type} (E₀ : Set ℂ) (h : E₀.Countable)
    (φ : expandedLanguage.Formula ι) :
    DyadicTrace.BD E₀ (fun f => ∃ i, f = (fun v : ι → ℂ => v i))
      (fun v => @Language.Formula.Realize expandedLanguage ℂ (ambientModel E₀) ι φ v) :=
  DyadicTrace.bounded E₀ h φ

open ExponentPlane

/-- Example 7.6. Membership is the inverse image of the positive cone. -/
theorem quotientMonoid (v : ℤ × ℤ) :
    positive (project v) ↔ 0 < v.1 ∨ (v.1 = 0 ∧ (5 : ℤ) ∣ v.2) :=
  ExponentPlane.project_iff v

/-- The symmetry of the quotient fixes the first axis and respects the cone. -/
theorem quotientAction :
    Function.Bijective beta ∧ (∀ x y, beta (x + y) = beta x + beta y) ∧
    (∀ w, positive (beta w) ↔ positive w) ∧ ∀ m, beta (m, 0) = (m, 0) :=
  ExponentPlane.quotientSymmetry

/-- The symmetry has no lift to an additive automorphism of the exponent group. -/
theorem obstruction :
    ¬ ∃ e : (ℤ × ℤ) ≃+ (ℤ × ℤ), ∀ v, project (e v) = beta (project v) :=
  fun ⟨e, h⟩ => ExponentPlane.noLift e h

/-- For each n the symmetry lifts to an embedding with index coprime to n!. -/
theorem finiteLifts (n : ℕ) :
    ∃ k : ℕ, (k : ZMod 5) = 2 ∧ k.Coprime n.factorial ∧
      (scaleHom k).range.index = k ∧ Function.Injective (scale k) ∧
      (∀ v w, scale k (v + w) = scale k v + scale k w) ∧
      (∀ m, scale k (m, 0) = (m, 0)) ∧
      (∀ v, project (scale k v) = beta (project v)) ∧
      (∀ v, positive (project (scale k v)) ↔ positive (project v)) ∧
      ∀ v, (∃ u, scale k u = v) ↔ (k : ℤ) ∣ v.2 :=
  ExponentPlane.approximants n

/-- Two powers with integer exponents sum to one only in the dyadic case. -/
theorem unitEquation {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {x : K} (hx : 2 ≤ x) (a b : ℤ) :
    x ^ a + x ^ b = 1 ↔ x = 2 ∧ a = -1 ∧ b = -1 :=
  ExponentPlane.twoPowers hx a b

end PowersOfTwoClaim
