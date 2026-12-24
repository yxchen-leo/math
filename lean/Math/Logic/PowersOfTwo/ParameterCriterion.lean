module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Logic.PowersOfTwo.CoefficientBasis

/-!
# Eliminating arbitrary complex parameters

All sets of variables are allowed. Only finitely many variables occur
in each formula. The extra requirement, compared with the parameter-free
criterion, is that each monoid element be individually definable.
-/

@[expose] public section
noncomputable section
namespace MonoidTrace
open FirstOrder FirstOrder.Language OMA.S_mo_484017
set_option autoImplicit false

variable {ι κ : Type} {D : Submonoid ℂ}

variable {f g : (ι → D) → ℂ}

lemma Combination.congr (p : Combination f) (h : ∀ v, f v = g v) : Combination g :=
  funext h ▸ p

lemma Combination.const (c : ℂ) : Combination (fun _ : ι → D => c) :=
  (term c PositiveSum.one.diff).congr fun _ => mul_one _

lemma Combination.var (i : ι) : Combination (fun v : ι → D => (v i : ℂ)) :=
  (term 1 (Diff.var i)).congr fun _ => one_mul _

lemma Combination.pull (p : Combination f) (m : ι → κ) :
    Combination (fun v : κ → D => f (v ∘ m)) :=
  Combination.rec (motive := fun u _ => Combination (fun v : κ → D => u (v ∘ m)))
    (fun c {_} h => term c (h.pull m)) (fun _ _ ih jh => ih.add jh) p

lemma Combination.mul_term (p : Combination f) (c : ℂ) (q : Diff g) :
    Combination (fun v => f v * (c * g v)) :=
  Combination.rec (motive := fun u _ => Combination (fun v => u v * (c * g v)))
    (fun a {_} h => (term (a * c) (h.mul q)).congr fun _ => mul_mul_mul_comm _ _ _ _)
    (fun _ _ ih jh => (ih.add jh).congr fun _ => (add_mul _ _ _).symm) p

lemma Combination.mul (p : Combination f) (q : Combination g) :
    Combination (fun v => f v * g v) :=
  Combination.rec (motive := fun u _ => Combination (fun v => f v * u v))
    (fun c {_} h => p.mul_term c h)
    (fun _ _ ih jh => (ih.add jh).congr fun _ => (mul_add _ _ _).symm) q

lemma Combination.neg (p : Combination f) : Combination (fun v => -f v) :=
  ((Combination.const (-1)).mul p).congr fun _ => neg_one_mul _

variable {A : Type} {S : (A → ℂ) → Prop}

lemma paramPolynomial {x : A → ℂ} (p : DyadicTrace.Expr S x) (m : (ι → D) → A)
    (h : ∀ f, S f → Combination (fun v => f (m v))) : Combination (fun v => x (m v)) := by
  induction p with
  | gen he => exact h _ he
  | zero => exact Combination.const 0
  | one => exact Combination.const 1
  | add _ _ ih jh => exact ih.add jh
  | neg _ ih => exact ih.neg
  | mul _ _ ih jh => exact ih.mul jh

theorem Sums.withCoefficients (hs : Sums D) (hp : Pointwise D) {P : A → Prop}
    (p : DyadicTrace.BD (D : Set ℂ) S P) (m : (ι → D) → A)
    (h : ∀ f, S f → Combination (fun v => f (m v))) :
    Defined arithmeticLanguage (fun v => P (m v)) := by
  induction p generalizing ι with
  | atom he => exact (paramPolynomial he m h).isZero hp hs
  | neg _ ih => exact (ih m h).neg
  | conj _ _ ih jh => exact (ih m h).conj (jh m h)
  | someD _ ih =>
    have a := ih (ι := ι ⊕ Unit) (fun v => (m (v ∘ Sum.inl),v (.inr ()))) (by
      rintro _ (rfl | ⟨f,hf,rfl⟩)
      · exact Combination.var (D:=D) (Sum.inr () : ι ⊕ Unit)
      · exact (h _ hf).pull Sum.inl)
    apply a.bind.congr
    intro v
    exact ⟨fun ⟨w,hw⟩ => ⟨w (),hw⟩,fun ⟨u,hu⟩ => ⟨fun _ => u,hu⟩⟩

theorem Sums.parameters (hs : Sums D) (hp : Pointwise D) (hc : (D : Set ℂ).Countable) :
    Parameters D := by
  intro ι κ φ z
  apply hs.withCoefficients hp (DyadicTrace.bounded D hc φ)
    (fun v => Sum.elim (fun i => (v i : ℂ)) z)
  rintro _ ⟨i,rfl⟩
  cases i with
  | inl j => exact Combination.var j
  | inr k => exact Combination.const (z k)

theorem Parameters.plain (h : Parameters D) : Conservative D := by
  let _ : expandedLanguage.Structure ℂ := ambientModel D
  intro n φ
  obtain ⟨ψ,hψ⟩ := h (Fin n) Empty (φ.relabel Sum.inl) Empty.elim
  exact ⟨ψ,fun v => ((hψ v).trans Formula.realize_relabel).symm⟩

theorem Parameters.named (h : Parameters D) : Pointwise D := by
  intro a
  let φ : expandedLanguage.Formula (Unit ⊕ Unit) :=
    Term.equal (.var (.inr ())) (.var (.inl ()))
  apply (h Unit Unit φ (fun _ => (a:ℂ))).congr
  intro v
  change (a:ℂ) = (v ():ℂ) ↔ _
  exact Subtype.val_inj

theorem parameters_iff (D : Submonoid ℂ) (hc : (D : Set ℂ).Countable) :
    Parameters D ↔ Conservative D ∧ Pointwise D :=
  ⟨fun p => ⟨p.plain,p.named⟩,fun p => p.1.sums.parameters p.2 hc⟩

end MonoidTrace
end
