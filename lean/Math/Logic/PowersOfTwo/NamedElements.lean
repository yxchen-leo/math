module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Logic.PowersOfTwo.FieldExtension

/-!
# Constants on the monoid and denominators in its field

A formula defining a point provides a constant graph. An element of the
generated field may require a quotient, but the denominator is independent
of the input tuple.
-/

@[expose] public section
noncomputable section
namespace MonoidTrace
open FirstOrder FirstOrder.Language OMA.S_mo_484017
set_option autoImplicit false

variable {ι κ : Type} {D : Submonoid ℂ}

lemma Pointwise.graph (p : Pointwise D) (a : D) :
    Graph arithmeticLanguage (fun _ : ι → D => a) :=
  fun _ _ j => (p a).pull (fun _ => j)

variable {f g : (ι → D) → ℂ}

lemma Diff.congr (p : Diff f) (h : ∀ v, f v = g v) : Diff g := funext h ▸ p

def IntegralConstant (D : Submonoid ℂ) (ι : Type) (a : ℂ) : Prop :=
  Diff (fun _ : ι → D => a)

def Fraction (D : Submonoid ℂ) (ι : Type) (z : ℂ) : Prop :=
  ∃ a b : ℂ, IntegralConstant D ι a ∧ IntegralConstant D ι b ∧ b ≠ 0 ∧ z = a / b

lemma IntegralConstant.frac {a : ℂ} (p : IntegralConstant D ι a) : Fraction D ι a :=
  ⟨a,1,p,PositiveSum.one.diff,one_ne_zero,(div_one _).symm⟩

lemma Pointwise.frac (p : Pointwise D) (ι : Type) {z : ℂ} (hz : z ∈ generated D) :
    Fraction D ι z := by
  change z ∈ Subfield.closure (D : Set ℂ) at hz
  induction hz using Subfield.closure_induction with
  | mem z hz =>
    apply IntegralConstant.frac
    exact (PositiveSum.single (p.graph ⟨z,hz⟩)).diff
  | one => exact IntegralConstant.frac PositiveSum.one.diff
  | neg z _ h =>
    obtain ⟨a,b,ha,hb,h,rfl⟩ := h
    exact ⟨-a,b,Diff.neg ha,hb,h,(neg_div _ _).symm⟩
  | inv z _ h =>
    obtain ⟨a,b,ha,hb,h,rfl⟩ := h
    by_cases q : a = 0
    · rw [q,zero_div,inv_zero]
      exact IntegralConstant.frac PositiveSum.zero.diff
    exact ⟨b,a,hb,ha,q,inv_div ..⟩
  | mul x y _ _ u v =>
    obtain ⟨a,b,ha,hb,h,rfl⟩ := u
    obtain ⟨c,d,hc,hd,k,rfl⟩ := v
    exact ⟨a*c,b*d,Diff.mul ha hc,Diff.mul hb hd,mul_ne_zero h k,div_mul_div_comm ..⟩
  | add x y _ _ u v =>
    obtain ⟨a,b,ha,hb,h,rfl⟩ := u
    obtain ⟨c,d,hc,hd,k,rfl⟩ := v
    exact ⟨a*d+c*b,b*d,Diff.add (Diff.mul ha hd) (Diff.mul hc hb),Diff.mul hb hd,
      mul_ne_zero h k,by field_simp⟩

def Cleared (f : (ι → D) → ℂ) : Prop :=
  ∃ b : ℂ, IntegralConstant D ι b ∧ b ≠ 0 ∧ Diff (fun v => b * f v)

lemma Cleared.congr (p : Cleared f) (h : ∀ v, f v = g v) : Cleared g := funext h ▸ p

lemma Cleared.add (p : Cleared f) (q : Cleared g) :
    Cleared (fun v => f v + g v) := by
  obtain ⟨b,hb,h,p⟩ := p
  obtain ⟨d,hd,k,q⟩ := q
  exact ⟨b*d,Diff.mul hb hd,mul_ne_zero h k,
    ((Diff.mul hd p).add (Diff.mul hb q)).congr (fun v => by ring)⟩

lemma Diff.scaled (t : Diff f) (p : Pointwise D) (z : generated D) :
    Cleared (fun v => (z : ℂ) * f v) := by
  obtain ⟨a,b,ha,hb,hn,h⟩ := p.frac ι z.property
  exact ⟨b,hb,hn,(Diff.mul ha t).congr (fun v => by rw [h,← mul_assoc,mul_div_cancel₀ _ hn])⟩

lemma Cleared.test (p : Cleared f) (hs : Sums D) :
    Defined arithmeticLanguage (fun v => f v = 0) := by
  obtain ⟨b,_,hn,q⟩ := p
  exact (q.isZero hs).congr (fun v => by simp [hn])

end MonoidTrace
end
