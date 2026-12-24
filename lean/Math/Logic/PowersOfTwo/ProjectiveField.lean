module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Logic.PowersOfTwo.ProjectiveTypes

/-!
# Extending a projective type to a field isomorphism

The denominator of each expression is nonzero everywhere. The zero
set of a scaling-invariant expression is therefore defined by its
numerator and is itself invariant under scaling.
-/

@[expose] public section
noncomputable section
namespace MonoidTrace
open FirstOrder FirstOrder.Language OMA.S_mo_484017
set_option autoImplicit false

variable {ι κ : Type} {D : Submonoid ℂ}

def Homogeneous (s : Finset ι) (f : (ι → D) → ℂ) : Prop :=
  (∀ v w, proportional s v w → f v = f w) ∧
    ∃ p q : (ι → D) → ℂ, Diff p ∧ Diff q ∧ (∀ v, q v ≠ 0) ∧ ∀ v, f v = p v / q v

variable {s : Finset ι} {f g : (ι → D) → ℂ}

lemma constant_homogeneous (s : Finset ι) (a : ℂ)
    (p : Diff (fun _ : ι → D => a)) : Homogeneous s (fun _ : ι → D => a) :=
  ⟨fun _ _ _ => rfl,_,_,p,PositiveSum.one.diff,fun _ => one_ne_zero,fun _ => (div_one _).symm⟩

lemma ratio_homogeneous (hz : (0:ℂ) ∉ D) (s : Finset ι) (j i : ↥s) :
    Homogeneous s (fun v : ι → D => normalize s j v i) :=
  ⟨fun _ _ h => congrFun (h.normalize_eq hz j) i,_,_,Diff.var i.val,Diff.var j.val,
    fun _ => val_ne hz _,fun _ => rfl⟩

lemma Homogeneous.neg (p : Homogeneous s f) : Homogeneous s (fun v => -f v) := by
  obtain ⟨h,a,b,ha,hb,n,t⟩ := p
  exact ⟨fun v w e => congrArg Neg.neg (h v w e),_,_,ha.neg,hb,n,
    fun v => by simp only [t,neg_div]⟩

lemma Homogeneous.add (p : Homogeneous s f) (q : Homogeneous s g) :
    Homogeneous s (fun v => f v + g v) := by
  obtain ⟨h,a,b,ha,hb,n,t⟩ := p
  obtain ⟨k,c,d,hc,hd,l,u⟩ := q
  refine ⟨fun v w e => congrArg₂ (· + ·) (h v w e) (k v w e),_,_,
    (ha.mul hd).add (hc.mul hb),hb.mul hd,fun v => mul_ne_zero (n v) (l v),?_⟩
  intro v
  simp only [t,u]
  field_simp [n v,l v]

lemma Homogeneous.mul (p : Homogeneous s f) (q : Homogeneous s g) :
    Homogeneous s (fun v => f v * g v) := by
  obtain ⟨h,a,b,ha,hb,n,t⟩ := p
  obtain ⟨k,c,d,hc,hd,l,u⟩ := q
  exact ⟨fun v w e => congrArg₂ (· * ·) (h v w e) (k v w e),_,_,
    ha.mul hc,hb.mul hd,fun v => mul_ne_zero (n v) (l v),
    fun v => by simp only [t,u,div_mul_div_comm]⟩

variable {x y : ι → D}

lemma Homogeneous.vanish (p : Homogeneous s f) (hs : Sums D) (h : ProjectiveType s x y) :
    f x = 0 ↔ f y = 0 := by
  obtain ⟨k,a,b,ha,_,n,t⟩ := p
  apply h (fun v => f v = 0) _ (fun v w e => by simp only [k v w e])
  exact (ha.isZero hs).congr (fun v => by simp [t,n v])

def projectiveAgreement (hs : Sums D) (h : ProjectiveType s x y) : Agreement ℂ :=
  Agreement.ofEvaluations (Homogeneous s (D:=D)) (constant_homogeneous _ _ PositiveSum.one.diff)
    (constant_homogeneous _ _ PositiveSum.zero.diff) Homogeneous.neg Homogeneous.add
    Homogeneous.mul (Pi.evalRingHom _ x) (Pi.evalRingHom _ y)
    (fun _ p => p.vanish hs h)

theorem Sums.match_ratios (hs : Sums D) (hz : (0:ℂ) ∉ D) (j : ↥s)
    (h : ProjectiveType s x y) : Matched s j x y := by
  let e := projectiveAgreement hs h
  have hv (i : ↥s) : e.R (normalize s j x i) (normalize s j y i) :=
    ⟨_,ratio_homogeneous hz s j i,rfl,rfl⟩
  exact e.onRange (normalize s j x) (normalize s j y) hv

end MonoidTrace
end
