module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Logic.PowersOfTwo.GeneratorOrbit

/-!
# Defining full graph orbits of finite tuples

A finite formula selects the possible images of the generating tuple.
Words in this tuple transfer the formula to arbitrary elements.
-/

@[expose] public section
noncomputable section
namespace MonoidTrace
open FirstOrder FirstOrder.Language OMA.S_mo_484017
set_option autoImplicit false

variable {ι κ : Type} {D : Submonoid ℂ}

lemma Graph.transport {f : (ι → D) → D} (p : Graph arithmeticLanguage f)
    (e : D ≃[arithmeticLanguage] D) (v : ι → D) :
    f (e ∘ v) = e (f v) := by
  let w : ι ⊕ Unit → D := Sum.elim v (fun _ => f v)
  exact ((p Sum.inl (Sum.inr ())).symmetry e w).mpr rfl

/-- The orbit is given by one internal formula, without parameters. -/
theorem orbit_formula (hu : (atoms D).Finite) (hg : Submonoid.closure (atoms D) = ⊤)
    [Finite ι] (x : ι → D) :
    Defined arithmeticLanguage (fun v : ι → D =>
      ∃ e : D ≃[arithmeticLanguage] D, ∀ i, e (x i) = v i) := by
  classical
  let _ : Fintype (atoms D) := hu.fintype
  choose t g h using atom_word hg
  have q := (same_listing_defined hu).pull (Sum.inr : atoms D → ι ⊕ atoms D)
  have a : Defined arithmeticLanguage (fun v : ι ⊕ atoms D → D =>
      ∀ i, t (x i) (v ∘ Sum.inr) = v (.inl i)) :=
    Defined.allOf (T:=fun i v => t (x i) (v ∘ Sum.inr) = v (.inl i))
      (fun i => g (x i) Sum.inr (.inl i))
  apply (q.conj a).bind.congr
  intro v
  change (∃ w : atoms D → D, SameType arithmeticLanguage (listing D) w ∧
    ∀ i, t (x i) w = v i) ↔ _
  constructor
  · rintro ⟨w,hw,p⟩
    obtain ⟨e,he⟩ := listing_orbit hu hg hw
    have we : e ∘ listing D = w := funext he
    refine ⟨e,fun i => ?_⟩
    have hd := (g (x i)).transport e (listing D)
    rw [we,h] at hd
    exact hd.symm.trans (p i)
  · rintro ⟨e,he⟩
    refine ⟨e ∘ listing D,fun φ => (StrongHomClass.realize_formula e φ).symm,fun i => ?_⟩
    rw [(g (x i)).transport,h,he]

theorem nonzero_cancel (hz : (0:ℂ) ∉ D) : ∀ x y z : D, x*y = x*z → y = z := by
  intro x y z h
  have hx : (x:ℂ) ≠ 0 := fun e => hz (e ▸ x.property)
  exact Subtype.ext (mul_left_cancel₀ hx (congrArg (fun t : D => (t:ℂ)) h))

theorem generators_orbit (D : Submonoid ℂ) (hz : (0:ℂ) ∉ D) (fg : Monoid.FG D)
    (hu : Finite (↥D)ˣ) [Finite ι] (x : ι → D) :
    Defined arithmeticLanguage (fun v : ι → D =>
      ∃ e : D ≃[arithmeticLanguage] D, ∀ i, e (x i) = v i) :=
  orbit_formula (atoms_finite _ fg hu) (atoms_generate _ fg (nonzero_cancel hz)) x

theorem countable_of_fg (D : Submonoid ℂ) (fg : Monoid.FG D) :
    (D : Set ℂ).Countable := by
  obtain ⟨s,hs,hf⟩ := Monoid.fg_iff.mp fg
  let _ : Fintype s := hf.fintype
  let p (l : List s) : D := (l.map Subtype.val).prod
  have onto : Function.Surjective p := by
    intro x
    have hx : x ∈ Submonoid.closure s := by rw [hs]; exact Submonoid.mem_top _
    induction hx using Submonoid.closure_induction with
    | mem x h => exact ⟨[⟨x,h⟩],by simp [p]⟩
    | one => exact ⟨[],rfl⟩
    | mul a b _ _ ha hb =>
      obtain ⟨l,rfl⟩ := ha
      obtain ⟨r,rfl⟩ := hb
      exact ⟨l++r,by simp [p]⟩
  exact Countable.to_set (onto.countable)

end MonoidTrace
end
