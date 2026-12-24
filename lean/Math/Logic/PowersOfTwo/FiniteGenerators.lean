module

public import Mathlib.GroupTheory.Finiteness
public import Mathlib.Algebra.Group.Submonoid.Membership
public import Mathlib.Algebra.Group.Units.Basic
public import Mathlib.Data.Set.Finite.Lattice

/-!
# A canonical finite set of generators

A nonunit factorization makes a generator redundant in a cancellative
monoid. Conversely a primitive element is a unit or an associate of a
member of any given generating set. Both arguments allow torsion.
-/

@[expose] public section
noncomputable section
namespace MonoidTrace
set_option autoImplicit false
variable {M : Type} [CommMonoid M]

/-- Units and irreducibles together, defined by one factorization test. -/
def atoms (M : Type) [CommMonoid M] : Set M :=
  {x | ∀ a b : M, a*b = x → IsUnit a ∨ IsUnit b}

lemma factor_left {a b : M} (h : a*b ∈ atoms M) : a ∈ atoms M := by
  rintro x y rfl
  rcases h x (y*b) (mul_assoc ..).symm with hx|hy
  · exact Or.inl hx
  · exact Or.inr (isUnit_of_mul_isUnit_left hy)

lemma generator_associate {s : Set M} {x : M} (hx : x ∈ Submonoid.closure s)
    (h : x ∈ atoms M) : ∃ a ∈ insert (1:M) s, ∃ b : M, IsUnit b ∧ x = a*b := by
  induction hx using Submonoid.closure_induction with
  | mem a ha => exact ⟨a,Set.mem_insert_of_mem _ ha,1,isUnit_one,(mul_one _).symm⟩
  | one => exact ⟨1,Set.mem_insert _ _,1,isUnit_one,(mul_one _).symm⟩
  | mul a b _ _ ia ib =>
    rcases h a b rfl with ha|hb
    · obtain ⟨t,ht,u,hu,e⟩ := ib (factor_left (b:=a) (by rwa [mul_comm]))
      exact ⟨t,ht,a*u,ha.mul hu,by rw [e,mul_left_comm]⟩
    · obtain ⟨t,ht,u,hu,e⟩ := ia (factor_left h)
      exact ⟨t,ht,u*b,hu.mul hb,by rw [e,mul_assoc]⟩

theorem atoms_finite (M : Type) [CommMonoid M] (fg : Monoid.FG M) (hu : Finite Mˣ) :
    (atoms M).Finite := by
  obtain ⟨s,hs,hf⟩ := Monoid.fg_iff.mp fg
  let U := Set.range (fun u : Mˣ => (u:M))
  have f : U.Finite := Set.finite_range _
  apply ((hf.insert 1).image2 (· * ·) f).subset
  intro x hx
  obtain ⟨a,ha,b,⟨u,rfl⟩,e⟩ :=
    generator_associate (s:=s) (by rw [hs]; exact Submonoid.mem_top x) hx
  exact ⟨a,ha,_,⟨u,rfl⟩,e.symm⟩

private theorem erase_generator [DecidableEq M] {s : Finset M} {x y : M}
    (h : y ∈ Submonoid.closure (s : Set M)) (hxy : ¬ x ∣ y) :
    y ∈ Submonoid.closure (↑(s.erase x) : Set M) := by
  induction h using Submonoid.closure_induction with
  | mem z hz =>
    apply Submonoid.subset_closure
    exact Finset.mem_erase.mpr ⟨fun e => hxy (e ▸ dvd_refl x),hz⟩
  | one => exact Submonoid.one_mem _
  | mul a b _ _ ha hb =>
    exact Submonoid.mul_mem _ (ha fun h => hxy (dvd_mul_of_dvd_left h b))
      (hb fun h => hxy (dvd_mul_of_dvd_right h a))

private lemma proper_factor (cancel : ∀ a b c : M, a*b = a*c → b = c)
    {a b : M} (hb : ¬IsUnit b) : ¬ a*b ∣ a := by
  rintro ⟨c,h⟩
  apply hb
  exact isUnit_iff_exists_inv.mpr ⟨c,cancel a _ _ (by rw [← mul_assoc,← h,mul_one])⟩

theorem atoms_generate (M : Type) [CommMonoid M] (fg : Monoid.FG M)
    (cancel : ∀ a b c : M, a*b = a*c → b = c) :
    Submonoid.closure (atoms M) = ⊤ := by
  classical
  obtain ⟨t,ht,hf⟩ := Monoid.fg_iff.mp fg
  obtain ⟨s,hs⟩ : ∃ s : Finset M, Submonoid.closure (s : Set M) = ⊤ :=
    ⟨hf.toFinset,by simpa using ht⟩
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases h : (s : Set M) ⊆ atoms M
    · exact top_unique (hs.ge.trans (Submonoid.closure_mono h))
    obtain ⟨x,hx,hn⟩ := Set.not_subset.mp h
    change ¬ ∀ a b, a*b = x → IsUnit a ∨ IsUnit b at hn
    push Not at hn
    obtain ⟨a,b,rfl,ha,hb⟩ := hn
    apply ih (s.erase (a*b)) (Finset.erase_ssubset hx)
    apply top_unique
    rw [← hs]
    apply Submonoid.closure_le.mpr
    intro u hu
    by_cases eq : u = a*b
    · subst u
      have all (z : M) : z ∈ Submonoid.closure (s:Set M) := by rw [hs]; exact Submonoid.mem_top _
      exact Submonoid.mul_mem _ (erase_generator (all a) (proper_factor cancel hb))
        (erase_generator (all b) (by rw [mul_comm a b]; exact proper_factor cancel ha))
    · exact Submonoid.subset_closure (Finset.mem_erase.mpr ⟨eq,hu⟩)

end MonoidTrace
end
