module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Logic.PowersOfTwo.IntegerBinary
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Dyadic multiples of linearly independent directions

Project a sum to each rational coordinate. The integer exponents giving
the coefficient of that direction are determined by its binary expansion.
-/

@[expose] public section
noncomputable section
namespace MonoidTrace
open FirstOrder FirstOrder.Language OMA.S_mo_484017
set_option autoImplicit false

variable {ι κ : Type} {D : Submonoid ℂ}

namespace Binary
open scoped Classical

variable {b : ι → ℂ} {g : D → ι} {e : D → ℤ}

def codes (g : D → ι) (e : D → ℤ) (s : Finset D) : ι →₀ ℚ :=
  ∑ x ∈ s, Finsupp.single (g x) ((2:ℚ) ^ e x)

def positions (g : D → ι) (e : D → ℤ) (s : Finset D) (i : ι) : Finset ℤ :=
  (s.filter (fun x => g x = i)).image e

lemma coordinate (h : ∀ x : D, (x:ℂ) = (2:ℂ) ^ e x * b (g x)) (s : Finset D) (i : ι) :
    codes g e s i = ∑ k ∈ positions g e s i, (2:ℚ)^k := by
  have hin : Set.InjOn e (s.filter (fun x => g x = i) : Set D) := by
    intro x hx y hy eq
    apply Subtype.ext
    rw [h x,h y,eq,(Finset.mem_filter.mp hx).2,(Finset.mem_filter.mp hy).2]
  rw [codes,Finsupp.finsetSum_apply,positions,Finset.sum_image hin,Finset.sum_filter]
  simp only [Finsupp.single_apply]

lemma decode (h : ∀ x : D, (x:ℂ) = (2:ℂ) ^ e x * b (g x)) (s : Finset D) :
    Finsupp.linearCombination ℚ b (codes g e s) = ∑ x ∈ s, (x:ℂ) := by
  rw [codes,map_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finsupp.linearCombination_single,Algebra.smul_def,h x]
  simp

lemma recover (h : ∀ x : D, (x:ℂ) = (2:ℂ) ^ e x * b (g x)) (s : Finset D) (x : D) :
    e x ∈ positions g e s (g x) ↔ x ∈ s := by
  constructor
  · intro p
    obtain ⟨y,hy,u⟩ := Finset.mem_image.mp p
    obtain ⟨hy,t⟩ := Finset.mem_filter.mp hy
    have eq : y = x := Subtype.ext (by rw [h y,h x,u,t])
    exact eq ▸ hy
  · intro hx
    exact Finset.mem_image_of_mem e (Finset.mem_filter.mpr ⟨hx,rfl⟩)

theorem dissociated (hb : LinearIndependent ℚ b)
    (h : ∀ x : D, (x:ℂ) = (2:ℂ) ^ e x * b (g x)) : Dissociated D := by
  intro s t a
  have p : codes g e s = codes g e t := hb ((decode h s).trans (a.trans (decode h t).symm))
  have q (i : ι) : positions g e s i = positions g e t i :=
    unique_binary _ _ ((coordinate h s i).symm.trans
      ((congrArg (fun f : ι →₀ ℚ => f i) p).trans (coordinate h t i)))
  ext x
  rw [← recover h s x,q,recover h t x]

end Binary

theorem independent_directions (D : Submonoid ℂ) (hc : (D : Set ℂ).Countable)
    (two : (2:ℂ) ∈ D) {b : ι → ℂ} (hb : LinearIndependent ℚ b)
    (h : ∀ x : D, ∃ i : ι, ∃ n : ℤ, (x : ℂ) = 2 ^ n * b i) : Conservative D := by
  choose g e u using h
  exact binary_criterion D hc two (Binary.dissociated hb u)

end MonoidTrace
end
