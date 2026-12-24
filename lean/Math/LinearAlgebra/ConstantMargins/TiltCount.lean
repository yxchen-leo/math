module

public import Math.LinearAlgebra.ConstantMargins.TiltLayers

/-!
# A multiplicity bound for one row

Grouping all m-subsets of the n permutation layers by the split they
produce gives a lower bound for the sum of row multiplicities. The
other rows may have arbitrary support in this argument.
-/

@[expose] public section
noncomputable section
namespace Margin.Tilt
open Finset Real
set_option autoImplicit false

open Cross
variable {k m n : ℕ} {B : Table k} {A : Box k m}


variable {P : Layers k n}

def choices (B : Table k) (A : Box k m) (i : Fin k) : ℕ :=
  ∏ j, (B i j).choose (A i j).val

def draws (m n : ℕ) : Finset (Finset (Fin n)) := univ.powersetCard m

theorem draws_card (m n : ℕ) : (draws m n).card = n.choose m := by
  simp [draws,card_powersetCard]

theorem draw_size {s : Finset (Fin n)} (hs : s ∈ draws m n) : s.card = m :=
  (mem_powersetCard.mp hs).2

theorem legal_nonempty (hm : m ≤ n) (hb : hasMargins n B) :
    (lowerMatrices m B).Nonempty := by
  obtain ⟨P,hp⟩ := layers hb
  have h : 0 < (draws m n).card := (draws_card m n).symm ▸ Nat.choose_pos hm
  obtain ⟨s,hs⟩ := card_pos.mp h
  exact ⟨_,pick_legal hp (draw_size hs)⟩

theorem multiplicity (hp : realizes P B) (A : Box k m) (i : Fin k) :
    ((draws m n).filter (fun s => pick m P s = A)).card ≤ choices B A i := by
  let boxes : Finset (Fin k → Finset (Fin n)) :=
    Fintype.piFinset (fun j => (piece P univ i j).powersetCard (A i j).val)
  have hc : boxes.card = choices B A i := by
    simp only [boxes,Fintype.card_piFinset,card_powersetCard,hp i,choices]
  rw [← hc]
  refine card_le_card_of_injOn (fun s => piece P s i) ?_ (recover P i).injOn
  intro s hs
  obtain ⟨hs,he⟩ := mem_filter.mp hs
  refine Fintype.mem_piFinset.mpr (fun j => mem_powersetCard.mpr ⟨piece_le _ _ _ _,?_⟩)
  rw [← he,pick_val (draw_size hs)]

theorem total_choices (hb : hasMargins n B) (i : Fin k) (m : ℕ) :
    n.choose m ≤ ∑ A ∈ lowerMatrices m B, choices B A i := by
  obtain ⟨P,hp⟩ := layers hb
  have h : Set.MapsTo (pick m P) ↑(draws m n) ↑(lowerMatrices m B) :=
    fun _ hs => pick_legal hp (draw_size hs)
  rw [← draws_card,card_eq_sum_card_fiberwise h]
  exact sum_le_sum fun A _ => multiplicity hp A i

end Margin.Tilt
