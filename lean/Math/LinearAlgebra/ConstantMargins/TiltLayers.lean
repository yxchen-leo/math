module

public import Math.LinearAlgebra.ConstantMargins.TiltComplement
public import Mathlib.Data.Finset.Powerset

/-!
# Selecting permutation layers

Every table of margin n decomposes into n permutation matrices.
Selecting m of them gives a legal split. At a fixed row we can
recover the selected layers from the pieces landing in each column.
-/

@[expose] public section
noncomputable section
namespace Margin.Tilt
open Finset Real
set_option autoImplicit false

open Cross
variable {k m n : ℕ} {B : Table k} {A : Box k m}


abbrev Layers (k n : ℕ) := Fin n → Equiv.Perm (Fin k)
variable {P : Layers k n}

def piece (P : Layers k n) (s : Finset (Fin n)) (i j : Fin k) : Finset (Fin n) :=
  s.filter (fun t => P t i = j)

theorem piece_size (P : Layers k n) (s : Finset (Fin n)) (i j : Fin k) :
    (piece P s i j).card = ∑ t ∈ s, scaled (P t) 1 i j := by
  simp only [piece,card_filter,scaled,eq_comm]

def realizes (P : Layers k n) (B : Table k) :=
  ∀ i j, (piece P univ i j).card = B i j

theorem layers (hb : hasMargins n B) : ∃ P : Layers k n, realizes P B := by
  obtain ⟨P,_,he⟩ := decompose hb
  exact ⟨P, fun i j => (piece_size P univ i j).trans (he i j).symm⟩

def pick (m : ℕ) (P : Layers k n) (s : Finset (Fin n)) : Box k m :=
  fun i j => ⟨min (piece P s i j).card m,Nat.lt_succ_of_le (min_le_right _ _)⟩

theorem pick_val {s : Finset (Fin n)} (hs : s.card = m)
    (P : Layers k n) (i j : Fin k) :
    (pick m P s i j).val = (piece P s i j).card :=
  min_eq_left ((card_filter_le _ _).trans_eq hs)

theorem pick_margins {s : Finset (Fin n)} (hs : s.card = m)
    (P : Layers k n) : hasMargins m (entries (pick m P s)) := by
  constructor
  · intro i
    simp only [entries,pick_val hs,piece_size]
    rw [sum_comm]
    simp only [(scaled_mem _ 1).1,sum_const,smul_eq_mul,mul_one,hs]
  · intro j
    simp only [entries,pick_val hs,piece_size]
    rw [sum_comm]
    simp only [(scaled_mem _ 1).2,sum_const,smul_eq_mul,mul_one,hs]

theorem piece_le (P : Layers k n) (s : Finset (Fin n)) (i j : Fin k) :
    piece P s i j ⊆ piece P univ i j :=
  filter_subset_filter _ (subset_univ _)

theorem pick_legal (hp : realizes P B) {s : Finset (Fin n)} (hs : s.card = m) :
    pick m P s ∈ lowerMatrices m B := by
  refine (legal_iff _).mpr ⟨pick_margins hs P,fun i j => ?_⟩
  rw [pick_val hs,← hp]
  exact card_le_card (piece_le _ _ _ _)

theorem recover (P : Layers k n) (i : Fin k) :
    Function.Injective (fun s : Finset (Fin n) => piece P s i) := by
  intro s t h
  ext v
  have he := congrArg (fun f : Fin k → Finset (Fin n) => v ∈ f (P v i)) h
  simpa [piece] using he

end Margin.Tilt
