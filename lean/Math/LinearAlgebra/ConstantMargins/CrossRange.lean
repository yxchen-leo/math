module

public import Math.LinearAlgebra.ConstantMargins.TiltCount

/-!
# Full range of a prescribed entry

The permutation decomposition supplies the layers containing the
selected entry and their complement. A choice from each part realizes
any value permitted by the two elementary capacity constraints.
-/

@[expose] public section
noncomputable section
namespace Margin.Cross
open Finset
set_option autoImplicit false

open Tilt
variable {k m n : ℕ}
variable {B : Fin k → Fin k → ℕ}


theorem sample {t : ℕ} (F : Finset (Fin n)) (ha : t ≤ F.card)
    (ht : t ≤ m) (hd : m-t ≤ n-F.card) :
    ∃ s : Finset (Fin n), s.card = m ∧ (s ∩ F).card = t := by
  obtain ⟨u,hu,hc⟩ := exists_subset_card_eq ha
  have hp : m-t ≤ Fᶜ.card := by simpa only [card_compl,Fintype.card_fin] using hd
  obtain ⟨v,hv,hv'⟩ := exists_subset_card_eq hp
  have h : Disjoint u v := disjoint_left.mpr fun _ hx hy => mem_compl.mp (hv hy) (hu hx)
  have e : (u ∪ v) ∩ F = u := by
    ext a
    rw [mem_inter,mem_union]
    exact ⟨fun ⟨hh,hf⟩ => hh.resolve_right (fun hv0 => mem_compl.mp (hv hv0) hf),
      fun hx => ⟨Or.inl hx,hu hx⟩⟩
  refine ⟨u ∪ v,?_,by rw [e,hc]⟩
  rw [card_union_of_disjoint h,hc,hv',Nat.add_sub_of_le ht]

theorem prescribed (hb : hasMargins n B) (e : Cell k) (t : ℕ)
    (ha : t ≤ B e.1 e.2) (ht : t ≤ m) (hd : m-t ≤ n-B e.1 e.2) :
    ∃ A ∈ lowerMatrices m B, (A e.1 e.2).val = t := by
  obtain ⟨P,hp⟩ := layers hb
  rw [← hp] at ha hd
  obtain ⟨s,hs,he⟩ := sample (piece P univ e.1 e.2) ha ht hd
  refine ⟨pick m P s,pick_legal hp hs,?_⟩
  rw [pick_val hs]
  have h : piece P s e.1 e.2 = s ∩ piece P univ e.1 e.2 := by
    ext a
    simp [piece]
  rw [h,he]

theorem cell_values (hm : m ≤ n) (hb : hasMargins n B) (e : Cell k) (t : ℕ) :
    (∃ A ∈ lowerMatrices m B, (A e.1 e.2).val = t) ↔
      m-(n-B e.1 e.2) ≤ t ∧ t ≤ min m (B e.1 e.2) := by
  constructor
  · rintro ⟨A,ha,rfl⟩
    have h₁ := room hm hb ha e.1 e.2
    have h₂ := ((legal_iff _).mp ha).2 e.1 e.2
    have h₃ := (A e.1 e.2).isLt
    omega
  · intro h
    exact prescribed hb e t (by omega) (by omega) (by omega)

theorem two_values (hm : 0 < m) (hn : m < n) (hb : hasMargins n B)
    {e : Cell k} (hp : 0 < B e.1 e.2) (hu : B e.1 e.2 < n) :
    ∃ A ∈ lowerMatrices m B, ∃ D ∈ lowerMatrices m B, A e.1 e.2 ≠ D e.1 e.2 := by
  have he := cell_values hn.le hb e
  obtain ⟨A,ha,ha'⟩ := (he (m-(n-B e.1 e.2))).mpr (by omega)
  obtain ⟨D,hd,hd'⟩ := (he (min m (B e.1 e.2))).mpr (by omega)
  exact ⟨A,ha,D,hd,fun h => by rw [h] at ha';omega⟩

end Margin.Cross
