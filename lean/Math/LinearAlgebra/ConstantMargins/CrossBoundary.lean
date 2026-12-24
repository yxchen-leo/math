module

public import Math.LinearAlgebra.ConstantMargins.CrossSheets

/-!
# Conservation at the switched column

A split of the lifted table projects to two admissible splits of the
base table. Row sums first determine the missing column sum on each
sheet. Conservation at that column then forces the two selected entries
to agree.
-/

@[expose] public section
noncomputable section
namespace Margin.Cross
open Finset
set_option autoImplicit false

variable {k m n : ℕ}
variable {B : Fin k → Fin k → ℕ}


variable {e : Cell k} {A : Bool → Box k m}

def proj (e : Cell k) (U : Box (2*k) m) (b : Bool) (i j : Fin k) : Fin (m+1) :=
  U (label k (b,i)) (label k (wire e b i j,j))

theorem proj_stitch (e : Cell k) (A : Bool → Box k m) :
    proj e (stitch e A) = A := by
  funext b i j
  simp [proj,stitch_at]

theorem stitch_proj {U : Box (2*k) m} (hu : U ∈ lowerMatrices m (lift e B)) :
    stitch e (proj e U) = U := by
  funext x y
  obtain ⟨⟨a,i⟩,rfl⟩ := (label k).surjective x
  obtain ⟨⟨b,j⟩,rfl⟩ := (label k).surjective y
  have h := ((legal_iff _).mp hu).2 (label k (a,i)) (label k (b,j))
  rw [lift,stitch_at] at h
  rw [stitch_at]
  split
  · rename_i he
    rw [he]
    rfl
  · rename_i he
    rw [ite_eq_right he] at h
    exact Fin.ext (Nat.eq_zero_of_le_zero h).symm

theorem stitch_rows (e : Cell k) (A : Bool → Box k m) (b : Bool) (i : Fin k) :
    ∑ v, entries (stitch e A) (label k (b,i)) v = ∑ j, entries (A b) i j := by
  rw [sum_labels]
  simp only [entries,stitch_at,apply_ite Fin.val,Fin.val_zero,sum_ite_eq',mem_univ,ite_true]

theorem stitch_cols (e : Cell k) (A : Bool → Box k m) (b : Bool) (j : Fin k) :
    ∑ u, entries (stitch e A) u (label k (b,j)) =
      ∑ i, entries (A (wire e b i j)) i j := by
  rw [sum_labels]
  simp only [entries,stitch_at,wire_eq e b,apply_ite Fin.val,Fin.val_zero,
    sum_ite_eq',mem_univ,ite_true]

theorem restore_column {V : Table k} (j : Fin k) (hr : ∀ i, ∑ t, V i t = m)
    (hc : ∀ t, t ≠ j → ∑ i, V i t = m) :
    ∑ i, V i j = m := by
  let f := fun t => ∑ i, V i t
  have h : ∑ t, f t = ∑ _ : Fin k, m := by
    unfold f
    rw [sum_comm]
    exact sum_congr rfl (fun i _ => hr i)
  have he : ∑ t ∈ univ.erase j, f t = ∑ _t ∈ univ.erase j, m :=
    sum_congr rfl fun t ht => hc t (mem_erase.mp ht).1
  rw [← sum_erase_add _ f (mem_univ j),← sum_erase_add _ (fun _ => m) (mem_univ j),he] at h
  exact Nat.add_left_cancel h

theorem conserve (h : hasMargins m (entries (stitch e A))) :
    (∀ b, hasMargins m (entries (A b))) ∧ A false e.1 e.2 = A true e.1 e.2 := by
  have hr (b : Bool) (i : Fin k) : ∑ j, entries (A b) i j = m :=
    (stitch_rows e A b i).symm.trans (h.1 _)
  have hu (b : Bool) (j : Fin k) : ∑ i, entries (A (wire e b i j)) i j = m :=
    (stitch_cols e A b j).symm.trans (h.2 _)
  have hc (b : Bool) (j : Fin k) (hj : j ≠ e.2) : ∑ i, entries (A b) i j = m := by
    have he (i : Fin k) : (i,j) ≠ e := fun he => hj (congrArg Prod.snd he)
    simpa only [wire,he,ite_false] using hu b j
  have hh (b : Bool) (j : Fin k) : ∑ i, entries (A b) i j = m := by
    by_cases he : j = e.2
    · subst j
      exact restore_column e.2 (hr b) (hc b)
    · exact hc b j he
  refine ⟨fun b => ⟨hr b,hh b⟩,?_⟩
  have hd := (hh false e.2).trans (hu false e.2).symm
  let f := fun i => entries (A false) i e.2
  let g := fun i => entries (A (wire e false i e.2)) i e.2
  have he : ∑ i ∈ univ.erase e.1, g i = ∑ i ∈ univ.erase e.1, f i := by
    refine sum_congr rfl ?_
    intro i hi
    have hn : (i,e.2) ≠ e := fun hn => (mem_erase.mp hi).1 (congrArg Prod.fst hn)
    simp only [g,f,wire,ite_eq_right hn]
  change ∑ i, f i = ∑ i, g i at hd
  rw [← sum_erase_add _ f (mem_univ e.1),← sum_erase_add _ g (mem_univ e.1),he] at hd
  apply Fin.ext
  simpa only [f,g,entries,wire,Prod.mk.eta,ite_true,Bool.not_false] using Nat.add_left_cancel hd

end Margin.Cross
