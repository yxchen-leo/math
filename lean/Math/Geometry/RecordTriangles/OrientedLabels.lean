module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Geometry.RecordTriangles.IsoSharp

/-!
# Oriented triples with a distinguished longest edge

The strict inequality on the last side breaks a tie between the two
longest sides. The reversed order of the two shorter entries is included
only for a scalene triangle.
-/

@[expose] public section
namespace LatticeTriangles.Marks
open Finset OMA.S_oeis_a372916
set_option autoImplicit false

abbrev Label := ℕ × ℕ × ℕ

def charged (l : Label) : Prop := l.2.1 ≤ l.1 ∧ l.2.2 < l.1

def signature (l : Label) := [l.1,l.2.1,l.2.2].mergeSort (· ≤ ·)

def down : List ℕ → Label
  | [a,b,c] => (c,b,a)
  | _ => (0,0,0)

def up : List ℕ → Label
  | [a,b,c] => (c,a,b)
  | _ => (0,0,0)

def orientedLabels (n : ℕ) : Finset Label :=
  (classes n).image down ∪ ((classes n).filter fun l => l.Nodup).image up

variable {n a b c : ℕ} {l : List ℕ}

theorem sorted_sides (l : List ℕ) : (l.mergeSort (· ≤ ·)).Pairwise (· ≤ ·) := by
  simpa using List.pairwise_mergeSort (le := fun a b : ℕ => decide (a ≤ b))
    (by simp; omega) (by simp; omega) l

theorem sort_iff (h : a ≤ b) (h' : b ≤ c) :
    l.mergeSort (· ≤ ·) = [a,b,c] ↔ l.Perm [a,b,c] := by
  constructor
  · intro e
    rw [← e]
    exact (List.mergeSort_perm _ _).symm
  · intro e
    apply List.Perm.eq_of_pairwise' (sorted_sides l) (by simp [h,h',h.trans h'])
    exact (List.mergeSort_perm _ _).trans e

theorem class_list (hl : l ∈ classes n) :
    ∃ a b c, l = [a,b,c] ∧ a ≤ b ∧ b ≤ c ∧ a < c := by
  obtain ⟨⟨p,q,r⟩,hp,rfl⟩ := mem_image.mp hl
  obtain ⟨hn,ha⟩ := (mem_filter.mp hp).2
  let t := [squaredLength p q,squaredLength p r,squaredLength q r]
  have hlen : (t.mergeSort (· ≤ ·)).length = 3 := (List.mergeSort_perm _ _).length_eq
  have hs := sorted_sides t
  have he : (t.mergeSort (· ≤ ·)).Perm t := List.mergeSort_perm _ _
  change ∃ a b c, t.mergeSort (· ≤ ·) = [a,b,c] ∧ _
  generalize t.mergeSort (· ≤ ·) = s at *
  obtain ⟨a,b,c,rfl⟩ : ∃ a b c, s = [a,b,c] := by
    match s with
    | [a,b,c] => exact ⟨a,b,c,rfl⟩
    | [] | [_] | [_,_] | _::_::_::_::_ => simp at hlen
  simp at hs
  refine ⟨a,b,c,rfl,by omega,by omega,?_⟩
  by_contra! h
  have same (x : ℕ) (hx : x ∈ t) : x = a := by
    have hh := he.mem_iff.mpr hx
    simp at hh
    omega
  have h₁ := same (squaredLength p q) (by simp [t])
  have h₂ := same (squaredLength p r) (by simp [t])
  have h₃ := same (squaredLength q r) (by simp [t])
  exact no_equilateral hn ha (h₁.trans h₂.symm) (h₃.trans h₁.symm)

theorem down_signature (hl : l ∈ classes n) :
    signature (down l) = l ∧ charged (down l) := by
  obtain ⟨a,b,c,rfl,h,h',h''⟩ := class_list hl
  refine ⟨(sort_iff h h').mpr ?_,h',h''⟩
  exact List.reverse_perm [a,b,c]

theorem up_signature (hl : l ∈ (classes n).filter fun r => r.Nodup) :
    signature (up l) = l ∧ charged (up l) := by
  obtain ⟨hm,hnd⟩ := mem_filter.mp hl
  obtain ⟨a,b,c,rfl,h,h',h''⟩ := class_list hm
  simp at hnd
  refine ⟨(sort_iff h h').mpr ?_,h''.le,by dsimp [up]; omega⟩
  exact List.perm_append_comm (l₁ := [c]) (l₂ := [a,b])

theorem card_orientedLabels (n : ℕ) : (orientedLabels n).card = oriented n := by
  have hd : Set.InjOn down (classes n : Set (List ℕ)) :=
    fun l hl r hr eq => (down_signature hl).1.symm.trans
      ((congrArg signature eq).trans (down_signature hr).1)
  have hu : Set.InjOn up (↑((classes n).filter fun r => r.Nodup) : Set (List ℕ)) :=
    fun l hl r hr eq => (up_signature hl).1.symm.trans
      ((congrArg signature eq).trans (up_signature hr).1)
  have hdu : Disjoint ((classes n).image down)
      (((classes n).filter fun l => l.Nodup).image up) := by
    rw [disjoint_left]
    intro t ht ht'
    obtain ⟨l,hl,rfl⟩ := mem_image.mp ht
    obtain ⟨r,hr,e⟩ := mem_image.mp ht'
    have h : r = l := (up_signature hr).1.symm.trans
      ((congrArg signature e).trans (down_signature hl).1)
    subst r
    have hn := (mem_filter.mp hr).2
    obtain ⟨a,b,c,rfl,_,_,_⟩ := class_list hl
    simp [up,down] at e
    simp [e.1] at hn
  rw [orientedLabels,card_union_of_disjoint hdu,card_image_of_injOn hd,
    card_image_of_injOn hu,oriented]

theorem label_iff {t : Label} :
    t ∈ orientedLabels n ↔ signature t ∈ classes n ∧ charged t := by
  rw [orientedLabels,mem_union]
  constructor
  · rintro (hd|hu)
    · obtain ⟨l,hl,rfl⟩ := mem_image.mp hd
      exact ⟨(down_signature hl).1.symm ▸ hl,(down_signature hl).2⟩
    · obtain ⟨l,hl,rfl⟩ := mem_image.mp hu
      exact ⟨(up_signature hl).1.symm ▸ (mem_filter.mp hl).1,(up_signature hl).2⟩
  · rcases t with ⟨s,y,z⟩
    rintro ⟨h,hy,hz⟩
    dsimp only at hy hz
    by_cases h' : z ≤ y
    · have he : signature (s,y,z) = [z,y,s] :=
        (sort_iff h' hy).mpr (List.reverse_perm [z,y,s])
      exact Or.inl (mem_image.mpr ⟨_,he ▸ h,rfl⟩)
    · have he : signature (s,y,z) = [y,z,s] :=
        (sort_iff (by omega : y ≤ z) hz.le).mpr (List.perm_append_comm (l₁ := [s]) (l₂ := [y,z]))
      apply Or.inr
      refine mem_image.mpr ⟨[y,z,s],mem_filter.mpr ⟨he ▸ h,?_⟩,rfl⟩
      simp
      omega

end LatticeTriangles.Marks
end
