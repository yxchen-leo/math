module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Geometry.RecordTriangles.OrientedLabels

/-!
# Ordered realizations on the actual grid

The area condition and the side order can be recovered from the sorted
signature. Relabelling vertices realizes all six permutations.
-/

@[expose] public section
namespace LatticeTriangles.Marks
open Finset OMA.S_oeis_a372916
set_option autoImplicit false

variable {n a b c s t u : ℕ}

def Realizes (n a b c : ℕ) : Prop :=
  ∃ p q r : GridPoint n, twiceArea p q r = 2*n ∧
    squaredLength p q = a ∧ squaredLength p r = b ∧ squaredLength q r = c

theorem length_comm (p q : GridPoint n) : squaredLength p q = squaredLength q p := by
  unfold squaredLength
  have diff (x y : ℤ) : (x-y).natAbs = (y-x).natAbs := by omega
  rw [diff p.1.val q.1.val,diff p.2.val q.2.val]

theorem Realizes.left (h : Realizes n a b c) : Realizes n b a c := by
  obtain ⟨p,q,r,hd,rfl,rfl,rfl⟩ := h
  refine ⟨p,r,q,?_,rfl,rfl,length_comm _ _⟩
  unfold twiceArea at *
  rw [← hd,← Int.natAbs_neg]
  congr 1
  ring

theorem Realizes.right (h : Realizes n a b c) : Realizes n a c b := by
  obtain ⟨p,q,r,hd,rfl,rfl,rfl⟩ := h
  refine ⟨q,p,r,?_,length_comm _ _,rfl,rfl⟩
  unfold twiceArea at *
  rw [← hd,← Int.natAbs_neg]
  congr 1
  ring

theorem Realizes.tail (h : Realizes n a b c) (p : [b,c].Perm [t,u]) :
    Realizes n a t u := by
  have ht : t ∈ [b,c] := p.mem_iff.mpr (by simp)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl
  · have eq := p.cons_inv
    simp at eq
    exact eq ▸ h
  · have ps : [t,b].Perm [b,t] := List.Perm.swap _ _ _
    have eq := (ps.trans p).cons_inv
    simp at eq
    exact eq ▸ h.right

theorem Realizes.permute (h : Realizes n a b c) (p : [a,b,c].Perm [s,t,u]) :
    Realizes n s t u := by
  have hs : s ∈ [a,b,c] := p.mem_iff.mpr (by simp)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact h.tail p.cons_inv
  · have ps : [s,a,c].Perm [a,s,c] := List.Perm.swap _ _ _
    exact h.left.tail (ps.trans p).cons_inv
  · have ps : [s,a,b].Perm [a,b,s] :=
      List.perm_append_comm (l₁ := [s]) (l₂ := [a,b])
    exact h.right.left.tail (ps.trans p).cons_inv

theorem signature_iff (hn : 0 < n) :
    signature (s,t,u) ∈ classes n ↔ Realizes n s t u := by
  constructor
  · intro hs
    obtain ⟨⟨p,q,r⟩,h,e⟩ := mem_image.mp hs
    have h₀ : Realizes n (squaredLength p q) (squaredLength p r) (squaredLength q r) :=
      ⟨p,q,r,(mem_filter.mp h).2.2,rfl,rfl,rfl⟩
    apply h₀.permute
    change (triangleSignature p q r) = signature (s,t,u) at e
    have h₁ : (triangleSignature p q r).Perm
        [squaredLength p q,squaredLength p r,squaredLength q r] := List.mergeSort_perm _ _
    rw [e] at h₁
    exact h₁.symm.trans (List.mergeSort_perm _ _)
  · rintro ⟨p,q,r,ha,rfl,rfl,rfl⟩
    exact mem_image.mpr ⟨(p,q,r),mem_filter.mpr ⟨mem_univ _,hn,ha⟩,rfl⟩

theorem realized_iff (hn : 0 < n) :
    (s,t,u) ∈ orientedLabels n ↔ Realizes n s t u ∧ t ≤ s ∧ u < s := by
  rw [label_iff,signature_iff hn]; rfl

end LatticeTriangles.Marks
end
