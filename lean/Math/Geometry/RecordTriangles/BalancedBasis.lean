module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Geometry.RecordTriangles.UniqueBasis

/-!
# A half-open convention for reduced bases

In the first row the negative endpoint is included and in the second
row the positive endpoint is included. This convention is preserved
by rotating the ordered basis (x,y) to (y,-x). It is equivalent to the
strict inequality on the last edge in the charging rule.
-/

@[expose] public section
namespace LatticeTriangles.Marks
open Finset
set_option autoImplicit false
variable {d : ℕ} {p : Frame}

def Balanced (d : ℕ) (p : Frame) : Prop :=
  index p = d ∧
  -size p.1 ≤ 2*inner p.1 p.2 ∧ 2*inner p.1 p.2 < size p.1 ∧
  -size p.2 < 2*inner p.1 p.2 ∧ 2*inner p.1 p.2 ≤ size p.2

def center (p : Frame) : Frame :=
  if 2 * inner p.1 p.2 < size p.1 then p else shear p (-1)

def uncenter (p : Frame) : Frame :=
  if 0 ≤ inner p.1 p.2 then p else shear p 1

theorem balanced_cycle (h : Balanced d p) : Balanced d (cycle p) := by
  rw [Balanced,cycle_index,cycle_inner,cycle_size]
  change index p = d ∧ -size p.2 ≤ _ ∧ _ < size p.2 ∧ _
  unfold Balanced at h
  omega

theorem unequal_sizes (hd : 0 < d) (hp : index p = d)
    (he : size p.1 = size p.2) : 2 * |inner p.1 p.2| ≠ size p.1 := by
  intro h
  have hh := size_gram p.1 p.2
  change size p.1 * size p.2 = _ + index p ^ 2 at hh
  rw [hp,← he] at hh
  have hsq := congrArg (fun z : ℤ => z^2) h
  simp only [mul_pow,sq_abs] at hsq
  have eq : 4*(2*len p.1)*(2*len p.1) = (2*len p.1)^2+16*d^2 := by
    zify
    rw [cast_len]
    nlinarith only [hsq,hh]
  exact unequal_base hd eq rfl

theorem center_balanced (hd : 0 < d) (h : p ∈ freeFrames d) : Balanced d (center p) := by
  obtain ⟨⟨hi,hr,hs⟩,hc⟩ := (mem_free hd).mp (show (p.1,p.2) ∈ freeFrames d from h)
  change index p = d at hi
  rw [charged_iff,size_sub] at hc
  have ht := size_pos (right_ne (show det p.1 p.2 ≠ 0 by change index p ≠ 0; omega))
  rw [center]
  split
  · unfold Balanced
    omega
  · have hlt : size p.1 < size p.2 := by
      by_contra! hge
      exact unequal_sizes hd hi (by omega) (by rw [abs_of_nonneg hr]; omega)
    rw [Balanced,shear_index,shear_inner,shear_size]
    change index p = d ∧ -size p.1 ≤ _ ∧ _ < size p.1 ∧ _
    norm_num
    omega

theorem uncenter_free (hd : 0 < d) (h : Balanced d p) :
    uncenter p ∈ freeFrames d := by
  obtain ⟨hi,h₀,h₁,h₂,h₃⟩ := h
  have hs := size_pos (left_ne (show det p.1 p.2 ≠ 0 by change index p ≠ 0; omega))
  rw [uncenter]
  split
  · apply (mem_free hd).mpr
    rw [charged_iff,size_sub]
    exact ⟨⟨hi,by omega,by omega⟩,by omega⟩
  · have hi' := (shear_index p 1).trans hi
    apply (mem_free (x := (shear p 1).1) (y := (shear p 1).2) hd).mpr
    rw [charged_iff,Normal,shear_inner,shear_size]
    refine ⟨⟨hi',?_,?_⟩,?_⟩
    all_goals simp only [one_mul,mul_one,one_pow]
    all_goals try simp only [shear]
    all_goals omega

theorem shear_add (p : Frame) (a b : ℤ) : shear (shear p a) b = shear p (a+b) := by
  ext <;> simp [shear,times] <;> ring

theorem shear_zero (p : Frame) : shear p 0 = p := by ext <;> simp [shear,times]

theorem uncenter_center (hd : 0 < d) (h : p ∈ freeFrames d) :
    uncenter (center p) = p := by
  obtain ⟨⟨_,hr,hs⟩,_⟩ := (mem_free hd).mp (show (p.1,p.2) ∈ freeFrames d from h)
  rw [center]
  split
  · simp [uncenter,hr]
  · rw [uncenter,shear_inner,ite_eq_right (by omega),shear_add,show (-1:ℤ)+1 = 0 by decide,
      shear_zero]

theorem center_uncenter (h : Balanced d p) : center (uncenter p) = p := by
  obtain ⟨_,h₁,h₂,_,_⟩ := h
  rw [uncenter]
  split
  · simp [center,h₂]
  · rw [center,shear_inner,ite_eq_right (by change ¬ _ < size p.1; omega),shear_add,
      show (1:ℤ)+ -1 = 0 by decide,shear_zero]

end LatticeTriangles.Marks
end
