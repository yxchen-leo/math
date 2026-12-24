module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Geometry.RecordTriangles.MissingLabel

/-!
# Lattices given by an ordered integral basis

The span is used only through integral coordinates. A pair of elements
of the same span with the same nonzero determinant is again a basis.
-/

@[expose] public section
namespace LatticeTriangles.Marks
set_option autoImplicit false

def comb (p : Frame) (a b : ℤ) : Vec := times a p.1 + times b p.2

def lattice (p : Frame) : Set Vec := {v | ∃ a b : ℤ, v = comb p a b}

def index (p : Frame) := det p.1 p.2

def cycle (p : Frame) : Frame := (p.2,-p.1)

def shear (p : Frame) (k : ℤ) : Frame := (p.1,p.2 + times k p.1)

variable {p q : Frame} {x y : Vec} {a b c e : ℤ}

theorem size_comb (p : Frame) (a b : ℤ) :
    size (comb p a b) = a^2*size p.1 + 2*a*b*inner p.1 p.2 + b^2*size p.2 := by
  simp only [size,comb,times,inner,Prod.fst_add,Prod.snd_add]
  ring

theorem index_comb (p : Frame) (a b c e : ℤ) :
    index (comb p a b,comb p c e) = (a*e-b*c)*index p := by
  simp only [index,comb,det,times,Prod.fst_add,Prod.snd_add]
  ring

theorem comb_assoc (p : Frame) (a b c e i j : ℤ) :
    comb (comb p a b,comb p c e) i j = comb p (i*a+j*c) (i*b+j*e) := by
  ext <;> simp only [comb,times,Prod.fst_add,Prod.snd_add] <;> ring

theorem lattice_left (p : Frame) : p.1 ∈ lattice p :=
  ⟨1,0,by simp [comb,times]⟩

theorem lattice_right (p : Frame) : p.2 ∈ lattice p :=
  ⟨0,1,by simp [comb,times]⟩

theorem lattice_combo (p : Frame) (a b : ℤ) : comb p a b ∈ lattice p :=
  ⟨a,b,rfl⟩

theorem lattice_sub (h₁ : q.1 ∈ lattice p) (h₂ : q.2 ∈ lattice p) :
    lattice q ⊆ lattice p := by
  obtain ⟨a,b,he⟩ := h₁
  obtain ⟨c,e,hf⟩ := h₂
  have hq : q = (comb p a b,comb p c e) := Prod.ext he hf
  subst q
  rintro x ⟨i,j,rfl⟩
  exact ⟨_,_,comb_assoc _ _ _ _ _ _ _⟩

theorem unit_det (hp : index p ≠ 0)
    (h : index (comb p a b,comb p c e) = index p) : a*e-b*c = 1 := by
  apply mul_right_cancel₀ hp
  rw [← index_comb,h,one_mul]

theorem lattice_eq (hp : index p ≠ 0) (hi : index q = index p)
    (h₁ : q.1 ∈ lattice p) (h₂ : q.2 ∈ lattice p) : lattice q = lattice p := by
  apply Set.Subset.antisymm (lattice_sub h₁ h₂)
  obtain ⟨a,b,he⟩ := h₁
  obtain ⟨c,e,hf⟩ := h₂
  have hq : q = (comb p a b,comb p c e) := Prod.ext he hf
  subst q
  have hu := unit_det hp hi
  apply lattice_sub
  · refine ⟨e,-b,?_⟩
    rw [comb_assoc,show e*a+ -b*c = 1 by linarith,show e*b+ -b*e = 0 by ring]
    simp [comb,times]
  · refine ⟨-c,a,?_⟩
    rw [comb_assoc,show -c*a+a*c = 0 by ring,show -c*b+a*e = 1 by linarith]
    simp [comb,times]

theorem cycle_index (p : Frame) : index (cycle p) = index p := by
  simp only [index,cycle,det,Prod.fst_neg,Prod.snd_neg]
  ring

theorem cycle_lattice (p : Frame) (hp : index p ≠ 0) :
    lattice (cycle p) = lattice p := by
  apply lattice_eq hp (cycle_index p) (lattice_right p)
  exact ⟨-1,0,by simp [cycle,comb,times]; rfl⟩

theorem cycle_size (p : Frame) : size (cycle p).2 = size p.1 := by
  simp [size,cycle]

theorem cycle_inner (p : Frame) : inner (cycle p).1 (cycle p).2 = -inner p.1 p.2 := by
  simp only [inner,cycle,Prod.fst_neg,Prod.snd_neg]
  ring

theorem cycle_four (p : Frame) : cycle (cycle (cycle (cycle p))) = p := by
  simp [cycle]

theorem shear_index (p : Frame) (k : ℤ) : index (shear p k) = index p := by
  simp only [index,shear,det,times,Prod.fst_add,Prod.snd_add]
  ring

theorem shear_lattice (p : Frame) (hp : index p ≠ 0) (k : ℤ) :
    lattice (shear p k) = lattice p := by
  apply lattice_eq hp (shear_index p k) (lattice_left p)
  exact ⟨k,1,by simp [shear,comb,times,add_comm]⟩

theorem shear_inner (p : Frame) (k : ℤ) :
    inner (shear p k).1 (shear p k).2 = inner p.1 p.2 + k * size p.1 := by
  simp only [inner,shear,times,size,Prod.fst_add,Prod.snd_add]
  ring

theorem shear_size (p : Frame) (k : ℤ) :
    size (shear p k).2 = size p.2 + 2*k*inner p.1 p.2 + k^2*size p.1 := by
  simp only [inner,shear,times,size,Prod.fst_add,Prod.snd_add]
  ring

end LatticeTriangles.Marks
end
