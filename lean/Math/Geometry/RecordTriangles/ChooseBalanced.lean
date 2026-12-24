module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Geometry.RecordTriangles.BalancedBasis

/-!
# Existence of a balanced basis

Minimize the sum of squared lengths inside the given lattice. The
two elementary shears give the weak inequalities. At a tie a single
change of basis puts the pair on the included side of the interval.
-/

@[expose] public section
namespace LatticeTriangles.Marks
open scoped Classical
set_option autoImplicit false

def energy (p : Frame) : ℕ := len p.1 + len p.2

def Minimal (p : Frame) : Prop :=
  ∀ q, index q = index p → lattice q = lattice p → energy p ≤ energy q

variable {d : ℕ} {p : Frame}

theorem energy_cast (p : Frame) : (energy p : ℤ) = size p.1 + size p.2 := by
  rw [energy,Nat.cast_add,cast_len,cast_len]

theorem cycle_energy (p : Frame) : energy (cycle p) = energy p := by
  apply Int.ofNat_inj.mp
  rw [energy_cast,energy_cast,cycle_size,add_comm]
  rfl

theorem exists_minimal (p : Frame) :
    ∃ q, index q = index p ∧ lattice q = lattice p ∧ Minimal q := by
  let A (k : ℕ) : Prop := ∃ q, index q = index p ∧ lattice q = lattice p ∧ energy q = k
  have h : ∃ k, A k := ⟨energy p,p,rfl,rfl,rfl⟩
  obtain ⟨q,hi,hl,he⟩ := Nat.find_spec h
  refine ⟨q,hi,hl,?_⟩
  intro t ht ht'
  rw [he]
  exact Nat.find_min' h ⟨t,ht.trans hi,ht'.trans hl,rfl⟩

theorem minimal_cycle (hp : index p ≠ 0) (h : Minimal p) : Minimal (cycle p) := by
  intro q hi hl
  rw [cycle_energy]
  exact h q (hi.trans (cycle_index p)) (hl.trans (cycle_lattice p hp))

theorem minimal_left (hp : index p ≠ 0) (h : Minimal p) :
    -size p.1 ≤ 2*inner p.1 p.2 ∧ 2*inner p.1 p.2 ≤ size p.1 := by
  have h₁ := Int.ofNat_le.mpr (h _ (shear_index p 1) (shear_lattice p hp 1))
  have h₂ := Int.ofNat_le.mpr (h _ (shear_index p (-1)) (shear_lattice p hp (-1)))
  rw [energy_cast,energy_cast,shear_size] at h₁ h₂
  have e (k : ℤ) : (shear p k).1 = p.1 := rfl
  rw [e] at h₁ h₂
  norm_num at h₁ h₂
  omega

theorem minimal_right (hp : index p ≠ 0) (h : Minimal p) :
    -size p.2 ≤ 2*inner p.1 p.2 ∧ 2*inner p.1 p.2 ≤ size p.2 := by
  have h' := minimal_left (show index (cycle p) ≠ 0 by rwa [cycle_index]) (minimal_cycle hp h)
  rw [cycle_inner] at h'
  change -size p.2 ≤ _ ∧ _ ≤ size p.2 at h'
  omega

theorem include_endpoint (hd : 0 < d) (hi : index p = d) (h : Minimal p)
    (he : 2*inner p.1 p.2 = size p.1) :
    Balanced d (shear p (-1)) := by
  have hne : index p ≠ 0 := by omega
  have hpos := size_pos (left_ne (show det p.1 p.2 ≠ 0 from hne))
  have hle := (minimal_right hne h).2
  have ht : size p.1 < size p.2 := by
    by_contra! h'
    exact unequal_sizes hd hi (by omega) (by rw [abs_of_nonneg (by omega)]; omega)
  rw [Balanced,shear_index,shear_inner,shear_size]
  change index p = d ∧ -size p.1 ≤ _ ∧ _ < size p.1 ∧ _
  norm_num
  omega

theorem choose_balanced (hd : 0 < d) (hi : index p = d) (h : Minimal p) :
    ∃ q, Balanced d q ∧ lattice q = lattice p := by
  have hne : index p ≠ 0 := by omega
  by_cases h₁ : 2*inner p.1 p.2 = size p.1
  · exact ⟨_,include_endpoint hd hi h h₁,shear_lattice p hne _⟩
  by_cases h₂ : 2*inner p.1 p.2 = -size p.2
  · have hc := (cycle_index p).trans hi
    have hs : 2*inner (cycle p).1 (cycle p).2 = size (cycle p).1 := by
      rw [cycle_inner]
      change _ = size p.2
      omega
    refine ⟨_,include_endpoint hd hc (minimal_cycle hne h) hs,?_⟩
    rw [shear_lattice _ (by omega),cycle_lattice _ hne]
  · have ha := minimal_left hne h
    have hb := minimal_right hne h
    exact ⟨p,by unfold Balanced; omega,rfl⟩

theorem exists_balanced (hd : 0 < d) (hi : index p = d) :
    ∃ q, Balanced d q ∧ lattice q = lattice p := by
  obtain ⟨q,hq,hl,hm⟩ := exists_minimal p
  obtain ⟨t,ht,he⟩ := choose_balanced hd (hq.trans hi) hm
  exact ⟨t,ht,he.trans hl⟩

end LatticeTriangles.Marks
end
