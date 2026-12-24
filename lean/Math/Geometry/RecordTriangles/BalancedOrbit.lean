module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Geometry.RecordTriangles.CommonAxis

/-!
# The four reduced bases of one embedded lattice

The first vector determines a unique balanced partner. A shared axis
then forces the two bases to be cyclic shifts of each other.
-/

@[expose] public section
namespace LatticeTriangles.Marks
open Finset
set_option autoImplicit false
variable {d : ℕ} {p q : Frame} {v : Vec}

theorem shear_unique (hd : 0 < d) (hp : Balanced d p) {a : ℤ}
    (ht : Balanced d (shear p a)) : a = 0 := by
  have hs := size_pos (left_ne (show det p.1 p.2 ≠ 0 by
    change index p ≠ 0
    rw [hp.1]
    omega))
  obtain ⟨_,h₁,h₂,_,_⟩ := hp
  obtain ⟨_,h₃,h₄,_,_⟩ := ht
  rw [shear_inner] at h₃ h₄
  change -size p.1 ≤ _ at h₃
  change _ < size p.1 at h₄
  rcases lt_trichotomy a 0 with ha|ha|ha
  · have := mul_le_mul_of_nonneg_right (show a ≤ -1 by omega) hs.le
    omega
  · exact ha
  · have := mul_le_mul_of_nonneg_right (show 1 ≤ a by omega) hs.le
    omega

theorem same_first (hd : 0 < d) (hp : Balanced d p) (hq : Balanced d q)
    (hl : lattice q = lattice p) (he : q.1 = p.1) : q = p := by
  have hw := lattice_right q
  rw [hl] at hw
  obtain ⟨a,b,hw⟩ := hw
  have hb : b = 1 := by
    have hi : index (comb p 1 0,comb p a b) = index p := by
      rw [show comb p 1 0 = p.1 by simp [comb,times],← hw,← he]
      exact hq.1.trans hp.1.symm
    simpa using unit_det (show index p ≠ 0 by rw [hp.1]; omega) hi
  have eq : q = shear p a := by
    apply Prod.ext
    · exact he
    rw [hw,hb]
    simp [comb,shear,times,add_comm]
  subst q
  rw [shear_unique hd hp hq,shear_zero]

def orbit (p : Frame) : Finset Frame :=
  {p, cycle p,cycle (cycle p),cycle (cycle (cycle p))}

theorem orbit_cycle (p : Frame) : orbit (cycle p) = orbit p := by
  ext t
  simp only [orbit,mem_insert,mem_singleton,cycle_four]
  tauto

theorem self_mem (p : Frame) : p ∈ orbit p := mem_insert_self _ _

theorem orbit_at (hq : q ∈ orbit p) : orbit q = orbit p := by
  simp only [orbit,mem_insert,mem_singleton] at hq
  rcases hq with rfl|rfl|rfl|rfl <;> simp only [orbit_cycle]

theorem orbit_of_axis (h : axis p v) : ∃ t ∈ orbit p, t.1 = v := by
  rcases h with rfl|rfl|rfl|rfl
  · exact ⟨p,self_mem p,rfl⟩
  · exact ⟨cycle p,by simp [orbit],rfl⟩
  · exact ⟨cycle (cycle p),by simp [orbit],rfl⟩
  · exact ⟨cycle (cycle (cycle p)),by simp [orbit],rfl⟩

theorem orbit_data (hd : 0 < d) (hp : Balanced d p) (hq : q ∈ orbit p) :
    Balanced d q ∧ lattice q = lattice p := by
  have step {x : Frame} (h : Balanced d x ∧ lattice x = lattice p) :
      Balanced d (cycle x) ∧ lattice (cycle x) = lattice p :=
    ⟨balanced_cycle h.1,(cycle_lattice x (by rw [h.1.1]; omega)).trans h.2⟩
  have h : Balanced d p ∧ lattice p = lattice p := ⟨hp,rfl⟩
  simp only [orbit,mem_insert,mem_singleton] at hq
  rcases hq with rfl|rfl|rfl|rfl
  · exact h
  · exact step h
  · exact step (step h)
  · exact step (step (step h))

theorem balanced_orbit (hd : 0 < d) (hp : Balanced d p) :
    q ∈ orbit p ↔ Balanced d q ∧ lattice q = lattice p := by
  refine ⟨orbit_data hd hp,?_⟩
  rintro ⟨hq,hl⟩
  obtain ⟨x,hx,hy⟩ := balanced_common hd hp hq hl
  obtain ⟨u,hu,heu⟩ := orbit_of_axis hx
  obtain ⟨v,hv,hev⟩ := orbit_of_axis hy
  obtain ⟨hu',hlu⟩ := orbit_data hd hp hu
  obtain ⟨hv',hlv⟩ := orbit_data hd hq hv
  have e := same_first hd hu' hv' (hlv.trans (hl.trans hlu.symm)) (hev.trans heu.symm)
  rw [← orbit_at hu,← e,orbit_at hv]
  exact self_mem _

theorem cycle_inj : Function.Injective cycle := by
  intro p q h
  simpa only [cycle_four] using congrArg (fun v => cycle (cycle (cycle v))) h

theorem orbit_card (hi : index p ≠ 0) : (orbit p).card = 4 := by
  have h₁ : p ≠ cycle p := by
    intro he
    have h : p.1 = p.2 := congrArg Prod.fst he
    exact hi (by rw [index,h]; unfold det; ring)
  have h₂ : p ≠ cycle (cycle p) := by
    intro he
    have h : p.1 = -p.1 := congrArg Prod.fst he
    apply left_ne hi
    have hx := congrArg Prod.fst h
    have hy := congrArg Prod.snd h
    simp only [Prod.fst_neg,Prod.snd_neg] at hx hy
    exact Prod.ext (by dsimp; omega) (by dsimp; omega)
  have h₃ : p ≠ cycle (cycle (cycle p)) := by
    intro he
    exact h₁ ((congrArg cycle he).trans (cycle_four p)).symm
  simp [orbit,cycle_inj.eq_iff,h₁,h₂,h₃]

end LatticeTriangles.Marks
end
