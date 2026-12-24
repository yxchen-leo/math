module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Geometry.RecordTriangles.GridLabels
public import Math.Geometry.RecordTriangles.DirectionGram
public import Math.Geometry.RecordTriangles.LongEdge

/-!
# Integral frames for a marked vector

A partner is reduced by a multiple of the first vector until its
projection lies in the half-open interval from zero to one. This
normalization is independent of the orientation of the coordinate axes.
-/

@[expose] public section
namespace LatticeTriangles.Marks
open OMA.S_oeis_a372916
set_option autoImplicit false

abbrev Vec := ℤ × ℤ

def det (v w : Vec) : ℤ := v.1*w.2 - v.2*w.1
def inner (v w : Vec) : ℤ := v.1*w.1 + v.2*w.2
def size (v : Vec) : ℤ := v.1^2 + v.2^2
def len (v : Vec) : ℕ := v.1.natAbs^2 + v.2.natAbs^2
def key (v w : Vec) : Label := (len v,len w,len (v-w))
def box (n : ℕ) (v : Vec) : Prop := |v.1| ≤ n ∧ |v.2| ≤ n

def Normal (D : ℕ) (v w : Vec) : Prop :=
  det v w = D ∧ 0 ≤ inner v w ∧ inner v w < size v

def Available (n : ℕ) (l : Label) : Prop :=
  ∃ v w : Vec, Normal (2*n) v w ∧ box n v ∧ key v w = l

variable {D n : ℕ} {v w x y : Vec}

theorem cast_len (v : Vec) : (len v:ℤ) = size v := by
  simp [len,size,sq_abs]

theorem size_nonneg (v : Vec) : 0 ≤ size v := by
  exact add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem size_pos (hv : v ≠ 0) : 0 < size v := by
  by_contra! h
  apply hv
  unfold size at h
  ext <;> dsimp <;> nlinarith [sq_nonneg v.1,sq_nonneg v.2]

theorem size_sub (v w : Vec) : size (v-w) = size v + size w - 2*inner v w := by
  simp only [size,inner,Prod.fst_sub,Prod.snd_sub]
  ring

theorem size_gram (v w : Vec) :
    size v * size w = inner v w ^ 2 + det v w ^ 2 := by
  unfold size inner det
  ring

theorem left_ne (h : det v w ≠ 0) : v ≠ 0 := by
  rintro rfl
  simp [det] at h

theorem right_ne (h : det v w ≠ 0) : w ≠ 0 := by
  rintro rfl
  simp [det] at h

theorem sub_ne (h : det v w ≠ 0) : v-w ≠ 0 := by
  rw [sub_ne_zero]
  rintro rfl
  exact h (by unfold det; ring)

theorem key_iff : key v w = key x y ↔
    size v = size x ∧ size w = size y ∧ inner v w = inner x y := by
  simp only [key,Prod.mk.injEq]
  have h₁ := cast_len v
  have h₂ := cast_len w
  have h₃ := cast_len x
  have h₄ := cast_len y
  have h₅ := cast_len (v-w)
  have h₆ := cast_len (x-y)
  rw [size_sub] at h₅ h₆
  omega

theorem key_at_det (hv : v ≠ 0) (hd : det v w = det x y) :
    key v w = key x y ↔ size v = size x ∧ inner v w = inner x y := by
  rw [key_iff]
  constructor
  · exact fun h => ⟨h.1,h.2.2⟩
  · intro h
    refine ⟨h.1,?_,h.2⟩
    apply mul_left_cancel₀ (size_pos hv).ne'
    rw [size_gram,h.1,h.2,hd,size_gram]

theorem charged_iff : charged (key v w) ↔ size w ≤ size v ∧ size (v-w) < size v := by
  simp only [charged,key]
  have := cast_len v
  have := cast_len w
  have := cast_len (v-w)
  omega

theorem normal_of_longest (hd : det v w = D) (hD : 0 < D)
    (h : charged (key v w)) : Normal D v w := by
  have hne : det v w ≠ 0 := by omega
  obtain ⟨h₁,h₂⟩ := charged_iff.mp h
  have h₃ := size_pos (sub_ne hne)
  rw [size_sub] at h₂ h₃
  have hi := projection_interval (size_pos (right_ne hne)) h₁ h₂.le h₃
  exact ⟨hd,hi.1.le,hi.2⟩

theorem flip_axes (v w : Vec) :
    det v.swap w.swap = -det v w ∧ key v.swap w.swap = key v w := by
  refine ⟨by simp [det],key_iff.mpr ?_⟩
  simp only [size,inner,Prod.fst_swap,Prod.snd_swap]
  exact ⟨add_comm _ _,add_comm _ _,add_comm _ _⟩

theorem orient {l : Label} (h : (det v w).natAbs = 2*n)
    (hb : box n v) (he : key v w = l) (hc : charged l) (hn : 0 < n) :
    Available n l := by
  by_cases dp : 0 ≤ det v w
  · exact ⟨v,w,normal_of_longest (by omega) (by omega) (he.symm ▸ hc),hb,he⟩
  · obtain ⟨hd,hh⟩ := flip_axes v w
    have hh' := hh.trans he
    exact ⟨v.swap,w.swap,normal_of_longest (by omega) (by omega) (hh'.symm ▸ hc),
      ⟨hb.2,hb.1⟩,hh'⟩

end LatticeTriangles.Marks
end
