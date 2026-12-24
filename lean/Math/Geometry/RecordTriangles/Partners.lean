module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Geometry.RecordTriangles.PrimitiveEdge
public import Mathlib.Data.Int.Interval

/-!
# Exact multiplicity of an embedded marked vector

The determinant fixes the second coordinate of the partner. The first
coordinate lies in a half-open interval of exactly g consecutive integers.
The interval is allowed to cross zero.
-/

@[expose] public section
namespace LatticeTriangles.Marks
open Finset
set_option autoImplicit false
variable {x y : Vec} {d g : ℕ} {k m s t : ℤ}

theorem half_open (hs : 0 < s) :
    0 ≤ k*s + t ∧ k*s + t < m*s ↔ 0 ≤ k + t/s ∧ k + t/s < m := by
  have e : k*s+t = (k+t/s)*s+t%s := by
    have h := Int.emod_add_mul_ediv t s
    rw [add_mul,mul_comm (t/s)]
    omega
  rw [e]
  have hlo := Int.emod_nonneg t hs.ne'
  have hup := Int.emod_lt_of_pos t hs
  constructor
  · rintro ⟨h₁,h₂⟩
    constructor
    · by_contra! h
      have hx := mul_le_mul_of_nonneg_right (show k+t/s ≤ -1 by omega) hs.le
      linarith
    · by_contra! h
      linarith only [h₂,hlo,mul_le_mul_of_nonneg_right h hs.le]
  · rintro ⟨h₁,h₂⟩
    exact ⟨add_nonneg (mul_nonneg h₁ hs.le) hlo, by
      have hx := mul_le_mul_of_nonneg_right (show k+t/s+1 ≤ m by omega) hs.le
      linarith⟩

def offset (x : Vec) (m : ℤ) : ℤ := m * inner x (mate x) / size x

def partner (x : Vec) (m i : ℤ) : Vec :=
  times (i - offset x m) x + times m (mate x)

theorem partner_det (hx : content x = 1) (m i : ℤ) :
    det x (partner x m i) = m := by
  rw [partner,det_coordinates,det_mate,hx,Nat.cast_one,mul_one]

theorem partner_inj (hx : content x = 1) (m : ℤ) :
    Function.Injective (partner x m) := by
  intro i j h
  have hh := congrArg (inner x) h
  simp only [partner,inner_coordinates] at hh
  have hh' := mul_right_cancel₀ (size_pos (primitive_ne hx)).ne' (add_right_cancel hh)
  exact sub_left_inj.mp hh'

theorem partner_all (hx : content x = 1) (h : det x y = m) :
    ∃ i : ℤ, partner x m i = y := by
  refine ⟨det y (mate x) + offset x m,?_⟩
  have e := coordinates hx y
  rw [h] at e
  rw [partner,add_sub_cancel_right]
  exact e.symm

theorem partner_range (hx : content x = 1) (hg : 0 < g) (hd : g ∣ d) (i : ℤ) :
    Normal d (times g x) (partner x (↑(d/g):ℤ) i) ↔ 0 ≤ i ∧ i < g := by
  have hg' : (0:ℤ) < g := by exact_mod_cast hg
  rw [Normal,det_times,partner_det hx,← Nat.cast_mul,Nat.mul_div_cancel' hd,
    and_iff_right rfl,inner_times,size_times,sq,mul_assoc,
    mul_nonneg_iff_of_pos_left hg',mul_lt_mul_iff_right₀ hg',partner,inner_coordinates,
    half_open (size_pos (primitive_ne hx))]
  simp [offset]

def partners (d : ℕ) (v : Vec) : Finset Vec :=
  if content v ∣ d then
    (Ico (0:ℤ) (content v)).image (partner (part v) (↑(d/content v):ℤ))
  else ∅

theorem mem_partners (hd : 0 < d) :
    y ∈ partners d x ↔ Normal d x y := by
  rw [partners]
  by_cases hx : x = 0
  · subst x
    simp [Normal,content,Nat.ne_of_gt hd,det,inner,size]
  have hp := part_primitive hx
  have hg := content_pos hx
  by_cases hf : content x ∣ d
  · rw [ite_eq_left hf,mem_image]
    constructor
    · rintro ⟨i,hi,rfl⟩
      have h := (partner_range hp hg hf i).mpr (mem_Ico.mp hi)
      rwa [content_part] at h
    · intro h
      have hdet : det (times (content x) (part x)) y = d := by rw [content_part,h.1]
      obtain ⟨i,hi⟩ := partner_all hp (reduced_det hg hdet)
      refine ⟨i,mem_Ico.mpr ((partner_range hp hg hf i).mp ?_),hi⟩
      rwa [hi,content_part]
  · simp only [ite_eq_right hf,notMem_empty, false_iff]
    exact fun h => hf (content_dvd h.1)

theorem partners_card (hx : x ≠ 0) (d : ℕ) :
    (partners d x).card = if content x ∣ d then content x else 0 := by
  rw [partners]
  split
  · rw [card_image_of_injective _ (partner_inj (part_primitive hx) _),Int.card_Ico]
    simp
  · rfl

end LatticeTriangles.Marks
end
