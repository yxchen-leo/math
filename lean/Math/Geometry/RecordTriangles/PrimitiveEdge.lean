module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Geometry.RecordTriangles.FrameBasics
public import Mathlib.Data.Int.GCD

/-!
# Content and partners of an integral vector

For a primitive vector z a fixed Bézout partner m has determinant one
with z. Any partner of g z at positive determinant D has coordinates
(k,D/g) in this basis. We count the allowed values of k below.
-/

@[expose] public section
namespace LatticeTriangles.Marks
open Finset
set_option autoImplicit false

def times (k : ℤ) (x : Vec) : Vec := (k*x.1,k*x.2)
def content (x : Vec) : ℕ := Int.gcd x.1 x.2
def mate (x : Vec) : Vec := (-Int.gcdB x.1 x.2,Int.gcdA x.1 x.2)
def part (x : Vec) : Vec := (x.1 / content x,x.2 / content x)

variable {x y z w : Vec} {g d : ℕ} {a b : ℤ}

theorem det_times (a : ℤ) (x y : Vec) : det (times a x) y = a * det x y := by
  unfold det times
  dsimp
  ring

theorem inner_times (a : ℤ) (x y : Vec) : inner (times a x) y = a * inner x y := by
  unfold inner times
  dsimp
  ring

theorem size_times (a : ℤ) (x : Vec) : size (times a x) = a^2 * size x := by
  unfold size times
  dsimp
  ring

theorem times_inj (ha : a ≠ 0) : Function.Injective (times a) := by
  intro x y h
  have he := Prod.mk.inj h
  exact Prod.ext (mul_left_cancel₀ ha he.1) (mul_left_cancel₀ ha he.2)

theorem content_pos (hx : x ≠ 0) : 0 < content x := by
  rw [Nat.pos_iff_ne_zero,content,Ne,Int.gcd_eq_zero_iff]
  exact fun h => hx (Prod.ext h.1 h.2)

theorem primitive_ne (hx : content x = 1) : x ≠ 0 := by
  rintro rfl
  simp [content] at hx

theorem content_times (g : ℕ) (x : Vec) : content (times g x) = g * content x := by
  simp only [content,times,Int.gcd_mul_left,Int.natAbs_natCast]

theorem content_part (x : Vec) : times (content x) (part x) = x := by
  apply Prod.ext
  · exact Int.mul_ediv_cancel' (Int.gcd_dvd_left _ _)
  · exact Int.mul_ediv_cancel' (Int.gcd_dvd_right _ _)

theorem part_primitive (hx : x ≠ 0) : content (part x) = 1 := by
  apply Nat.eq_of_mul_eq_mul_left (content_pos hx)
  rw [← content_times,content_part,mul_one]

theorem det_mate (x : Vec) : det x (mate x) = content x := by
  simp only [mate,det,content,mul_neg,sub_neg_eq_add,Int.gcd_eq_gcd_ab]

theorem coordinates (hx : content x = 1) (y : Vec) :
    y = times (det y (mate x)) x + times (det x y) (mate x) := by
  have h : det x (mate x) = 1 := by rw [det_mate,hx,Nat.cast_one]
  have aux (v : Vec) :
      times (det x v) y = times (det y v) x + times (det x y) v := by
    ext <;> simp only [times,det,Prod.fst_add,Prod.snd_add] <;> ring
  simpa only [h,times,one_mul,Prod.mk.eta] using aux (mate x)

theorem det_coordinates (x y : Vec) (a b : ℤ) :
    det x (times a x + times b y) = b * det x y := by
  simp only [times,det,Prod.fst_add,Prod.snd_add]
  ring

theorem inner_coordinates (x y : Vec) (a b : ℤ) :
    inner x (times a x + times b y) = a*size x + b*inner x y := by
  simp only [times,inner,size,Prod.fst_add,Prod.snd_add]
  ring

theorem content_dvd (h : det x y = d) : content x ∣ d := by
  have e := det_times (content x) (part x) y
  rw [content_part,h] at e
  have he : (content x:ℤ) ∣ d := ⟨_,e⟩
  exact_mod_cast he

theorem reduced_det (hg : 0 < g) (h : det (times g x) y = d) :
    det x y = (↑(d/g):ℤ) := by
  rw [det_times] at h
  have hd : (g:ℤ) ∣ d := ⟨_,h.symm⟩
  have hd' : g ∣ d := by exact_mod_cast hd
  apply mul_left_cancel₀ (by positivity : (g:ℤ) ≠ 0)
  rw [h,← Nat.cast_mul,Nat.mul_div_cancel' hd']

end LatticeTriangles.Marks
end
