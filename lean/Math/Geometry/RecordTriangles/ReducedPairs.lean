module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Geometry.RecordTriangles.EmbeddedMarks

/-!
# Reduced pairs and the uncharged directions

For an uncharged edge, the nearer end of its partner is reduced
against the first vector in both directions. This bounds the entire
set of uncharged labels before imposing the square constraint.
-/

@[expose] public section
namespace LatticeTriangles.Marks
open Finset
open scoped Classical
set_option autoImplicit false
variable {d n : ℕ} {x y z : Vec}

def near (x y : Vec) : Vec :=
  if 2 * inner x y ≤ size x then y else x-y

def Reduced (d : ℕ) (x z : Vec) : Prop :=
  (det x z).natAbs = d ∧ 0 ≤ inner x z ∧ 2*inner x z ≤ size x ∧
    2*inner x z ≤ size z

theorem inner_sub (x y : Vec) : inner x (x-y) = size x - inner x y := by
  simp only [inner,size,Prod.fst_sub,Prod.snd_sub]
  ring

theorem det_sub (x y : Vec) : det x (x-y) = -det x y := by
  simp only [det,Prod.fst_sub,Prod.snd_sub]
  ring

theorem inner_flip (x y : Vec) : inner x y = inner y x := by
  unfold inner
  ring

theorem near_reduced (h : Normal d x y) (hc : ¬ charged (key x y)) :
    Reduced d x (near x y) := by
  obtain ⟨hd,ha,hb⟩ := h
  rw [charged_iff,size_sub] at hc
  unfold near
  split
  · rw [Reduced,hd,Int.natAbs_natCast]
    omega
  · rw [Reduced,inner_sub,det_sub,size_sub,hd]
    omega

theorem reduced_bound (h : Reduced d x z) :
    3 * size x * size z ≤ 4 * (d:ℤ)^2 := by
  obtain ⟨hd,ha,hb,hc⟩ := h
  have he : (det x z)^2 = (d:ℤ)^2 := by
    rw [← hd, Int.natCast_natAbs,sq_abs]
  have hi := mul_le_mul hb hc (by omega) (size_nonneg _)
  nlinarith only [size_gram x z,hi,he]

theorem both_nonzero (h : Reduced d x z) (hd : 0 < d) :
    x ≠ 0 ∧ z ≠ 0 :=
  ⟨left_ne (show det x z ≠ 0 by have := h.1; omega),
    right_ne (show det x z ≠ 0 by have := h.1; omega)⟩

theorem box_of_size (h : size x ≤ (n:ℤ)^2) : box n x := by
  unfold size at h
  rw [box,abs_le,abs_le]
  have hx := sq_nonneg x.1
  have hy := sq_nonneg x.2
  constructor <;> constructor <;> by_contra! h' <;> nlinarith

theorem defect_in_box (hd : 0 < d) (h : Normal d x y) (hc : ¬ charged (key x y)) :
    box (2*d) x := by
  have hr := near_reduced h hc
  have hz := size_pos (both_nonzero hr hd).2
  apply box_of_size
  push_cast
  have hstep := mul_le_mul_of_nonneg_left (show 1 ≤ size (near x y) by omega) (size_nonneg x)
  nlinarith only [hstep,size_nonneg x,reduced_bound hr]

theorem long_partner (hn : 3 ≤ n) (h : Reduced (2*n) x z) (hb : ¬ box n x) :
    size z = 1 ∨ size z = 2 ∨ size z = 4 := by
  have hl := lt_of_not_ge (mt box_of_size hb)
  have hlarge : (9:ℤ) < size x := by nlinarith only [hl,show (3:ℤ) ≤ n by omega]
  have hshort : size z ≤ size x := by
    have hr := reduced_bound h
    push_cast at hr
    by_contra! hh
    have ht := mul_le_mul_of_nonneg_left hh.le (size_nonneg x)
    nlinarith
  have hd : size z * size x - inner x z ^ 2 = 4*(n:ℤ)^2 := by
    have he : det x z ^ 2 = (↑(2*n):ℤ)^2 := by
      rw [← h.1, Int.natCast_natAbs,sq_abs]
    push_cast at he
    nlinarith only [size_gram x z,he]
  exact thin_lengths (by omega : 3 ≤ (n:ℤ)) (size_pos (both_nonzero h (by omega)).2)
    hshort h.2.1 h.2.2.2 hd hl ⟨z.1,z.2,rfl⟩

noncomputable def freeFrames (d : ℕ) : Finset Frame :=
  (embedded d (square (2*d))).filter fun p => ¬ charged (tag p)

theorem mem_free (hd : 0 < d) :
    (x,y) ∈ freeFrames d ↔ Normal d x y ∧ ¬ charged (key x y) := by
  rw [freeFrames,mem_filter,mem_embedded hd,mem_square]
  constructor
  · exact fun h => ⟨h.1.2,h.2⟩
  · rintro ⟨h,hc⟩
    have hx := left_ne (show det x y ≠ 0 by rw [h.1]; omega)
    exact ⟨⟨⟨hx,defect_in_box hd h hc⟩,h⟩,hc⟩

end LatticeTriangles.Marks
end
