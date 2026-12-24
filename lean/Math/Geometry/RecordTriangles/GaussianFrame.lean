module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Geometry.RecordTriangles.FreeCount
public import Mathlib.NumberTheory.Zsqrtd.QuadraticReciprocity

/-!
# Gaussian multiplication on marked frames

The norm scales all three squared lengths, the determinant and the
inner product. A frame with positive determinant has nonzero first
vector. Equal labels at equal determinant therefore identify a unique
rotation of the two vectors together.
-/

@[expose] public section
namespace LatticeTriangles.Marks
set_option autoImplicit false

abbrev GI := GaussianInt

def num (v : Vec) : GI := ⟨v.1,v.2⟩
def xy (a : GI) : Vec := (a.re,a.im)
def N (a : GI) : ℕ := a.norm.natAbs

def stretch (a : GI) (v : Vec) : Vec := xy (a * num v)
def scaleBy (a : GI) (p : Frame) : Frame := (stretch a p.1,stretch a p.2)
def Divides (a : GI) (p : Frame) : Prop := a ∣ num p.1 ∧ a ∣ num p.2
def scaleLabel (f : ℕ) (l : Label) : Label := (f*l.1,f*l.2.1,f*l.2.2)

variable {a b : GI} {p q : Frame} {d f : ℕ} {x y : Vec}

@[simp] theorem xy_num (x : Vec) : xy (num x) = x := rfl
@[simp] theorem num_xy (a : GI) : num (xy a) = a := rfl
@[simp] theorem num_zero : num 0 = 0 := rfl
@[simp] theorem xy_zero : xy 0 = 0 := rfl
@[simp] theorem num_stretch (a : GI) (x : Vec) : num (stretch a x) = a*num x := rfl

theorem num_inj : Function.Injective num :=
  Function.LeftInverse.injective xy_num

theorem N_len (v : Vec) : N (num v) = len v := by
  rw [N,GaussianInt.natAbs_norm_eq]
  simp [len,num,pow_two]

theorem N_cast (a : GI) : (N a:ℤ) = a.norm := GaussianInt.abs_natCast_norm a

theorem N_mul (a b : GI) : N (a*b) = N a * N b := by
  rw [N,Zsqrtd.norm_mul,Int.natAbs_mul]
  rfl

theorem N_star (a : GI) : N (star a) = N a := by rw [N,Zsqrtd.norm_conj]; rfl

theorem N_val (a : GI) : (N a:GI) = a * star a :=
  (GaussianInt.natCast_natAbs_norm a).trans (Zsqrtd.norm_eq_mul_conj a)

theorem N_unit : N a = 1 ↔ IsUnit a := Zsqrtd.norm_eq_one_iff

theorem N_pos : 0 < N a ↔ a ≠ 0 := by
  rw [N,Nat.pos_iff_ne_zero,Ne,Int.natAbs_eq_zero,GaussianInt.norm_eq_zero]

theorem size_num (x : Vec) : (num x).norm = size x :=
  (N_cast (num x)).symm.trans ((congrArg Nat.cast (N_len x)).trans (cast_len x))

theorem star_product (x y : Vec) :
    star (num x) * num y = (⟨inner x y,det x y⟩:GI) := by
  ext <;> simp [num,inner,det]
  ring

theorem ratio (hi : index p = index q) (he : tag p = tag q)
    (hp : index p ≠ 0) : num p.1 * num q.2 = num q.1 * num p.2 := by
  obtain ⟨hs,_,hr⟩ := key_iff.mp he
  have h : star (num p.1)*num p.2 = star (num q.1)*num q.2 := by
    unfold index at hi
    rw [star_product,star_product,hr,hi]
  have hx : num p.1 ≠ 0 := by
    rw [← num_zero,num_inj.ne_iff]
    exact left_ne hp
  have hn : 0 < N (num p.1) := N_pos.mpr hx
  have eq : N (num p.1) = N (num q.1) := by
    apply Int.ofNat_inj.mp
    rw [N_cast,N_cast,size_num,size_num,hs]
  apply mul_left_cancel₀ (by exact_mod_cast hn.ne' : (N (num p.1):GI) ≠ 0)
  calc
    _ = (N (num q.1):GI) * (num p.1 * num q.2) := by rw [eq]
    _ = num p.1 * num q.1 * (star (num q.1) * num q.2) := by rw [N_val]; ring
    _ = _ := by rw [← h,N_val]; ring

theorem stretch_mul (a b : GI) (x : Vec) :
    stretch a (stretch b x) = stretch (a*b) x := by
  apply num_inj
  rw [num_stretch,num_stretch,num_stretch,mul_assoc]

theorem stretch_size (a : GI) (x : Vec) :
    size (stretch a x) = N a * size x := by
  rw [← size_num, num_stretch,Zsqrtd.norm_mul,N_cast,size_num]

theorem stretch_coordinates (a : GI) (x y : Vec) :
    inner (stretch a x) (stretch a y) = N a * inner x y ∧
    det (stretch a x) (stretch a y) = N a * det x y := by
  have h : star (num (stretch a x)) * num (stretch a y) =
      (N a:GI) * (star (num x) * num y) := by
    rw [num_stretch,num_stretch,star_mul,N_val]
    ring
  rw [star_product,star_product] at h
  exact ⟨by simpa using congrArg Zsqrtd.re h,by simpa using congrArg Zsqrtd.im h⟩

theorem scale_index (a : GI) (p : Frame) : index (scaleBy a p) = N a * index p :=
  (stretch_coordinates a p.1 p.2).2

theorem scale_inner (a : GI) (p : Frame) :
    inner (scaleBy a p).1 (scaleBy a p).2 = N a * inner p.1 p.2 :=
  (stretch_coordinates a p.1 p.2).1

theorem scale_tag (a : GI) (p : Frame) : tag (scaleBy a p) = scaleLabel (N a) (tag p) := by
  have hl (v : Vec) : len (stretch a v) = N a * len v := by
    rw [← N_len,num_stretch,N_mul,N_len]
  have h : stretch a p.1 - stretch a p.2 = stretch a (p.1-p.2) := by
    have hs (v w : Vec) : num (v-w) = num v - num w := rfl
    apply num_inj
    rw [hs,num_stretch,num_stretch,num_stretch,hs,mul_sub]
  simp only [tag,key,scaleBy,scaleLabel,h,hl]

theorem scale_mul (a b : GI) (p : Frame) :
    scaleBy a (scaleBy b p) = scaleBy (a*b) p := by
  simp only [scaleBy,stretch_mul]

theorem scale_one (p : Frame) : scaleBy 1 p = p := by
  simp [scaleBy,stretch]

theorem scale_inj (ha : a ≠ 0) : Function.Injective (scaleBy a) := by
  intro p q h
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
  exact Prod.ext (num_inj (mul_left_cancel₀ ha (congrArg num h₁)))
    (num_inj (mul_left_cancel₀ ha (congrArg num h₂)))

theorem divides_iff : Divides a p ↔ ∃ q, p = scaleBy a q := by
  constructor
  · rintro ⟨⟨u,h⟩,⟨v,h'⟩⟩
    exact ⟨(xy u,xy v),Prod.ext (num_inj h) (num_inj h')⟩
  · rintro ⟨q,rfl⟩
    exact ⟨dvd_mul_right _ _,dvd_mul_right _ _⟩

theorem divides_index (h : Divides a p) (hi : index p = d) : N a ∣ d := by
  obtain ⟨q,rfl⟩ := divides_iff.mp h
  rw [scale_index] at hi
  exact_mod_cast (show (N a:ℤ) ∣ d from ⟨index q,hi.symm⟩)

end LatticeTriangles.Marks
end
