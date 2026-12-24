module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Geometry.RecordTriangles.RegularFrame

/-!
# Uniqueness of the reduced label up to a Gaussian unit
-/

@[expose] public section
namespace LatticeTriangles.Marks
open Weight Inversion
set_option autoImplicit false

def Rotates (r s : Frame) : Prop := ∃ a, N a = 1 ∧ s = scaleBy a r

variable {a b x y : GI} {r s t : Frame}

theorem unit_inverse (ha : N a = 1) : a * star a = 1 := by
  rw [← N_val,ha,Nat.cast_one]

theorem rotated_of_units (ha : N a = 1) (hb : N b = 1) (t : Frame) :
    Rotates (scaleBy a t) (scaleBy b t) := by
  refine ⟨b*star a,by rw [N_mul,N_star,ha,hb,mul_one],?_⟩
  rw [scale_mul,mul_assoc,mul_comm (star a),unit_inverse ha,mul_one]

theorem rotation_tag (h : Rotates r s) : tag r = tag s := by
  obtain ⟨a,ha,rfl⟩ := h
  rw [scale_tag,ha]
  simp [scaleLabel]

theorem regular_unit (hr : Regular r) (ha : N a = 1) : Regular (scaleBy a r) := by
  intro b hb
  obtain ⟨t,ht⟩ := divides_iff.mp hb
  apply hr b
  rw [divides_iff]
  refine ⟨scaleBy (star a) t,?_⟩
  rw [scale_mul,mul_comm b,← scale_mul,← ht,scale_mul,mul_comm,unit_inverse ha,scale_one]

theorem cancel_ratio (ha : a ≠ 0) (hb : b ≠ 0)
    (hi : index (scaleBy a r) = index (scaleBy b s))
    (hn : index (scaleBy a r) ≠ 0)
    (he : tag (scaleBy a r) = tag (scaleBy b s)) :
    num r.1 * num s.2 = num s.1 * num r.2 := by
  have h := ratio hi he hn
  change a*num r.1 * (b*num s.2) = b*num s.1 * (a*num r.2) at h
  apply mul_left_cancel₀ (mul_ne_zero ha hb)
  calc
    _ = a*num r.1 * (b*num s.2) := by ring
    _ = _ := by rw [h]; ring

theorem index_factors (hi : index (scaleBy a t) = index (scaleBy b t))
    (hn : index (scaleBy a t) ≠ 0) : N a = N b := by
  rw [scale_index,scale_index] at hi
  rw [scale_index] at hn
  exact Int.ofNat_inj.mp (mul_right_cancel₀ (right_ne_zero_of_mul hn) hi)

theorem separate_norms (ha : 0 < N a) (hb : 0 < N b) (h₁ : core (N a) = 1)
    (h₂ : core (N b) = 1) (hx : splitPart (N x) = 1) (hy : splitPart (N y) = 1)
    (hc : IsCoprime x y) (hn : 0 < N (a*x)) (he : N (a*x) = N (b*y)) :
    N a = N b ∧ N x = 1 ∧ N y = 1 := by
  have hm := hn
  rw [N_mul] at hn
  rw [he,N_mul] at hm
  have hx' := Nat.pos_of_mul_pos_left hn
  have hy' := Nat.pos_of_mul_pos_left hm
  rw [N_mul,N_mul] at he
  have h := congrArg splitPart he
  rw [split_mul ha hx',split_mul hb hy',(split_unit ha).mp h₁,(split_unit hb).mp h₂,
    hx,hy,mul_one,mul_one] at h
  rw [← h] at he
  have hxy := Nat.eq_of_mul_eq_mul_left ha he
  have hu := (split_unit hx').mp (common_split hc hx' hxy)
  exact ⟨h,hu.symm.trans hx,hxy.symm.trans (hu.symm.trans hx)⟩

theorem unique_regular (hr : Regular r) (hs : Regular s)
    (h₁ : core (N a) = 1) (h₂ : core (N b) = 1)
    (hi : index (scaleBy a r) = index (scaleBy b s))
    (hn : index (scaleBy a r) ≠ 0)
    (he : tag (scaleBy a r) = tag (scaleBy b s)) :
    N a = N b ∧ Rotates r s := by
  have ha := hn
  have hb := hn
  rw [scale_index] at ha
  rw [hi,scale_index] at hb
  have hp : 0 < N a := Nat.pos_of_ne_zero (by exact_mod_cast left_ne_zero_of_mul ha)
  have hq : 0 < N b := Nat.pos_of_ne_zero (by exact_mod_cast left_ne_zero_of_mul hb)
  obtain ⟨t,x,y,rfl,rfl,hc⟩ := common_scale (right_ne_zero_of_mul ha)
    (cancel_ratio (N_pos.mp hp) (N_pos.mp hq) hi hn he)
  rw [scale_mul,scale_mul] at hi
  rw [scale_mul] at hn
  have h := index_factors hi hn
  rw [scale_index] at hn
  have hax : 0 < N (a*x) := Nat.pos_of_ne_zero (by exact_mod_cast left_ne_zero_of_mul hn)
  obtain ⟨hf,hx,hy⟩ := separate_norms hp hq h₁ h₂ (hr x (divides_self x t))
    (hs y (divides_self y t)) hc hax h
  exact ⟨hf,rotated_of_units hx hy t⟩

end LatticeTriangles.Marks
end
