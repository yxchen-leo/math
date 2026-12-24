module

public import Math.Geometry.LobeTriangles.RatioEnclosure
public import Math.Geometry.LobeTriangles.ContactData

/-!
# Interpreting the terminal brackets

The signs are checked on the original polynomial, then transferred
to the real parameter family. Adjacent numerators bound the point
of contact, and the two endpoint tests give open decimal bounds on
the optimal ratio.
-/

@[expose] public section
noncomputable section
namespace Lobe.Fixed.Curvature
open Set Real Filter
open scoped Topology

open IntegerOpt Lobe.Dual
variable {a n k p : ℕ}

theorem dyadic_v (j : ℕ) : (dyadic j).v = (j:ℝ)/2^123 := by
  rw [dyadic,V.shrink_v,V.num_v,Nat.cast_pow,Nat.cast_ofNat]

theorem sign_value (ha : 1 < (a:ℝ)) (n : ℕ) {x : V} (hx : x.v ∈ Ioo (0:ℝ) 1) :
    (signAt (stepV a) n x).v = contact (step a) (n*step a) (x.v^2) := by
  rw [explicit_test,original_power (step_mem ha) (sq_in hx).2.le,Real.rpow_natCast]
  simp only [signAt,V.add_v,V.sub_v,V.mul_v,V.div_v,V.one_v,V.pow_v,V.num_v,
    V.v2,stepV_v,power_v,mul_assoc]

theorem endpoints (ha : 1 < (a:ℝ)) (hd : 1 < (n:ℝ)*step a)
    (h : finalTest a n k p) :
    point (step a) (n*step a) ∈ Ioo ((k:ℝ)/2^123) ((k+1:ℝ)/2^123) ∧
    (p:ℝ)/10^25 < value a n ∧ value a n < (p+1:ℝ)/10^25 := by
  have hreg := standard (step_mem ha) hd
  simp only [finalTest,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hl,hm⟩,hr⟩,hs⟩,ht⟩,hu⟩,hv⟩ := h
  have hl' := V.pos_spec hl
  have hm' := V.lt_of hm
  have hr' : (dyadic (k+1)).v < 1 := by simpa only [V.one_v] using V.lt_of hr
  have h₁ := V.pos_spec hs
  have h₂ := V.lt_of ht
  rw [sign_value ha n ⟨hl',hm'.trans hr'⟩] at h₁
  rw [sign_value ha n ⟨hl'.trans hm',hr'⟩,V.zero_v] at h₂
  have he := endpoint_signs hreg hl' hm' hr' h₁ h₂
  constructor
  · simpa only [dyadic_v,Nat.cast_add,Nat.cast_one] using he
  have hn : 0 < n := by
    by_contra! hg
    rw [Nat.eq_zero_of_le_zero hg,Nat.cast_zero,zero_mul] at hd
    norm_num at hd
  apply ratio_enclosure ha hn hreg hl' hr' he (by positivity) (by positivity)
  · rw [IntegerOpt.model]
    simpa only [V.mul_v,V.sub_v,V.one_v,decV_v,boundV_v,ordinate_v,stepV_v] using V.lt_of hu
  rw [IntegerOpt.model]
  simpa only [V.mul_v,V.sub_v,V.one_v,decV_v,boundV_v,ordinate_v,stepV_v,
    Nat.cast_add,Nat.cast_one] using V.lt_of hv

end Lobe.Fixed.Curvature
end
