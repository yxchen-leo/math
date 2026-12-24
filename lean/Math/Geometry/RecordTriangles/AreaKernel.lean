module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Geometry.RecordTriangles.SignedKernel

/-!
# Normalizing the area contribution of each split divisor

Both sides use the same area function. In particular the result does not
require it to be multiplicative. A nonzero outer term has f dividing the
split part of d, and therefore d/f retains the entire nonsplit part.
-/

@[expose] public section
namespace LatticeTriangles.Inversion
open Finset Weight Squares ArithmeticFunction
set_option autoImplicit false
variable {d f : ℕ}

theorem split_unit (hf : 0 < f) : core f = 1 ↔ splitPart f = f := by
  constructor
  · intro h
    simpa only [h,mul_one] using parts hf
  · intro h
    apply Nat.eq_of_mul_eq_mul_left hf
    simpa only [h,mul_one] using parts hf

theorem split_quotient (hd : 0 < d) (hf : f ∣ d) (h : core f = 1) :
    f ∣ splitPart d ∧ splitPart (d/f) = splitPart d / f ∧ core (d/f) = core d := by
  have h₁ := Nat.pos_of_dvd_of_pos hf hd
  have h₂ := Nat.div_pos (Nat.le_of_dvd hd hf) h₁
  have hs := split_mul h₁ h₂
  rw [Nat.mul_div_cancel' hf,(split_unit h₁).mp h] at hs
  have hc := core_mul h₁ h₂
  rw [Nat.mul_div_cancel' hf,h,one_mul] at hc
  exact ⟨⟨_,hs⟩, by rw [hs,Nat.mul_div_cancel_left _ h₁],hc.symm⟩

theorem split_divisors (hd : 0 < d) :
    d.divisors.filter (fun f => core f = 1) = (splitPart d).divisors := by
  ext f
  simp only [mem_filter,Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hf,_⟩,h⟩
    exact ⟨(split_quotient hd hf h).1,(split_pos hd).ne'⟩
  · rintro ⟨hf,_⟩
    exact ⟨⟨hf.trans (split_dvd hd),hd.ne'⟩,
      (split_unit (Nat.pos_of_dvd_of_pos hf (split_pos hd))).mpr (split_of_dvd hf hd)⟩

noncomputable def outer (A : ℕ → ℝ) : ArithmeticFunction ℝ :=
  ⟨fun f => if f ≠ 0 ∧ core f = 1 then A f else 0, by simp⟩

theorem outer_apply (A : ℕ → ℝ) (hf : 0 < f) :
    outer A f = if core f = 1 then A f else 0 := by
  simp [outer,hf.ne']

theorem restrict_sum (A : ℕ → ℝ) (g : ArithmeticFunction ℝ) (hd : 0 < d) :
    (outer A * g) d = ∑ f ∈ (splitPart d).divisors, A f * g (d/f) := by
  rw [convolution,← split_divisors hd,sum_filter]
  refine sum_congr rfl ?_
  intro f hf
  rw [outer_apply A (Nat.pos_of_mem_divisors hf),ite_mul,zero_mul]

theorem weighted_total (A : ℕ → ℝ) (hd : 0 < d) :
    (outer A * signedSum) d = mass (core d) * weightedSum A (splitPart d) := by
  rw [restrict_sum A _ hd,weightedSum,mul_sum]
  refine sum_congr rfl ?_
  intro f hf
  have hf' := Nat.dvd_of_mem_divisors hf
  have h₁ := Nat.pos_of_mem_divisors hf
  have hd' := hf'.trans (split_dvd hd)
  have h := split_quotient hd hd' ((split_unit h₁).mpr (split_of_dvd hf' hd))
  rw [signed_value (Nat.div_pos (Nat.le_of_dvd hd hd') h₁),h.2.1,h.2.2]
  ring

theorem weighted_center (A : ℕ → ℝ) (hd : 0 < d) :
    (outer A * signedSum) d / ((d:ℝ)*zetaTwo) = W A d / zetaTwo := by
  have h : (splitPart d:ℝ) * core d = d := by exact_mod_cast parts hd
  rw [weighted_total A hd,W,reciprocal,average,← h,div_mul_div_comm]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

end LatticeTriangles.Inversion
end
