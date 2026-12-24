module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Geometry.RecordTriangles.RadicalSum

/-!
# A two-variable inclusion-exclusion formula

The inner divisor range depends on the first divisor. This is forced by
the index of the frame whenever the Gaussian product actually divides it.
-/

@[expose] public section
namespace LatticeTriangles.Marks
open Finset Weight Inversion
open scoped Classical
set_option autoImplicit false
variable {d u v : ℕ} {r : Frame} {F : Finset Frame}

noncomputable def probe (u v : ℕ) (r : Frame) : ℝ :=
  if Divides (twist u v) r then signed u * signed v else 0

theorem probe_product (u v : ℕ) (r : Frame) :
    probe u v r = upperTerm r u * lowerTerm r v := by
  by_cases hu : signed u = 0
  · simp [probe,hu,upperTerm,summand]
  by_cases hv : signed v = 0
  · simp [probe,hv,lowerTerm,summand]
  simp only [probe,twist_divides (signed_support hu).1 (signed_support hv).1,
    upperTerm,lowerTerm,summand,upper,lower]
  split_ifs <;> simp_all

theorem probe_index (hr : index r = d) (h : probe u v r ≠ 0) : u*v ∣ d := by
  rw [probe] at h
  split at h
  next h' =>
    have he := divides_index h' hr
    rwa [twist_norm (left_ne_zero_of_mul h) (right_ne_zero_of_mul h)] at he
  next => contradiction

theorem probe_total (hd : 0 < d) (hr : index r = d) :
    (∑ u ∈ d.divisors, ∑ v ∈ (d/u).divisors, probe u v r) =
      if Regular r then 1 else 0 := by
  rw [← absence_product hd hr,sum_mul]
  refine sum_congr rfl ?_
  intro u hu
  rw [mul_sum]
  simp only [← probe_product]
  have hf := Nat.dvd_of_mem_divisors hu
  apply sum_subset (Nat.divisors_subset_of_dvd hd.ne' (Nat.div_dvd_of_dvd hf))
  intro v _ hv
  by_contra hne
  have h := Nat.div_pos (Nat.le_of_dvd hd hf) (Nat.pos_of_mem_divisors hu)
  exact hv (Nat.mem_divisors.mpr ⟨(Nat.dvd_div_iff_mul_dvd hf).mpr (probe_index hr hne),h.ne'⟩)

theorem sum_probe (F : Finset Frame) (u v : ℕ) :
    ∑ r ∈ F, probe u v r = signed u *
      (signed v * (((F.filter (Divides (twist u v))).card):ℝ)) := by
  rw [show (∑ r ∈ F, probe u v r) =
    (∑ r ∈ F, if Divides (twist u v) r then signed u * signed v else 0) from rfl,
    ← sum_filter,sum_const,nsmul_eq_mul]
  ring

theorem regular_total (hd : 0 < d) (hf : ∀ r ∈ F, index r = d) :
    ((F.filter Regular).card:ℝ) =
      ∑ u ∈ d.divisors, signed u * ∑ v ∈ (d/u).divisors, signed v *
        (((F.filter (Divides (twist u v))).card):ℝ) := by
  have h : ((F.filter Regular).card:ℝ) = ∑ r ∈ F, if Regular r then (1:ℝ) else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rw [h,sum_congr rfl (fun r hr => (probe_total hd (hf r hr)).symm),sum_comm]
  refine sum_congr rfl ?_
  intro u _
  rw [sum_comm,mul_sum]
  exact sum_congr rfl fun v _ => sum_probe F u v

theorem regular_weight (hd : 0 < d) (hf : ∀ r ∈ F, index r = d)
    (B : ℕ → ℕ → ℝ)
    (hb : ∀ u ∈ d.divisors, ∀ v ∈ (d/u).divisors,
      signed u ≠ 0 → signed v ≠ 0 →
        ((F.filter (Divides (twist u v))).card:ℝ) / 4 = B u v) :
    ((F.filter Regular).card:ℝ) / 4 =
      ∑ u ∈ d.divisors, signed u * ∑ v ∈ (d/u).divisors, signed v * B u v := by
  rw [regular_total hd hf,sum_div]
  refine sum_congr rfl ?_
  intro u hu
  rw [mul_div_assoc,sum_div]
  by_cases hm : signed u = 0
  · simp [hm]
  congr 1
  refine sum_congr rfl ?_
  intro v hv
  by_cases hn : signed v = 0
  · simp [hn]
  rw [mul_div_assoc,hb u hu v hv hm hn]

end LatticeTriangles.Marks
end
