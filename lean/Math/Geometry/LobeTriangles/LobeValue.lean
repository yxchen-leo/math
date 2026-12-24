module

public import Math.Geometry.LobeTriangles.LobeWidth
public import Math.Geometry.LobeTriangles.Optimal

/-!
# From the log ratio to the optimum for integer exponents

Every tent lies in the domain on which the exponential representation
agrees with the polynomial. The maximizing tent has positive height and
width, so the same ratio occurs among the planar triangles.
-/

@[expose] public section
noncomputable section
namespace Lobe.Fixed.Curvature
open Set Real Filter
open scoped Topology

variable {b d u x : ℝ}

theorem actual_width (h : Regular b d) : logWidth b d = log (width b d) := by
  have ht := point_mem h
  have hp := sub_pos.mpr (abscissa_mem h ⟨ht.1,ht.2.le⟩).2
  rw [width,ratio,Real.log_div ht.1.ne' hp.ne',abscissa,point_sq h,
    point,Real.log_sqrt (root_spec h).1.1.le]
  rfl

theorem actual_score (h : Regular b d) : exp (optimum b d) = width b d / moment b 0 d := by
  rw [optimum,actual_width h,exp_sub,Real.exp_log (width_mem h).1,Real.exp_log (positive_mass h.step d)]

open IntegerOpt
variable {A : ℝ} {n : ℕ}

theorem feasible_iff (hA : 1 < A) (n : ℕ) (z : ℝ × ℝ) :
    feasible (step A) (n*step A) z ↔ z ∈ tents A n := by
  change _ ↔ z.1 ∈ Icc (0:ℝ) 1 ∧ z.2 ∈ Icc (0:ℝ) 1 ∧
    ∀ t ∈ Icc (0:ℝ) 1, t*z.2 ≤ curve A n ((1-t)*z.1)
  unfold feasible
  refine and_congr_right fun hz => and_congr_right fun _ => ?_
  refine forall_congr' fun t => forall_congr' fun ht => ?_
  have hx : (1-t)*z.1 ∈ Icc (-1:ℝ) 1 :=
    ⟨le_trans (by norm_num : (-1:ℝ) ≤ 0) (mul_nonneg (sub_nonneg.mpr ht.2) hz.1),
    (mul_le_of_le_one_left hz.1 (sub_le_self _ ht.1)).trans hz.2⟩
  rw [original_curve hA n hx]

theorem greatest (hA : 1 < A) (h : Regular (step A) (n*step A)) :
    IsGreatest (score A n '' tents A n) (exp (optimum (step A) (n*step A))) := by
  rw [actual_score h,polynomial_den hA n]
  refine ⟨⟨(_,1),(feasible_iff hA n _).mp (width_feasible h),by simp [score]⟩,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  exact div_le_div_of_nonneg_right (width_max h ((feasible_iff hA n z).mpr hz)) (den_pos hA n).le

theorem planar_value (hA : 1 < A) (hn : 0 < n) (h : Regular (step A) (n*step A)) :
    exp (optimum (step A) (n*step A)) = value A n := by
  apply le_antisymm
  · have hh := score_le hA hn ((feasible_iff hA n _).mp (width_feasible h))
      (width_mem h).1 one_pos
    rw [actual_score h,polynomial_den hA n]
    simpa only [score,mul_one] using hh
  obtain ⟨z,hz,_,_,he⟩ := realized hA hn
  rw [he]
  exact (greatest hA h).2 ⟨z,hz,rfl⟩

end Lobe.Fixed.Curvature
end
