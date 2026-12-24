module

public import Math.Geometry.LobeTriangles.StrictCurvature
public import Math.Geometry.LobeTriangles.LobeValue

/-!
# Comparison on the integer grid

The two adjacent comparisons use only enclosures at individual
integers. Strict concavity then controls every other integer in
the closed interval. This calculation does not use a prior theorem
about the maximizing integer.
-/

@[expose] public section
noncomputable section
namespace Lobe.Fixed.Curvature
open Set Real Filter
open scoped Topology

variable {b d u x : ℝ}
open IntegerOpt
variable {A : ℝ} {k n : ℕ}

def interiorGrid (A : ℝ) (n : ℕ) : Prop :=
  (n:ℝ)*step A ∈ Icc (7/4:ℝ) 2

theorem large_step (ha : 100 ≤ A) : step A ∈ Ioc (0:ℝ) (1/10000) :=
  ⟨(step_mem (by linarith : 1 < A)).1,one_div_le_one_div_of_le (by norm_num) (by nlinarith)⟩

theorem score_order (ha : 100 ≤ A) (hk : 0 < k) (hn : 0 < n)
    (hx : interiorGrid A k) (hy : interiorGrid A n) :
    value A k < value A n ↔
      optimum (step A) (k*step A) < optimum (step A) (n*step A) := by
  have hA : 1 < A := by linarith
  rw [← planar_value hA hk (on_grid (large_step ha) hx),
    ← planar_value hA hn (on_grid (large_step ha) hy),Real.exp_lt_exp]

theorem neighbors (ha : 100 ≤ A) (hn : 1 < n)
    (hl : interiorGrid A (n-1)) (hc : interiorGrid A n) (hr : interiorGrid A (n+1))
    (h : max (value A (n-1)) (value A (n+1)) < value A n)
    (hk : 0 < k) (hne : k ≠ n) (hx : interiorGrid A k) :
    value A k < value A n := by
  have hb := large_step ha
  have ht := hb.1
  apply (score_order ha hk (by omega) hx hc).mpr
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp h
  rcases hne.lt_or_gt with hkn|hkn
  · have he := (score_order ha (by omega) (by omega) hl hc).mp h₁
    refine from_left hb hx hc ?_ ?_ he
    · exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show k ≤ n-1 by omega)) ht.le
    exact mul_lt_mul_of_pos_right (by exact_mod_cast (show n-1 < n by omega)) ht
  have he := (score_order ha (by omega) (by omega) hr hc).mp h₂
  refine from_right hb hx hc ?_ ?_ he
  · exact mul_lt_mul_of_pos_right (by exact_mod_cast Nat.lt_succ_self n) ht
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show n+1 ≤ k by omega)) ht.le

theorem neighbors_100 : max (value 100 18802) (value 100 18804) < value 100 18803 := by
  exact max_lt_iff.mpr ⟨value_18802.2.trans ((by norm_num : (89552946620428347762:ℝ)/10^20 <
    89552946621230877425/10^20).trans value_18803.1),
    value_18804.2.trans ((by norm_num : (89552946608663322645:ℝ)/10^20 <
    89552946621230877425/10^20).trans value_18803.1)⟩

theorem neighbors_1000 : max (value 1000 1880214) (value 1000 1880216) < value 1000 1880215 := by
  apply max_lt_iff.mpr
  exact ⟨lt_trans value_1880214.2 (lt_trans (by norm_num) value_1880215.1),
    lt_trans value_1880216.2 (lt_trans (by norm_num) value_1880215.1)⟩

theorem interior_100 (hk : 0 < k) (hne : k ≠ 18803) (hx : interiorGrid 100 k) :
    value 100 k < value 100 18803 :=
  neighbors (by norm_num) (by norm_num) (by norm_num [interiorGrid,step])
    (by norm_num [interiorGrid,step]) (by norm_num [interiorGrid,step]) neighbors_100 hk hne hx

theorem interior_1000 (hk : 0 < k) (hne : k ≠ 1880215) (hx : interiorGrid 1000 k) :
    value 1000 k < value 1000 1880215 :=
  neighbors (by norm_num) (by norm_num) (by norm_num [interiorGrid,step])
    (by norm_num [interiorGrid,step]) (by norm_num [interiorGrid,step]) neighbors_1000 hk hne hx

end Lobe.Fixed.Curvature
end
