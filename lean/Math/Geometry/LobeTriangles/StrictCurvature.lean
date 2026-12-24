module

public import Math.Geometry.LobeTriangles.CellCover
public import Math.Geometry.LobeTriangles.LobeRaw
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.Slope

/-!
# Uniform strict concavity

On each closed cell the contact and moment bounds give the same
strictly negative upper bound. There is no exceptional point at a
shared endpoint. The adjacent secant slopes decrease strictly.
-/

@[expose] public section
noncomputable section
namespace Lobe.Fixed.Curvature
open Set Real Filter
open scoped Topology

variable {b d u x : ℝ}
variable {a c l r : ℝ}

theorem curvature_cell (hb : b ∈ Ioc (0:ℝ) (1/10000))
    (hc : Checked a c l r) (hd : d ∈ Icc a c) :
    deriv (deriv (optimum b)) d ≤ cap a c l r := by
  have h := regular_cell hb hc.toCell hd
  obtain ⟨hu,hv⟩ := spatial_bound hb hc.toCell hd
  have hz := mixed_bound hb hc.toCell hd
  have hq := div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ hc.posMixed.le hz 2) hu hv
  have hs := parameter_bound hb hc.toCell hd
  have ht := variance_bound hb (by linarith [hc.low] : 0 ≤ a) hd
  rw [(second_optimum h).deriv,cap]
  linarith only [ht,hs,hq]

theorem curvature (hb : b ∈ Ioc (0:ℝ) (1/10000)) (hd : d ∈ Icc (7/4:ℝ) 2) :
    deriv (deriv (optimum b)) d ≤ -(9526/1000000) := by
  obtain ⟨a,c,l,r,hc,he⟩ := covered hd
  exact (curvature_cell hb hc he).trans hc.bound

theorem on_grid (hb : b ∈ Ioc (0:ℝ) (1/10000)) (hd : d ∈ Icc (7/4:ℝ) 2) :
    Regular b d := standard (step_small hb) (by linarith [hd.1])

theorem concavity (hb : b ∈ Ioc (0:ℝ) (1/10000)) :
    StrictConcaveOn ℝ (Icc (7/4:ℝ) 2) (optimum b) := by
  apply strictConcaveOn_of_deriv2_neg' (convex_Icc _ _)
  · exact fun _ hx => (first_optimum (on_grid hb hx)).continuousAt.continuousWithinAt
  exact fun _ hx => (curvature hb hx).trans_lt (by norm_num)

theorem differences (hb : b ∈ Ioc (0:ℝ) (1/10000)) (ht : 0 < x)
    (hl : d-x ∈ Icc (7/4:ℝ) 2) (hr : d+x ∈ Icc (7/4:ℝ) 2) :
    optimum b (d+x) - optimum b d < optimum b d - optimum b (d-x) := by
  have he := (concavity hb).slope_anti_adjacent hl hr (y:=d) (by linarith) (by linarith)
  rw [add_sub_cancel_left,sub_sub_cancel] at he
  exact (div_lt_div_iff_of_pos_right ht).mp he

theorem from_left (hb : b ∈ Ioc (0:ℝ) (1/10000))
    (hx : x ∈ Icc (7/4:ℝ) 2) (hd : d ∈ Icc (7/4:ℝ) 2)
    (hxu : x ≤ u) (hud : u < d) (h : optimum b u < optimum b d) :
    optimum b x < optimum b d := by
  rcases hxu.eq_or_lt with he|he
  · exact he.symm ▸ h
  have hs := (concavity hb).slope_anti_adjacent hx hd he hud
  have ht := (div_pos (sub_pos.mpr h) (sub_pos.mpr hud)).trans hs
  exact (sub_pos.mp ((div_pos_iff_of_pos_right (sub_pos.mpr he)).mp ht)).trans h

theorem from_right (hb : b ∈ Ioc (0:ℝ) (1/10000))
    (hx : x ∈ Icc (7/4:ℝ) 2) (hd : d ∈ Icc (7/4:ℝ) 2)
    (hdu : d < u) (hux : u ≤ x) (h : optimum b u < optimum b d) :
    optimum b x < optimum b d := by
  rcases hux.eq_or_lt with he|he
  · exact he ▸ h
  have hs := (concavity hb).slope_anti_adjacent hd hx hdu he
  have ht := hs.trans (div_neg_of_neg_of_pos (sub_neg.mpr h) (sub_pos.mpr hdu))
  have hn : optimum b x - optimum b u < 0 := by
    rw [div_lt_iff₀ (sub_pos.mpr he),zero_mul] at ht
    exact ht
  exact (sub_neg.mp hn).trans h

end Lobe.Fixed.Curvature
end
