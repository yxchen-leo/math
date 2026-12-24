module

public import Math.Geometry.LobeTriangles.LobeSlope

/-!
# Uniform estimates in one curvature cell

For the given outer roots, the base of the power is bounded away
from zero. Two strict tests locate the contact for every parameter
in a closed interval, including the shared endpoints.
-/

@[expose] public section
noncomputable section
namespace Lobe.Fixed.Curvature
open Set Real Filter
open scoped Topology

variable {b d u x : ℝ}
variable {a c l r : ℝ}

def beta : ℝ := 9999/10000

structure Cell (a c l r : ℝ) : Prop where
  low : 7/4 ≤ a
  order : a < c
  high : c ≤ 2
  left : 0 < l
  mid : l < r
  right : r < 1
  beginTest : 1 < (1+l+2*a*l*(1-l))*exp (-(c/beta)*l)
  endTest : (1+r+2*c*r*(1-r)/beta)*exp (-a*r) < 1

theorem beta_pos : 0 < beta := by norm_num [beta]

theorem step_small (hb : b ∈ Ioc (0:ℝ) (1/10000)) : b ∈ Ioo (0:ℝ) 1 :=
  ⟨hb.1,hb.2.trans_lt (by norm_num)⟩

theorem base_bounds (hb : b ∈ Ioc (0:ℝ) (1/10000)) (hu : u ∈ Icc (0:ℝ) 1) :
    base b u ∈ Icc beta 1 := by
  unfold base beta
  exact ⟨by linarith [hb.2,mul_le_of_le_one_right hb.1.le hu.2],
    sub_le_self _ (mul_nonneg hb.1.le hu.1)⟩

theorem phi_cell (hb : b ∈ Ioc (0:ℝ) (1/10000)) (hu : u ∈ Icc (0:ℝ) 1) :
    u ≤ phi b u ∧ phi b u ≤ u/beta := by
  obtain ⟨h₁,h₂⟩ := phi_bounds (step_small hb) hu
  exact ⟨h₁,h₂.trans (div_le_div_of_nonneg_left hu.1 beta_pos (base_bounds hb hu).1)⟩

theorem wave_cell (hb : b ∈ Ioc (0:ℝ) (1/10000)) (ha : 0 ≤ a)
    (hd : d ∈ Icc a c) (hu : u ∈ Icc (0:ℝ) 1) :
    exp (-(c/beta)*u) ≤ wave b d u ∧ wave b d u ≤ exp (-a*u) := by
  obtain ⟨h₁,h₂⟩ := phi_cell hb hu
  have hn := hu.1.trans h₁
  have hp := ha.trans hd.1
  simp only [wave,Real.exp_le_exp,neg_mul,neg_le_neg_iff]
  constructor
  · rw [div_mul_eq_mul_div,mul_div_assoc]
    exact mul_le_mul hd.2 h₂ hn (hp.trans hd.2)
  exact mul_le_mul hd.1 h₁ hu.1 hp

theorem regular_cell (hb : b ∈ Ioc (0:ℝ) (1/10000))
    (hc : Cell a c l r) (hd : d ∈ Icc a c) : Regular b d :=
  standard (step_small hb) (by linarith [hc.low,hd.1])

theorem test_positive (hb : b ∈ Ioc (0:ℝ) (1/10000))
    (hc : Cell a c l r) (hd : d ∈ Icc a c) : 0 < contact b d l := by
  have hl : l ∈ Icc (0:ℝ) 1 := ⟨hc.left.le,(hc.mid.trans hc.right).le⟩
  have ha : 0 ≤ a := by linarith [hc.low]
  have hw := (wave_cell hb ha hd hl).1
  have hi := base_bounds hb hl
  have hp := beta_pos.trans_le hi.1
  have hs : 0 ≤ 1-l := sub_nonneg.mpr hl.2
  have ht := hl.1
  have he : 2*a*l*(1-l) ≤ 2*d*l*(1-l)/base b l := by
    rw [le_div_iff₀ hp]
    exact (mul_le_of_le_one_right (by positivity) hi.2).trans (by gcongr;exact hd.1)
  rw [explicit_test,sub_pos]
  exact hc.beginTest.trans_le (mul_le_mul_of_nonneg_right (add_le_add le_rfl he)
    (Real.exp_pos _).le |>.trans (mul_le_mul_of_nonneg_left hw
      (add_nonneg (by positivity) ((show 0 ≤ 2*a*l*(1-l) by positivity).trans he))))

theorem test_negative (hb : b ∈ Ioc (0:ℝ) (1/10000))
    (hc : Cell a c l r) (hd : d ∈ Icc a c) : contact b d r < 0 := by
  have hr : r ∈ Icc (0:ℝ) 1 := ⟨(hc.left.trans hc.mid).le,hc.right.le⟩
  have ha : 0 ≤ a := by linarith [hc.low]
  have hw := (wave_cell hb ha hd hr).2
  have hi := base_bounds hb hr
  have hp := beta_pos
  have hs : 0 ≤ 1-r := sub_nonneg.mpr hr.2
  have ht := hr.1
  have hn := ha.trans hd.1
  have hy := hn.trans hd.2
  have he : 2*d*r*(1-r)/base b r ≤ 2*c*r*(1-r)/beta := by
    gcongr
    · exact hd.2
    · exact hi.1
  rw [explicit_test,sub_neg]
  exact lt_of_le_of_lt (mul_le_mul (add_le_add le_rfl he) hw (positive_wave _ _ _).le
    (by positivity)) hc.endTest

theorem bracket (hb : b ∈ Ioc (0:ℝ) (1/10000))
    (hc : Cell a c l r) (hd : d ∈ Icc a c) : root b d ∈ Ioo l r := by
  obtain ⟨_,he,_,hl,hr⟩ := root_spec (regular_cell hb hc hd)
  have ht := test_positive hb hc hd
  have hs := test_negative hb hc hd
  constructor
  · rcases lt_trichotomy l (root b d) with h|h|h
    · exact h
    · rw [h,he] at ht
      exact (lt_irrefl _ ht).elim
    exact (ht.not_ge (hr l ⟨h,(hc.mid.trans hc.right).le⟩).le).elim
  rcases lt_trichotomy (root b d) r with h|h|h
  · exact h
  · rw [← h,he] at hs
    exact (lt_irrefl _ hs).elim
  exact (hs.not_ge (hl r ⟨hc.left.trans hc.mid,h⟩).le).elim

end Lobe.Fixed.Curvature
end
