module

public import Math.Geometry.LobeTriangles.GaussianWide
public import Math.Geometry.LobeTriangles.Uniform

/-!
# Four Gaussian bounds for the two tails

A single positive abscissa gives a lower bound for the largest
secant slope. Its reciprocal therefore bounds the Gaussian optimum.
The estimates are evaluated before the uniform comparison factor
for the polynomial family is applied.
-/

@[expose] public section
noncomputable section
namespace Lobe.Fixed.Curvature
open Set Real Filter
open scoped Topology

variable {b d u x : ℝ}
open Lobe.Dual

def testTail (v y t : V) : Bool :=
  y.pos && V.below y 1 &&
    V.lt y (t*(gaussian v 0 false*(1-(1-y^2)*V.exp (-v*y^2))))

theorem tail_bound {v y t : V} (hd : 0 ≤ v.v) (ht : 0 ≤ t.v)
    (h : testTail v y t) : Profile.best v.v < t.v := by
  simp only [testTail,Bool.and_eq_true] at h
  obtain ⟨⟨hp,hs⟩,he⟩ := h
  have hx := V.pos_spec hp
  have hh : y.v ≤ 1 := by simpa only [V.one_v] using V.le_of hs
  have hg := Profile.gain_ge hd (show y.v ∈ Ioc (0:ℝ) 1 from ⟨hx,hh⟩)
  rw [Profile.best_inv hd,div_lt_iff₀ (Profile.gain_pos hd)]
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left hg ht)
  rw [Profile.g,← mul_div_assoc,lt_div_iff₀ hx,one_mul]
  simpa only [V.mul_v,V.sub_v,V.pow_v,V.exp_v,V.neg_v,V.one_v,gaussian_v,normJ,Lobe.Dual.ker]
    using V.lt_of he

theorem at_one : Profile.best 1 < 880942/1000000 := by
  have he := tail_bound (v:=1) (y:=V.num 87/V.num 100) (t:=V.num 880942/V.num 1000000)
    (by norm_num) (by norm_num) (by decide +kernel)
  simpa only [V.one_v,V.div_v,V.num_v,Nat.cast_ofNat] using he

theorem at_four : Profile.best 4 < 889315/1000000 := by
  have he := tail_bound (v:=4) (y:=V.num 505/V.num 1000) (t:=V.num 889315/V.num 1000000)
    (by norm_num) (by norm_num) (by decide +kernel)
  simpa only [V.v4,V.div_v,V.num_v,Nat.cast_ofNat] using he

theorem at_seven_fourths : Profile.best (7/4) < 895407/1000000 := by
  have he := tail_bound (v:=V.num 7/4) (y:=V.num 70/V.num 100) (t:=V.num 895407/V.num 1000000)
    (by norm_num) (by norm_num) (by decide +kernel)
  simpa only [V.v4,V.div_v,V.num_v,Nat.cast_ofNat] using he

theorem at_two : Profile.best 2 < 895446/1000000 := by
  have he := tail_bound (v:=2) (y:=V.num 667/V.num 1000) (t:=V.num 895446/V.num 1000000)
    (by norm_num) (by norm_num) (by decide +kernel)
  simpa only [V.v2,V.div_v,V.num_v,Nat.cast_ofNat] using he

theorem far_tails (hd : 0 ≤ d) (he : d ≤ 1 ∨ 4 ≤ d) :
    Profile.best d < 889315/1000000 := by
  rcases he with hl|hr
  · have hs : 1 ≤ D.v := by linarith [d0]
    exact (Profile.increasing.monotoneOn ⟨hd,hl.trans hs⟩ ⟨zero_le_one,hs⟩ hl).trans_lt
      (at_one.trans (by norm_num))
  have hs : D.v ≤ 4 := by linarith [d1]
  exact (Profile.decreasing.antitoneOn hs (hs.trans hr) hr).trans_lt at_four

theorem near_tails (hd : 0 ≤ d) (he : d ≤ 7/4 ∨ 2 ≤ d) :
    Profile.best d < 895446/1000000 := by
  rcases he with hl|hr
  · have hs : 7/4 ≤ D.v := by linarith [d0]
    exact (Profile.increasing.monotoneOn ⟨hd,hl.trans hs⟩ ⟨by norm_num,hs⟩ hl).trans_lt
      (at_seven_fourths.trans (by norm_num))
  have hs : D.v ≤ 2 := by linarith [d1]
  exact (Profile.decreasing.antitoneOn hs (hs.trans hr) hr).trans_lt at_two

end Lobe.Fixed.Curvature
end
