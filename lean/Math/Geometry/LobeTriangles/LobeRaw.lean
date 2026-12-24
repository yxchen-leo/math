module

public import Math.Geometry.LobeTriangles.LobeBracket
public import Math.Geometry.LobeTriangles.Moments

/-!
# Uniform bounds for the moments

Each Gaussian integral below is over the full symmetric interval.
This contributes a factor two to each integral in the paper, which
cancels on normalization. The powers of beta come from bounding phi
and are independent of the Gaussian parameters.
-/

@[expose] public section
noncomputable section
namespace Lobe.Fixed.Curvature
open Set Real Filter
open scoped Topology

variable {b d u x : ℝ}
variable {a c l r : ℝ}
open Lobe.Dual
open MeasureTheory (volume)

def gaussWeight (v : ℝ) (k : ℕ) (x : ℝ) := exp (-v*x^2)*bas (2*k) false x

theorem gauss_pos (v : ℝ) (k : ℕ) : 0 < raw v (2*k) false := by
  rw [Profile.raw_diff]
  exact sub_pos.mpr (Profile.mstep k v)

theorem gauss_cont (v : ℝ) (k : ℕ) : Continuous (gaussWeight v k) :=
  Continuous.mul (by fun_prop) (bas_cont (2*k) false)

theorem gauss_identity (v : ℝ) (k : ℕ) (x : ℝ) :
    gaussWeight v k x = (x^2)^k * ((1-x^2)*exp (-v*x^2)) := by
  simp only [gaussWeight,bas,psi,Bool.false_eq_true,ite_false,pow_mul]
  ring

theorem density_bounds (hb : b ∈ Ioc (0:ℝ) (1/10000)) (ha : 0 ≤ a)
    (hd : d ∈ Icc a c) (k : ℕ) (hx : x ∈ Icc (-1:ℝ) 1) :
    gaussWeight (c/beta) k x ≤ weight b k d x ∧
    weight b k d x ≤ gaussWeight a k x / beta^k := by
  have hh : x^2 ∈ Icc (0:ℝ) 1 := ⟨sq_nonneg _,by nlinarith [hx.1,hx.2]⟩
  have hs := sub_nonneg.mpr hh.2
  obtain ⟨hp,hq⟩ := phi_cell hb hh
  obtain ⟨he,hf⟩ := wave_cell hb ha hd hh
  have ht := hh.1.trans hp
  have hg := positive_wave b d (x^2)
  have hy := beta_pos
  rw [weight,clip_eq hx,gauss_identity,gauss_identity,shape]
  constructor
  · gcongr
  rw [mul_div_right_comm,← div_pow]
  gcongr

theorem moment_bounds (hb : b ∈ Ioc (0:ℝ) (1/10000)) (ha : 0 ≤ a)
    (hd : d ∈ Icc a c) (k : ℕ) :
    raw (c/beta) (2*k) false ≤ moment b k d ∧
    moment b k d ≤ raw a (2*k) false / beta^k := by
  have hi := (continuous_weight (step_small hb) k d).intervalIntegrable (-1) 1 (μ:=volume)
  have ht : (-1:ℝ) ≤ 1 := by norm_num
  refine ⟨intervalIntegral.integral_mono_on ht
    ((gauss_cont (c/beta) k).intervalIntegrable ..) hi
    (fun _ hx => (density_bounds hb ha hd k hx).1),?_⟩
  rw [raw,← intervalIntegral.integral_div]
  exact intervalIntegral.integral_mono_on ht hi
    (((gauss_cont a k).div_const _).intervalIntegrable ..)
    (fun _ hx => (density_bounds hb ha hd k hx).2)

theorem normalized_bounds (hb : b ∈ Ioc (0:ℝ) (1/10000)) (ha : 0 ≤ a)
    (hd : d ∈ Icc a c) :
    raw (c/beta) 4 false / raw a 0 false ≤ moment b 2 d / moment b 0 d ∧
    mean b d ∈ Icc (0:ℝ) (raw a 2 false / (beta*raw (c/beta) 0 false)) := by
  have ht := positive_mass (step_small hb) d
  have hp := beta_pos
  have he := gauss_pos (c/beta) 0
  have hf := gauss_pos (c/beta) 2
  have hg := gauss_pos (c/beta) 1
  have hu := gauss_pos a 1
  have hm := moment_bounds hb ha hd 0
  have hn := moment_bounds hb ha hd 1
  have hq := (moment_bounds hb ha hd 2).1
  norm_num at he hf hg hu hm hn hq
  refine ⟨div_le_div₀ (hf.trans_le hq).le hq ht hm.2,div_nonneg (hg.trans_le hn.1).le ht.le,?_⟩
  rw [← div_div]
  exact div_le_div₀ (by positivity) hn.2 he hm.1

theorem variance_bound (hb : b ∈ Ioc (0:ℝ) (1/10000)) (ha : 0 ≤ a)
    (hd : d ∈ Icc a c) :
    raw (c/beta) 4 false / raw a 0 false -
      (raw a 2 false / (beta*raw (c/beta) 0 false))^2 ≤ variance b d := by
  obtain ⟨he,hl,hr⟩ := normalized_bounds hb ha hd
  exact sub_le_sub he (pow_le_pow_left₀ hl hr 2)

end Lobe.Fixed.Curvature
end
