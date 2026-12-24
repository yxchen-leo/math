module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Geometry.LobeTriangles.Maximum
public import Math.Geometry.LobeTriangles.Optimal

/-!
# Uniform comparison with the Gaussian optimum

We bound the best area and the mass separately. These estimates
control all exponents with the same multiplicative error, even
when the exponent divided by the square of the outer root is large.
-/

@[expose] public section
noncomputable section

namespace Lobe.Fixed.Uniform
open Set Real MeasureTheory Lobe.Dual IntegerOpt
open Filter hiding ker
open scoped Interval Topology

def factor (A : ℝ) := 1-step A
def scale (A : ℝ) (n : ℕ) := (n:ℝ)/A^2

lemma factor_mem {A : ℝ} (hA : 1 < A) : factor A ∈ Ioo (0:ℝ) 1 := by
  exact ⟨sub_pos.mpr (step_mem hA).2,sub_lt_self _ (step_mem hA).1⟩

lemma scale_nonneg (A : ℝ) (n : ℕ) : 0 ≤ scale A n := div_nonneg (Nat.cast_nonneg n) (sq_nonneg A)

lemma power {u b : ℝ} (hb : 0 < b) (hu : 0 ≤ u) (h : b ≤ 1-u) (n : ℕ) :
    exp (-(n:ℝ)*u/b) ≤ (1-u)^n ∧ (1-u)^n ≤ exp (-(n:ℝ)*u) := by
  have hp := hb.trans_le h
  have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at hl
  have hu' : u/(1-u) ≤ u/b := div_le_div_of_nonneg_left hu hb h
  have he : (1-u)⁻¹-1 = u/(1-u) := by field_simp; ring
  have hi : -u/b ≤ log (1-u) := by rw [neg_div]; linarith
  have hj : log (1-u) ≤ -u := by linarith [Real.log_le_sub_one_of_pos hp]
  rw [←Real.exp_log hp,←Real.exp_nat_mul,Real.exp_le_exp,Real.exp_le_exp]
  constructor
  · convert mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg n) using 1
    ring
  simpa only [neg_mul,mul_neg] using mul_le_mul_of_nonneg_left hj (Nat.cast_nonneg n)

theorem pointwise {A x : ℝ} (hA : 1 < A) (n : ℕ) (hx : x ∈ Icc (-1:ℝ) 1) :
    ker (scale A n/factor A) x ≤ curve A n x ∧ curve A n x ≤ ker (scale A n) x := by
  have hi : x^2 ≤ 1 := by nlinarith [hx.1,hx.2]
  have ha := (step_mem hA).1
  have hu := mul_le_of_le_one_right ha.le hi
  have h := power (factor_mem hA).1 (mul_nonneg ha.le (sq_nonneg x)) (sub_le_sub le_rfl hu) n
  have he : -(scale A n/factor A)*x^2 = -(n:ℝ)*(step A*x^2)/factor A := by
    unfold scale step
    ring
  have he' : -scale A n*x^2 = -(n:ℝ)*(step A*x^2) := by unfold scale step; ring
  rw [IntegerOpt.model,cap,one_mul,ker,ker,he,he']
  exact ⟨mul_le_mul_of_nonneg_left h.1 (sub_nonneg.mpr hi),
    mul_le_mul_of_nonneg_left h.2 (sub_nonneg.mpr hi)⟩

lemma norm_scale {b : ℝ} (hb : b ∈ Ioo (0:ℝ) 1) (d : ℝ) :
    √b*normJ d ≤ normJ (d/b) := by
  have hs := Real.sqrt_pos.mpr hb.1
  have hr : √b ≤ 1 := by nlinarith [Real.sq_sqrt hb.1.le,hb.2]
  have hm (x : ℝ) : ker d x ≤ ker (d/b) (√b*x) := by
    rw [ker,ker,mul_pow,Real.sq_sqrt hb.1.le,show -(d/b)*(b*x^2)= -d*x^2 by field_simp [hb.1.ne'] ]
    exact mul_le_mul_of_nonneg_right (sub_le_sub le_rfl
      (mul_le_of_le_one_left (sq_nonneg _) hb.2.le)) (Real.exp_pos _).le
  have hc : Continuous (fun x => ker (d/b) (√b*x)) :=
    (ker_cont _).comp (continuous_const.mul continuous_id')
  have hh := intervalIntegral.integral_mono_on (by norm_num : (-1:ℝ) ≤ 1)
    ((ker_cont d).intervalIntegrable _ _ (μ:=volume)) (hc.intervalIntegrable ..) (fun x _ => hm x)
  rw [intervalIntegral.integral_comp_mul_left _ hs.ne',smul_eq_mul,mul_neg_one,mul_one] at hh
  have hp : 0 ≤ᵐ[volume.restrict (Ioc (-1:ℝ) 1)] ker (d/b) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy using
      mul_nonneg (by nlinarith [hy.1,hy.2] : 0 ≤ 1-y^2) (Real.exp_pos _).le
  have ht := intervalIntegral.integral_mono_interval (neg_le_neg hr) (neg_le_self hs.le) hr
    hp ((ker_cont _).intervalIntegrable ..)
  rw [normJ_int,normJ_int]
  exact le_trans ((le_inv_mul_iff₀ hs).mp hh) ht

lemma compare_den {A : ℝ} (hA : 1 < A) (n : ℕ) :
    normJ (scale A n/factor A) ≤ den A n ∧ den A n ≤ normJ (scale A n) := by
  rw [normJ_int,normJ_int]
  have hi := (curve_cont A n).intervalIntegrable (-1) 1 (μ:=volume)
  exact ⟨intervalIntegral.integral_mono_on (by norm_num : (-1:ℝ) ≤ 1)
      ((ker_cont _).intervalIntegrable ..) hi (fun _ hx => (pointwise hA n hx).1),
    intervalIntegral.integral_mono_on (by norm_num : (-1:ℝ) ≤ 1)
      hi ((ker_cont _).intervalIntegrable ..) (fun _ hx => (pointwise hA n hx).2)⟩

lemma abscissa {v w : ℝ} (hv : v ∈ Icc (0:ℝ) 1) (hw : w ∈ Icc (0:ℝ) 1) :
    (1-v)*w ∈ Icc (-1:ℝ) 1 := by
  exact ⟨le_trans (by norm_num : (-1:ℝ) ≤ 0) (mul_nonneg (sub_nonneg.mpr hv.2) hw.1),
    (mul_le_of_le_one_left hw.1 (sub_le_self _ hv.1)).trans hw.2⟩

lemma areas {A : ℝ} {n : ℕ} (hA : 1 < A) (hn : 0 < n) :
    Profile.width (scale A n/factor A)/den A n ≤ value A n ∧
    value A n ≤ Profile.width (scale A n)/den A n := by
  have hp := div_nonneg (scale_nonneg A n) (factor_mem hA).1.le
  constructor
  · have hw := Profile.width_feasible hp
    have hz : (Profile.width (scale A n/factor A),1) ∈ tents A n :=
      ⟨hw.1,hw.2.1,fun v hv => (hw.2.2 v hv).trans (pointwise hA n (abscissa hv hw.1)).1⟩
    simpa only [score,mul_one] using score_le hA hn hz (Profile.width_pos hp) one_pos
  obtain ⟨z,hz,_,_,he⟩ := IntegerOpt.realized hA hn
  have hu : Profile.feasible (scale A n) z :=
    ⟨hz.1,hz.2.1,fun v hv => (hz.2.2 v hv).trans (pointwise hA n (abscissa hv hz.1)).2⟩
  rw [he,score]
  exact div_le_div_of_nonneg_right (Profile.width_max (scale_nonneg A n) hu) (den_pos hA n).le

theorem sandwich {A : ℝ} {n : ℕ} (hA : 1 < A) (hn : 0 < n) :
    √(factor A)*Profile.best (scale A n/factor A) ≤ value A n ∧
    value A n ≤ Profile.best (scale A n)/√(factor A) := by
  have hf := factor_mem hA
  have hp := scale_nonneg A n
  have hs := Real.sqrt_pos.mpr hf.1
  have hb := div_nonneg hp hf.1.le
  have hm := norm_scale hf (scale A n)
  obtain ⟨hl,hu⟩ := compare_den hA n
  rw [Profile.best_eq hp,Profile.best_eq hb]
  constructor
  · apply le_trans _ (areas hA hn).1
    rw [←mul_div_assoc,div_le_div_iff₀ (Profile.den_pos _) (den_pos hA n),mul_comm (√_),mul_assoc]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hu hs.le).trans hm)
      (Profile.width_pos hb).le
  apply le_trans (areas hA hn).2
  rw [div_div]
  exact div_le_div_of_nonneg_left (Profile.width_pos hp).le (mul_pos (Profile.den_pos _) hs)
    (by rw [mul_comm]; exact hm.trans hl)

variable {ι : Type*} {l : Filter ι}

lemma limit_factor {A : ι → ℝ} (hA : Tendsto A l atTop) :
    Tendsto (fun k => factor (A k)) l (𝓝 1) := by
  have he := tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp hA)
  simpa only [Function.comp_def,factor,step,one_div,sub_zero] using (tendsto_const_nhds (x:=(1:ℝ))).sub he

theorem scale_limit {A : ι → ℝ} {n : ι → ℕ} {d : ℝ}
    (hA : Tendsto A l atTop) (hn : ∀ᶠ k in l, 0 < n k) (hd : 0 ≤ d)
    (hs : Tendsto (fun k => scale (A k) (n k)) l (𝓝 d)) :
    Tendsto (fun k => value (A k) (n k)) l (𝓝 (Profile.best d)) := by
  have hf := limit_factor hA
  have hr : Tendsto (fun k => √(factor (A k))) l (𝓝 1) := by simpa only [Real.sqrt_one] using hf.sqrt
  have h₁ := hA.eventually (eventually_gt_atTop (1:ℝ))
  have hg := (Profile.best_cont d (show d ∈ Ici (0:ℝ) from hd)).tendsto
  have he := hg.comp (tendsto_nhdsWithin_iff.mpr ⟨hs,Eventually.of_forall (fun k => scale_nonneg _ _)⟩)
  have he' := hs.div hf one_ne_zero
  rw [div_one] at he'
  have hm : ∀ᶠ k in l, scale (A k) (n k)/factor (A k) ∈ Ici (0:ℝ) := by
    filter_upwards [h₁] with k hk using div_nonneg (scale_nonneg _ _) (factor_mem hk).1.le
  have hlo := hr.mul (hg.comp (tendsto_nhdsWithin_iff.mpr ⟨he',hm⟩))
  have hhi := he.div hr one_ne_zero
  rw [one_mul] at hlo
  rw [div_one] at hhi
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
  · filter_upwards [h₁,hn] with k hk hn' using (sandwich hk hn').1
  filter_upwards [h₁,hn] with k hk hn' using (sandwich hk hn').2

theorem optimal_iff {A : ι → ℝ} {n : ι → ℕ} (hA : Tendsto A l atTop)
    (hn : ∀ᶠ k in l, 0 < n k) :
    Tendsto (fun k => sSup (planeFamily (A k))-value (A k) (n k)) l (𝓝 0) ↔
    Tendsto (fun k => scale (A k) (n k)) l (𝓝 D.v) := by
  refine ⟨near_exponents hA hn,fun h => ?_⟩
  have hs := scale_limit hA hn dp.le h
  rw [Profile.best_D,←Plane.answer.1] at hs
  simpa only [Function.comp_def,sub_self] using (Lobe.Fixed.answer.2.2.comp hA).sub hs

end Lobe.Fixed.Uniform
end
