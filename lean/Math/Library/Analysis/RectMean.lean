module

public import Mathlib

-- Reorganized for Lean 4.35.0. See NOTICE for sources and credits.

@[expose] public section

/-!
The mean over an expanding square, normalized by its area.
Independent of the abstract means used in the proof of MO 209236.
-/
noncomputable section
namespace RectMean
open Real Filter Finset MeasureTheory
open scoped Topology

abbrev Point := ℝ × ℝ

def mean (f : Point → ℝ) (T : ℝ) :=
  (∫ x in -T..T, ∫ y in -T..T, f (x,y)) / (2*T)^2

def Has (f : Point → ℝ) (a : ℝ) : Prop :=
  Continuous f ∧ Tendsto (mean f) atTop (𝓝 a)

variable {f g : Point → ℝ} {a b : ℝ}

lemma Has.congr (hf : Has f a) (h : ∀ z, f z = g z) : Has g a :=
  (funext h : f = g) ▸ hf

lemma Has.add (hf : Has f a) (hg : Has g b) :
    Has (fun z => f z + g z) (a+b) := by
  refine ⟨hf.1.add hg.1, (hf.2.add hg.2).congr' (Eventually.of_forall ?_)⟩
  intro T
  have inner (g : Point → ℝ) (h : Continuous g) (x : ℝ) :
      IntervalIntegrable (fun y => g (x,y)) volume (-T) T :=
    (h.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  have outer (g : Point → ℝ) (h : Continuous g) :
      IntervalIntegrable (fun x => ∫ y in -T..T, g (x,y)) volume (-T) T :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume) (f := fun x y => g (x,y)) h (-T) T).intervalIntegrable _ _
  unfold mean
  simp_rw [intervalIntegral.integral_add (inner f hf.1 _) (inner g hg.1 _)]
  rw [intervalIntegral.integral_add (outer f hf.1) (outer g hg.1),add_div]

lemma Has.scale (hf : Has f a) (c : ℝ) : Has (fun z => c*f z) (c*a) := by
  refine ⟨continuous_const.mul hf.1, (tendsto_const_nhds.mul hf.2).congr'
    (Eventually.of_forall ?_)⟩
  intro T
  simp only [mean, intervalIntegral.integral_const_mul, mul_div_assoc]

lemma cst (c : ℝ) : Has (fun _ => c) c := by
  refine ⟨continuous_const,tendsto_const_nhds.congr' ?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T ht
  simp only [mean,intervalIntegral.integral_const,smul_eq_mul]
  field_simp
  ring

lemma finite {ι : Type*} (s : Finset ι) (f : ι → Point → ℝ) (a : ι → ℝ)
    (hf : ∀ i ∈ s, Has (f i) (a i)) :
    Has (fun z => ∑ i ∈ s, f i z) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using cst 0
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (hf i (mem_insert_self _ _)).add (ih (fun j hj => hf j (mem_insert_of_mem hj)))

def band (v T : ℝ) : ℝ := if v = 0 then 2*T else v⁻¹*2*sin (v*T)

lemma line (v T b : ℝ) :
    (∫ x in -T..T, cos (v*x+b)) = band v T * cos b := by
  by_cases h : v = 0
  · rw [band,ite_eq_left h]
    simp only [h,zero_mul,zero_add,intervalIntegral.integral_const,smul_eq_mul]
    ring
  rw [intervalIntegral.integral_comp_mul_add cos h b,integral_cos,smul_eq_mul,
    band,ite_eq_right h,mul_neg,Real.sin_add,Real.sin_add,Real.sin_neg,Real.cos_neg]
  ring

lemma band_limit (v : ℝ) :
    Tendsto (fun T => band v T/(2*T)) atTop (𝓝 (if v = 0 then 1 else 0)) := by
  by_cases h : v = 0
  · rw [ite_eq_left h]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with T ht
    rw [band,ite_eq_left h,div_self (by positivity)]
  rw [ite_eq_right h,tendsto_zero_iff_abs_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _)
    _ ((tendsto_const_nhds (x := |v⁻¹|)).div_atTop tendsto_id)
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T ht
  change |band v T / (2*T)| ≤ |v⁻¹| / T
  rw [band,ite_eq_right h,abs_div,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),
    abs_of_pos (by positivity : (0:ℝ)<2*T)]
  apply (div_le_div_iff₀ (by positivity) ht).mpr
  nlinarith only [mul_le_mul_of_nonneg_left (abs_sin_le_one (v*T))
    (mul_nonneg (abs_nonneg v⁻¹) ht.le)]

def ray (u : Point) (c : ℝ) (z : Point) : ℝ :=
  cos (u.1*z.1+u.2*z.2+c)

lemma mean_ray (u : Point) (c T : ℝ) :
    mean (ray u c) T = (band u.1 T / (2*T)) * (band u.2 T / (2*T)) * cos c := by
  have h (x : ℝ) : (∫ y in -T..T, ray u c (x,y)) = band u.2 T * cos (u.1*x+c) := by
    simp only [ray,show ∀ y : ℝ, u.1*x+u.2*y+c = u.2*y+(u.1*x+c) by intro; ring]
    exact line _ _ _
  unfold mean
  simp_rw [h]
  rw [intervalIntegral.integral_const_mul,line]
  ring

lemma plain {u : Point} (h : u ≠ 0) (c : ℝ) : Has (ray u c) 0 := by
  refine ⟨by unfold ray; fun_prop, ?_⟩
  have H := ((band_limit u.1).mul (band_limit u.2)).mul (tendsto_const_nhds (x:=cos c))
  have e : (if u.1 = 0 then (1:ℝ) else 0) * (if u.2 = 0 then 1 else 0) * cos c = 0 := by
    by_cases hx : u.1 = 0
    · have hy : u.2 ≠ 0 := fun hy => h (Prod.ext hx hy)
      simp [hy]
    simp [hx]
  rw [e] at H
  exact H.congr' (Eventually.of_forall fun T => (mean_ray _ _ _).symm)

lemma pair {u v : Point} (h : -u ≠ v) (c d : ℝ) (hd : u = v → c = d) :
    Has (fun z => ray u c z * ray v d z) (if u = v then 1/2 else 0) := by
  have hp : u+v ≠ 0 := fun hx => h (neg_eq_of_add_eq_zero_right hx)
  have hm : Has (ray (u-v) (c-d)) (if u = v then 1 else 0) := by
    by_cases hv : u = v
    · rw [ite_eq_left hv,sub_eq_zero.mpr hv,sub_eq_zero.mpr (hd hv)]
      apply (cst 1).congr
      intro z
      simp [ray]
    rw [ite_eq_right hv]
    exact plain (sub_ne_zero.mpr hv) _
  have H := ((plain hp (c+d)).add hm).scale (1/2)
  rw [show (1:ℝ)/2 * (0 + if u = v then 1 else 0) =
      (if u = v then 1/2 else 0) by split <;> norm_num] at H
  apply H.congr
  intro z
  have a : ray (u+v) (c+d) z =
      cos ((u.1*z.1+u.2*z.2+c)+(v.1*z.1+v.2*z.2+d)) := by
    simp only [ray,Prod.fst_add,Prod.snd_add]
    congr 1; ring
  have b : ray (u-v) (c-d) z =
      cos ((u.1*z.1+u.2*z.2+c)-(v.1*z.1+v.2*z.2+d)) := by
    simp only [ray,Prod.fst_sub,Prod.snd_sub]
    congr 1; ring
  rw [a,b,Real.cos_add,Real.cos_sub]
  unfold ray
  ring

end RectMean
end
