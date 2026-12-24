module

public import Math.Geometry.LobeTriangles.LobeEnvelope

/-!
# The parameter derivative of each integral moment

Clamping the squared coordinate to one extends the integrands
continuously beyond the interval. This extension changes no integral.
-/

@[expose] public section
noncomputable section
namespace Lobe.Fixed.Curvature
open Set Real Filter
open scoped Topology

variable {b d u x : ℝ}
open MeasureTheory
open scoped Interval

def clip (x : ℝ) := min (x^2) 1
def weight (b : ℝ) (k : ℕ) (d x : ℝ) :=
  phi b (clip x)^k * shape b d (clip x)
def moment (b : ℝ) (k : ℕ) (d : ℝ) := ∫ x in (-1:ℝ)..1, weight b k d x

theorem clip_mem (x : ℝ) : clip x ∈ Icc (0:ℝ) 1 :=
  ⟨le_min (sq_nonneg x) zero_le_one, min_le_right _ _⟩

theorem clip_eq (hx : x ∈ Icc (-1:ℝ) 1) : clip x = x^2 :=
  min_eq_left (by nlinarith [hx.1,hx.2])

theorem continuity (hb : b ∈ Ioo (0:ℝ) 1) (k : ℕ) :
    Continuous (fun t : ℝ × ℝ => weight b k t.1 t.2) := by
  have hc : Continuous clip := by unfold clip; fun_prop
  have hq : Continuous (fun t : ℝ × ℝ => base b (clip t.2)) := by unfold base; fun_prop
  have hf : Continuous (fun t : ℝ × ℝ => phi b (clip t.2)) :=
    (hq.log (fun t => (base_pos hb (clip_mem t.2).2).ne')).neg.div_const b
  unfold weight shape wave
  fun_prop

theorem continuous_weight (hb : b ∈ Ioo (0:ℝ) 1) (k : ℕ) (d : ℝ) :
    Continuous (weight b k d) :=
  (continuity hb k).comp (f := fun x : ℝ => (d,x)) (by fun_prop)

theorem weight_nonneg (hb : b ∈ Ioo (0:ℝ) 1) (k : ℕ) (d x : ℝ) :
    0 ≤ weight b k d x := by
  have hc := clip_mem x
  exact mul_nonneg (pow_nonneg (hc.1.trans (phi_bounds hb hc).1) k)
    (mul_nonneg (sub_nonneg.mpr hc.2) (positive_wave _ _ _).le)

theorem positive_mass (hb : b ∈ Ioo (0:ℝ) 1) (d : ℝ) : 0 < moment b 0 d := by
  refine intervalIntegral.integral_pos (by norm_num) (continuous_weight hb 0 d).continuousOn
    (fun x _ => weight_nonneg hb _ d x) ⟨0,⟨by norm_num,by norm_num⟩,?_⟩
  simp [weight,clip,shape,wave,phi,base]

theorem derivative_moment (hb : b ∈ Ioo (0:ℝ) 1) (k : ℕ) (d : ℝ) :
    HasDerivAt (moment b k) (-moment b (k+1) d) d := by
  let s := Icc (d-1) (d+1)
  have hs : s ∈ 𝓝 d := Icc_mem_nhds (by linarith) (by linarith)
  have hc := (continuity hb (k+1)).neg
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_uIcc).exists_bound_of_continuousOn
    (s:=s ×ˢ [[(-1:ℝ),1]]) hc.continuousOn
  have hd : ∀ᵐ t : ℝ ∂volume, t ∈ Ι (-1:ℝ) 1 → ∀ x ∈ s, ‖-weight b (k+1) x t‖ ≤ C :=
    Eventually.of_forall (fun t ht x hx => hC (x,t) ⟨hx,uIoc_subset_uIcc ht⟩)
  have hf (t x : ℝ) :
      HasDerivAt (fun d => weight b k d t) (-weight b (k+1) x t) x := by
    unfold weight
    convert (parameter_shape b x (clip t)).const_mul (phi b (clip t)^k) using 1
    ring
  have hi := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := weight b k) (F' := fun x t => -weight b (k+1) x t) (bound := fun _ => C)
    (a := -1) (b := 1) hs (Eventually.of_forall fun x => (continuous_weight hb k x).aestronglyMeasurable)
    ((continuous_weight hb k d).intervalIntegrable ..)
    (continuous_weight hb (k+1) d).neg.aestronglyMeasurable hd
    intervalIntegrable_const (Eventually.of_forall fun t _ x _ => hf t x)).2
  rw [intervalIntegral.integral_neg] at hi
  exact hi

theorem unclip (b : ℝ) (k : ℕ) (d : ℝ) :
    moment b k d = ∫ x in (-1:ℝ)..1, phi b (x^2)^k * abscissa b d x := by
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at hx
  simp only [weight,clip_eq hx,abscissa]

theorem polynomial_den {A : ℝ} (hA : 1 < A) (n : ℕ) :
    moment (IntegerOpt.step A) 0 (n*IntegerOpt.step A) = den A n := by
  rw [unclip]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at hx
  simp only [pow_zero,one_mul,original_curve hA n hx]

end Lobe.Fixed.Curvature
end
