module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Combinatorics.DyadicFourCycles.CycleNumerals
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.FieldSimp

/-!
# Gaussian width for four Euclidean terminals
-/

@[expose] public section
noncomputable section
open scoped CycleComparison.Numerals

open Real MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace

namespace CycleComparison.Optimum

/-- Normalization of mean width on a unit interval. -/
theorem normal_abs :
    Real.sqrt (2 * π) * (∫ x : ℝ, |x| ∂gaussianReal 0 1) = 2 := by
  have half : (∫ x in Ioi (0 : ℝ), x * Real.exp (-(1/2) * x^2)) = 1 := by
    have h := integral_rpow_mul_exp_neg_mul_rpow (p:=2) (q:=1) (b:=1/2)
      (by norm_num) (by norm_num) (by norm_num)
    rw [show (-(1+1)/2:ℝ) = -1 by norm_num, show ((1+1)/2:ℝ) = 1 by norm_num,
      Real.rpow_neg_one, Real.Gamma_one] at h
    norm_num [Real.rpow_two] at h
    simpa only [neg_mul] using h
  rw [integral_gaussianReal_eq_integral_smul (by norm_num)]
  have he : (fun x : ℝ => gaussianPDFReal 0 1 x • |x|) =
      fun x => (Real.sqrt (2 * π))⁻¹ * (|x| * Real.exp (-(1/2) * |x|^2)) := by
    funext x
    simp only [gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero,smul_eq_mul,sq_abs]
    rw [show -(x ^ 2) / 2 = -(1/2) * x^2 by ring]
    ring
  rw [he,integral_const_mul,integral_comp_abs (f:=fun x => x * Real.exp (-(1/2)*x^2)),half]
  have h : 0 < Real.sqrt (2*π) := by positivity
  field_simp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The Gaussian width of the segment from -x to x is its length. -/
theorem projection (x : E) :
    Real.sqrt (2 * π) * (∫ g, |⟪x, g⟫| ∂stdGaussian E) = 2 * ‖x‖ := by
  have law : (stdGaussian E).map (innerSL ℝ x) =
      (gaussianReal 0 1).map (fun t : ℝ => ‖x‖ * t) := by
    rw [IsGaussian.map_eq_gaussianReal,integral_strongDual_stdGaussian,
      variance_dual_stdGaussian,innerSL_apply_norm,gaussianReal_map_const_mul,mul_zero,mul_one]
    congr 1
    ext
    exact Real.coe_toNNReal _ (sq_nonneg _)
  have h := congrArg (fun μ : Measure ℝ => (∫ t, |t| ∂μ)) law
  change (∫ t, |t| ∂(stdGaussian E).map (innerSL ℝ x)) =
    (∫ t, |t| ∂(gaussianReal 0 1).map (fun t : ℝ => ‖x‖ * t)) at h
  rw [integral_map (by fun_prop) (by fun_prop),integral_map (by fun_prop) (by fun_prop)] at h
  simp only [innerSL_apply_apply,abs_mul,abs_norm] at h
  rw [h,integral_const_mul,mul_left_comm,normal_abs,mul_comm]

/-- Largest projection, with the terminals in cyclic order. -/
def peak (a b c d g : E) : ℝ :=
  max (max ⟪a, g⟫ ⟪b, g⟫) (max ⟪c, g⟫ ⟪d, g⟫)

/-- Gaussian width in the normalization used for the wire charges. -/
def width (a b c d : E) : ℝ :=
  Real.sqrt (2 * π) * ∫ g, peak a b c d g ∂stdGaussian E

private theorem int_lin (x : E) : Integrable (fun g => ⟪x, g⟫) (stdGaussian E) :=
  IsGaussian.integrable_dual _ (innerSL ℝ x)

private theorem int_peak (a b c d : E) : Integrable (peak a b c d) (stdGaussian E) :=
  ((int_lin a).sup (int_lin b)).sup ((int_lin c).sup (int_lin d))

private theorem flip (a b c d : E) :
    (∫ g, peak a b c d (-g) ∂stdGaussian E) = ∫ g, peak a b c d g ∂stdGaussian E := by
  let e : E ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.neg ℝ
  have hm : AEStronglyMeasurable (peak a b c d) ((stdGaussian E).map e) := by
    rw [stdGaussian_map]
    exact (int_peak a b c d).aestronglyMeasurable
  have h := integral_map (φ := e) (by fun_prop) hm
  rw [stdGaussian_map] at h
  exact h.symm

private theorem two_max (x y : ℝ) : |x-y| + |x+y| = 2 * max |x| |y| := by
  simp only [abs_eq_max_neg, max_def]
  split_ifs <;> linarith

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem neg_peak (a b c d : E) (g : E) :
    peak a b c d (-g) = peak (-a) (-b) (-c) (-d) g := by
  simp [peak, inner_neg_right, inner_neg_left]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem proj_le (a b c d g : E) :
    |⟪(a-c)-(b-d), g⟫| + |⟪(a-c)+(b-d), g⟫| ≤
      2 * (peak a b c d g + peak (-a) (-b) (-c) (-d) g) := by
  simp only [inner_sub_left, inner_add_left, two_max, peak, inner_neg_left]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have h {x y a b : ℝ} (hx : x ≤ a) (hy : y ≤ a) (kx : -x ≤ b) (ky : -y ≤ b) :
      |x - y| ≤ a + b := by rw [abs_le]; constructor <;> linarith
  exact max_le
    (h ((le_max_left _ _).trans (le_max_left _ _))
      ((le_max_left _ _).trans (le_max_right _ _))
      ((le_max_left _ _).trans (le_max_left _ _))
      ((le_max_left _ _).trans (le_max_right _ _)))
    (h ((le_max_right _ _).trans (le_max_left _ _))
      ((le_max_right _ _).trans (le_max_right _ _))
      ((le_max_right _ _).trans (le_max_left _ _))
      ((le_max_right _ _).trans (le_max_right _ _)))

/-- Projecting the two diagonals gives a lower bound for the Gaussian width. -/
theorem width_lower (a b c d : E) :
    (‖(a-c)-(b-d)‖ + ‖(a-c)+(b-d)‖) / 2 ≤ width a b c d := by
  have h := integral_mono
    ((int_lin ((a-c)-(b-d))).abs.add (int_lin ((a-c)+(b-d))).abs)
    (((int_peak a b c d).add (int_peak (-a) (-b) (-c) (-d))).const_mul 2)
    (proj_le a b c d)
  have he : (∫ g, peak (-a) (-b) (-c) (-d) g ∂stdGaussian E) =
      ∫ g, peak a b c d g ∂stdGaussian E := by
    simp_rw [← neg_peak]
    exact flip a b c d
  change (∫ g, |⟪(a-c)-(b-d), g⟫| + |⟪(a-c)+(b-d),g⟫| ∂stdGaussian E) ≤
    ∫ g, 2 * (peak a b c d g + peak (-a) (-b) (-c) (-d) g) ∂stdGaussian E at h
  rw [integral_add (int_lin _).abs (int_lin _).abs, integral_const_mul,
    integral_add (int_peak ..) (int_peak ..), he] at h
  have hh := mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg (2 * π))
  rw [mul_add, projection, projection] at hh
  unfold width
  linarith

/-- The width is exact even for a degenerate centrally symmetric quadrilateral. -/
theorem width_symmetric (a b : E) :
    width a b (-a) (-b) = ‖a-b‖ + ‖a+b‖ := by
  have he (g : E) :
      2 * peak a b (-a) (-b) g = |⟪a-b,g⟫| + |⟪a+b,g⟫| := by
    simp only [peak, inner_neg_left, inner_sub_left, inner_add_left, two_max]
    rw [abs_eq_max_neg, abs_eq_max_neg, max_max_max_comm ⟪a,g⟫ ⟪b,g⟫]
  have hh : 2 * width a b (-a) (-b) = 2 * ‖a-b‖ + 2 * ‖a+b‖ := by
    unfold width
    rw [mul_left_comm, ← integral_const_mul]
    simp_rw [he]
    rw [integral_add (int_lin _).abs (int_lin _).abs, mul_add, projection, projection]
  linarith


end CycleComparison.Optimum
end
