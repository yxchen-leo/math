module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.NormNum
public import Math.Combinatorics.DyadicFourCycles.TerminalWidth

/-!
# A sharp bound for the common wire cost
-/

@[expose] public section
noncomputable section
open scoped CycleComparison.Numerals

open Set
open scoped RealInnerProductSpace

namespace CycleComparison.Optimum

/-- The split set may omit either endpoint. -/
def cost (I : Set ℝ) (A B : ℝ) : ℝ :=
  sSup ((fun p ↦ p*A + (1-p)*B) '' I)

/-- Best ratio from the square and the two collinear placements. -/
def sharp (I : Set ℝ) : ℝ :=
  max (Real.sqrt 2 - 1) (max (2*sInf I) (2*(1-sSup I)))

variable {I : Set ℝ}

private theorem split_le (hI : I ⊆ Icc (0:ℝ) 1) (A B : ℝ) {p : ℝ} (hp : p ∈ I) :
    p*A + (1-p)*B ≤ cost I A B := by
  unfold cost
  refine le_csSup ?_ (mem_image_of_mem _ hp)
  use max A B
  rintro _ ⟨t, ht, rfl⟩
  have := hI ht
  exact (add_le_add
    (mul_le_mul_of_nonneg_left (le_max_left A B) this.1)
    (mul_le_mul_of_nonneg_left (le_max_right A B) (sub_nonneg.mpr this.2))).trans
    (le_of_eq (by ring))

private theorem upper_endpoint {x y C : ℝ} (hne : I.Nonempty) (hy : y ≤ x)
    (h : ∀ p ∈ I, p*x + (1-p)*y ≤ C) :
    sSup I*x + (1-sSup I)*y ≤ C := by
  rcases hy.eq_or_lt with he | hlt
  · obtain ⟨p,hp⟩ := hne
    subst y
    linarith [h p hp]
  have pos := sub_pos.mpr hlt
  have hs : sSup I ≤ (C-y)/(x-y) := csSup_le hne (fun p hp =>
    (le_div_iff₀ pos).mpr (by linarith [h p hp]))
  linarith [(le_div_iff₀ pos).mp hs]

private theorem lower_endpoint {x y C : ℝ} (hne : I.Nonempty) (hx : x ≤ y)
    (h : ∀ p ∈ I, p*x + (1-p)*y ≤ C) :
    sInf I*x + (1-sInf I)*y ≤ C := by
  rcases hx.eq_or_lt with he | hlt
  · obtain ⟨p,hp⟩ := hne
    subst y
    linarith [h p hp]
  have pos := sub_pos.mpr hlt
  have hs : (y-C)/(y-x) ≤ sInf I := le_csInf hne (fun p hp =>
    (div_le_iff₀ pos).mpr (by linarith [h p hp]))
  linarith [(div_le_iff₀ pos).mp hs]

private theorem sqrt_gain : 0 < Real.sqrt 2 - 1 := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  nlinarith [Real.sqrt_nonneg 2]

private theorem chord {x y D : ℝ} (hy : 0 ≤ y) (hx : y ≤ x)
    (hd : D^2 ≤ x^2 + y^2) : D ≤ x + (Real.sqrt 2 - 1)*y := by
  have h : 0 ≤ (Real.sqrt 2 - 1)*y := mul_nonneg sqrt_gain.le hy
  have ht := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hb : x^2 + y^2 ≤ (x + (Real.sqrt 2 - 1)*y)^2 := by
    nlinarith only [congrArg (fun t => t*y^2) ht,
      mul_nonneg h (sub_nonneg.mpr hx)]
  nlinarith [hd.trans hb]

theorem sharp_pos (I : Set ℝ) : 0 < sharp I :=
  lt_of_lt_of_le sqrt_gain (le_max_left ..)

/-- The upper bound uses only the endpoints, even when the split set is disconnected. -/
theorem cost_bound (hne : I.Nonempty) (hI : I ⊆ Icc (0:ℝ) 1)
    {x y A B D W : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : x ≤ A) (hb : y ≤ B) (hd : D^2 ≤ x^2 + y^2) (hw : (x+y)/2 ≤ W) :
    D - cost I A B ≤ sharp I * W := by
  have h (p : ℝ) (hp : p ∈ I) : p*x + (1-p)*y ≤ cost I A B := by
    exact (add_le_add (mul_le_mul_of_nonneg_left ha (hI hp).1)
      (mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr (hI hp).2))).trans (split_le hI A B hp)
  have hq : Real.sqrt 2 - 1 ≤ sharp I := le_max_left ..
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hw (sharp_pos I).le)
  rcases le_total y x with he | he
  · have ht : 2*(1-sSup I) ≤ sharp I := (le_max_right ..).trans (le_max_right ..)
    have hu := upper_endpoint hne he h
    linarith only [hu, chord hy he hd, mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr he),
      mul_le_mul_of_nonneg_right hq hy]
  · have ht : 2*sInf I ≤ sharp I := (le_max_left ..).trans (le_max_right ..)
    have hl := lower_endpoint hne he h
    rw [add_comm (x^2)] at hd
    linarith only [hl, chord hx he hd, mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr he),
      mul_le_mul_of_nonneg_right hq hx]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Total length of the two diagonals. -/
def demand (a b c d : E) : ℝ := ‖a-c‖ + ‖b-d‖

/-- Worst normalized wire cost over the permitted split ratios. -/
def wire (I : Set ℝ) (a b c d : E) : ℝ :=
  cost I (‖a-b‖ + ‖c-d‖) (‖b-c‖ + ‖d-a‖)

private theorem four_sq (u v : E) :
    (‖u‖ + ‖v‖)^2 ≤ ‖u-v‖^2 + ‖u+v‖^2 := by
  nlinarith only [parallelogram_law_with_norm ℝ u v, sq_nonneg (‖u‖ - ‖v‖)]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Theorem 4.1, upper bound in every finite-dimensional real inner product space. -/
theorem ratio_le (hne : I.Nonempty) (hI : I ⊆ Icc (0:ℝ) 1)
    (a b c d : E) (hw : 0 < width a b c d) :
    (demand a b c d - wire I a b c d) / width a b c d ≤ sharp I := by
  have hA : ‖(a-c)-(b-d)‖ ≤ ‖a-b‖ + ‖c-d‖ := by
    rw [show (a-c)-(b-d) = (a-b)-(c-d) by abel]
    exact norm_sub_le _ _
  have hB : ‖(a-c)+(b-d)‖ ≤ ‖b-c‖ + ‖d-a‖ := by
    rw [show (a-c)+(b-d) = (b-c)-(d-a) by abel]
    exact norm_sub_le _ _
  exact (div_le_iff₀ hw).mpr (cost_bound hne hI (norm_nonneg _) (norm_nonneg _) hA hB
    (four_sq (a-c) (b-d)) (width_lower a b c d))

private theorem cost_inc (hne : I.Nonempty) (hI : I ⊆ Icc (0:ℝ) 1)
    {x y : ℝ} (hle : y ≤ x) :
    cost I x y = sSup I*x + (1-sSup I)*y := by
  refine le_antisymm (csSup_le (hne.image _) ?_)
    (upper_endpoint hne hle (fun _ hp => split_le hI x y hp))
  rintro _ ⟨t,ht,rfl⟩
  have hs := le_csSup (show BddAbove I from ⟨1,fun _ h => (hI h).2⟩) ht
  linarith only [mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hle)]

private theorem cost_dec (hne : I.Nonempty) (hI : I ⊆ Icc (0:ℝ) 1)
    {x y : ℝ} (hle : x ≤ y) :
    cost I x y = sInf I*x + (1-sInf I)*y := by
  refine le_antisymm (csSup_le (hne.image _) ?_)
    (lower_endpoint hne hle (fun _ hp => split_le hI x y hp))
  rintro _ ⟨t,ht,rfl⟩
  have hs := csInf_le (show BddBelow I from ⟨0,fun _ h => (hI h).1⟩) ht
  linarith only [mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hle)]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem double_norm (a : E) : ‖a+a‖ = 2*‖a‖ := by
  rw [← two_smul ℝ a, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 2)]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem demand_symm (a b : E) :
    demand a b (-a) (-b) = 2*‖a‖ + 2*‖b‖ := by
  simp only [demand,sub_neg_eq_add,double_norm]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [InnerProductSpace ℝ E] in
private theorem wire_symm (I : Set ℝ) (a b : E) :
    wire I a b (-a) (-b) = cost I (2*‖a-b‖) (2*‖a+b‖) := by
  have h : -a - -b = -(a-b) := by abel
  have k : -b - a = -(a+b) := by abel
  rw [wire,h,k,sub_neg_eq_add,norm_neg,norm_neg,add_comm b a,← two_mul,← two_mul]

/-- A concurrent realization with both diagonals passing through the origin. -/
def realizes (I : Set ℝ) (r : ℝ) : Prop :=
  ∃ a b c d : EuclideanSpace ℝ (Fin 2),
    0 < width a b c d ∧ (0 : EuclideanSpace ℝ (Fin 2)) ∈ segment ℝ a c ∩ segment ℝ b d ∧
    (demand a b c d - wire I a b c d) / width a b c d = r

private theorem central {r : ℝ} (a b : EuclideanSpace ℝ (Fin 2))
    (hw : 0 < ‖a-b‖ + ‖a+b‖)
    (he : (2*‖a‖ + 2*‖b‖ - cost I (2*‖a-b‖) (2*‖a+b‖)) / (‖a-b‖ + ‖a+b‖) = r) :
    realizes I r := by
  have hm (x : EuclideanSpace ℝ (Fin 2)) : (0 : EuclideanSpace ℝ (Fin 2)) ∈ segment ℝ x (-x) :=
    ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,by simp⟩
  refine ⟨a,b,-a,-b,?_,⟨hm a,hm b⟩,?_⟩
  · rwa [width_symmetric]
  · rwa [width_symmetric,wire_symm,demand_symm]

private def axis (i : Fin 2) := EuclideanSpace.single i (1:ℝ)

private theorem axis_norm (i : Fin 2) : ‖axis i‖ = 1 := by
  have hs : ‖axis i‖^2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    simp [axis]
  nlinarith [norm_nonneg (axis i)]

private theorem axis_inner : ⟪axis 0, axis 1⟫ = 0 := by
  simp [axis,EuclideanSpace.inner_single_left]

/-- Parallel equal diagonals attain the candidate from the lower split endpoint. -/
theorem first_line (hne : I.Nonempty) (hI : I ⊆ Icc (0:ℝ) 1) :
    realizes I (2*sInf I) := by
  apply central (axis 0) (axis 0)
  · simp [double_norm,axis_norm]
  · rw [sub_self,norm_zero,double_norm,axis_norm,
      cost_dec hne hI (by norm_num)]
    ring

/-- Reversing one diagonal attains the candidate from the upper split endpoint. -/
theorem second_line (hne : I.Nonempty) (hI : I ⊆ Icc (0:ℝ) 1) :
    realizes I (2*(1-sSup I)) := by
  apply central (axis 0) (-axis 0)
  · simp [double_norm,axis_norm]
  · rw [sub_neg_eq_add,add_neg_cancel,norm_zero,double_norm,norm_neg,axis_norm,
      cost_inc hne hI (by norm_num)]
    ring

/-- Perpendicular unit radii give the square, regardless of the available splits. -/
theorem square (hne : I.Nonempty) (hI : I ⊆ Icc (0:ℝ) 1) :
    realizes I (Real.sqrt 2 - 1) := by
  have hp : ‖axis 0 + axis 1‖ = Real.sqrt 2 := by
    rw [← Real.sqrt_sq (norm_nonneg _),norm_add_sq_real,axis_norm,axis_norm,axis_inner]
    norm_num
  have hm : ‖axis 0 - axis 1‖ = Real.sqrt 2 := by
    rw [← Real.sqrt_sq (norm_nonneg _),norm_sub_sq_real,axis_norm,axis_norm,axis_inner]
    norm_num
  apply central (axis 0) (axis 1)
  · rw [hp,hm]
    positivity
  · rw [hp,hm,axis_norm,axis_norm,cost_inc hne hI le_rfl,div_eq_iff (by positivity)]
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

/-- Theorem 4.1. One of the three planar configurations with concurrent diagonals
matches the upper bound for every admissible Euclidean placement. -/
theorem sharp_geometry (hne : I.Nonempty) (hI : I ⊆ Icc (0:ℝ) 1) :
    realizes I (sharp I) ∧ ∀ a b c d : E, 0 < width a b c d →
      (demand a b c d - wire I a b c d) / width a b c d ≤ sharp I := by
  refine ⟨?_, ratio_le hne hI⟩
  have hmax {x y : ℝ} (hx : realizes I x) (hy : realizes I y) : realizes I (max x y) := by
    rcases le_total x y with h|h
    · rwa [max_eq_right h]
    · rwa [max_eq_left h]
  exact hmax (square hne hI) (hmax (first_line hne hI) (second_line hne hI))


end CycleComparison.Optimum
end
