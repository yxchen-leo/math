module

public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Abel
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Normed.Operator.Basic

@[expose] public section

/-!
# Sampling and interpolation at dyadic nodes

The nodes tend to the left endpoint. The interpolating slope is continuous
there since the prescribed sequence tends to zero. Away from zero it is
locally Lipschitz. Subtracting the endpoint in the sampling map gives a
bounded linear retraction with norm at most two.
-/

open Filter Topology Set
open scoped ZeroAtInfty
noncomputable section
namespace Rough

abbrev SegmentSlope := C(↥(Icc (0:ℝ) 1), ℝ)

namespace Interpolate

abbrev I01 := ↥(Icc (0:ℝ) 1)

abbrev NullSpace := ℕ →C₀ ℝ

def knot (n : ℕ) : ℝ := (1/2:ℝ)^(n+1)

def node (n : ℕ) : I01 :=
  ⟨knot n, (by unfold knot; positivity), pow_le_one₀ (by norm_num) (by norm_num)⟩

def origin : I01 := ⟨0,le_rfl,zero_le_one⟩

def tent (n : ℕ) (x : ℝ) : ℝ := max (1 - |x - knot n| * 4 / knot n) 0

def slot (x : ℝ) : ℕ := by
  classical
  exact if h : ∃ n, tent n x ≠ 0 then h.choose else 0

def interpolate (a : NullSpace) (x : ℝ) : ℝ :=
  a (slot x) * tent (slot x) x

theorem coeff_le (a : NullSpace) (n : ℕ) : |a n| ≤ ‖a‖ :=
  (Real.norm_eq_abs _).ge.trans (a.toBCF.norm_coe_le_norm n)

theorem coeff_limit (a : NullSpace) : Tendsto a atTop (𝓝 0) :=
  cocompact_eq_atTop (α := ℕ) ▸ zero_at_infty a

def coordinate (n : ℕ) : NullSpace →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun a : NullSpace => a n
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } 1
    (fun a => (Real.norm_eq_abs _).le.trans ((coeff_le a n).trans_eq (one_mul _).symm))

theorem coordinates_separate (a : NullSpace) (ha : a ≠ 0) : ∃ i, coordinate i a ≠ 0 := by
  by_contra! h
  exact ha (ZeroAtInftyContinuousMap.ext fun n => h n)

theorem knot_pos (n : ℕ) : 0 < knot n := pow_pos (by norm_num) _

theorem knot_anti : Antitone knot :=
  fun _ _ h => pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_le_succ h)

theorem knot_limit : Tendsto knot atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (1/2:ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  exact h.comp (tendsto_add_atTop_nat 1)

theorem knot_gap {m n : ℕ} (h : m < n) : knot n ≤ knot m / 2 := by
  apply (knot_anti (Nat.succ_le_of_lt h)).trans
  unfold knot
  rw [pow_succ _ (m+1)]
  exact le_of_eq (by ring)

theorem tent_bounds (n : ℕ) (x : ℝ) : 0 ≤ tent n x ∧ tent n x ≤ 1 := by
  have h := knot_pos n
  exact ⟨le_max_right _ _,max_le (sub_le_self _ (by positivity)) zero_le_one⟩

theorem tent_support {n : ℕ} {x : ℝ} (h : tent n x ≠ 0) :
    3 * knot n < 4*x ∧ 4*x < 5 * knot n := by
  have h1 : 0 < 1 - |x - knot n| * 4 / knot n := lt_of_not_ge (fun h' => h (max_eq_right h'))
  have h2 := (div_lt_iff₀ (knot_pos n)).mp (sub_pos.mp h1)
  constructor <;> linarith [le_abs_self (x-knot n),neg_le_abs (x-knot n)]

theorem slot_spec {x : ℝ} {m : ℕ} (h : tent m x ≠ 0) : slot x = m := by
  have a : ∃ n, tent n x ≠ 0 := ⟨m,h⟩
  have b : tent (slot x) x ≠ 0 := by
    unfold slot
    split
    · exact a.choose_spec
    · contradiction
  rcases lt_trichotomy (slot x) m with D|D|D
  · linarith [tent_support b,tent_support h,knot_gap D,knot_pos m]
  · exact D
  · linarith [tent_support b,tent_support h,knot_gap D,knot_pos m]

theorem interpolate_knot (a : NullSpace) (n : ℕ) : interpolate a (knot n) = a n := by
  have h : tent n (knot n) = 1 := by simp [tent]
  unfold interpolate
  rw [slot_spec (h.symm ▸ one_ne_zero : tent n (knot n) ≠ 0),h,mul_one]

theorem interpolate_zero (a : NullSpace) : interpolate a 0 = 0 := by
  have h : tent (slot 0) 0 = 0 := by by_contra w; linarith [tent_support w,knot_pos (slot 0)]
  unfold interpolate
  rw [h,mul_zero]

theorem interpolate_bound (a : NullSpace) (x : ℝ) : |interpolate a x| ≤ |a (slot x)| := by
  unfold interpolate
  rw [abs_mul,abs_of_nonneg (tent_bounds _ _).1]
  exact mul_le_of_le_one_right (abs_nonneg _) (tent_bounds _ _).2

theorem tent_lip (n : ℕ) (x y : ℝ) :
    |tent n x - tent n y| ≤ |x-y| * 4 / knot n := by
  refine (abs_max_sub_max_le_abs _ _ 0).trans ?_
  rw [sub_sub_sub_cancel_left,← sub_div,← sub_mul,abs_div,abs_mul,abs_of_pos (knot_pos n),abs_of_pos (by norm_num : (0:ℝ) < 4)]
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by norm_num)) (knot_pos _).le
  simpa only [sub_sub_sub_cancel_right,abs_sub_comm y x] using abs_abs_sub_abs_le_abs_sub (y-knot n) (x-knot n)

/-! ## Local Lipschitz estimates -/

theorem active_bound (a : NullSpace) {p x : ℝ} (hp : 0 < p) (hx : p/2 ≤ x)
    (m : ℕ) (hm : tent m x ≠ 0) (y : ℝ) :
    |a m * tent m x - a m * tent m y| ≤ (‖a‖ * (12/p)) * |x-y| := by
  have hg : p ≤ 3 * knot m := by linarith [tent_support hm,knot_pos m]
  rw [← mul_sub,abs_mul,mul_assoc]
  refine mul_le_mul (coeff_le _ _) ((tent_lip m x y).trans ?_) (abs_nonneg _) (norm_nonneg _)
  rw [div_mul_eq_mul_div,div_le_div_iff₀ (knot_pos m) hp]
  nlinarith only [mul_le_mul_of_nonneg_right hg (abs_nonneg (x-y))]

theorem single_bound (a : NullSpace) {p x y : ℝ} (hp : 0 < p) (hx : p/2 ≤ x)
    (m : ℕ) (hm : slot x = m) (H : tent m y = 0) :
    |interpolate a x| ≤ (‖a‖ * (12/p)) * |x-y| := by
  unfold interpolate
  rw [hm]
  by_cases h : tent m x = 0
  · rw [h,mul_zero,abs_zero]; positivity
  simpa only [H,mul_zero,sub_zero] using active_bound a hp hx m h y

theorem interpolate_lip (a : NullSpace) {p x y : ℝ}
    (hp : 0 < p) (hx : p/2 ≤ x) (hy : p/2 ≤ y) :
    |interpolate a x - interpolate a y| ≤ (2 * (‖a‖ * (12/p))) * |x-y| := by
  let M := (‖a‖ * (12/p)) * |x-y|
  have hM : 0 ≤ M := by unfold M; positivity
  rw [mul_assoc,two_mul]
  by_cases h : slot x = slot y ∧ tent (slot x) x ≠ 0
  · unfold interpolate
    rw [← h.1]
    exact (active_bound a hp hx _ h.2 y).trans (le_add_of_nonneg_right hM)
  by_cases D : slot x = slot y
  · have H : tent (slot x) x = 0 := by by_contra h'; exact h ⟨D,h'⟩
    have F := single_bound a hp hy (slot x) D.symm H
    rw [abs_sub_comm y x] at F
    have G : interpolate a x = 0 := by unfold interpolate; rw [H,mul_zero]
    rw [G,zero_sub,abs_neg]
    exact F.trans (le_add_of_nonneg_right hM)
  have ex : tent (slot y) x = 0 := by by_contra e; exact D (slot_spec e)
  have ey : tent (slot x) y = 0 := by by_contra e; exact D (slot_spec e).symm
  have B := single_bound a hp hy _ rfl ex
  rw [abs_sub_comm y x] at B
  exact (abs_sub _ _).trans (add_le_add (single_bound a hp hx _ rfl ey) B)

theorem continuous_interpolate (a : NullSpace) :
    Continuous (fun x : I01 => interpolate a x) := by
  rw [Metric.continuous_iff]
  intro p ε hε
  rcases eq_or_lt_of_le p.property.1 with hp|hp
  · obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp (coeff_limit a) ε hε
    refine ⟨knot N / 2,half_pos (knot_pos _),?_⟩
    intro y hy
    rw [Subtype.dist_eq,Real.dist_eq,← hp,sub_zero] at hy
    rw [Real.dist_eq,← hp,interpolate_zero,sub_zero]
    by_cases h : tent (slot y) y = 0
    · simpa only [interpolate,h,mul_zero,abs_zero] using hε
    have H : N ≤ slot y := by
      by_contra! e
      linarith [(tent_support h).1,knot_anti e.le,le_abs_self (y:ℝ),knot_pos N]
    have F := hN (slot y) H
    rw [Real.dist_eq,sub_zero] at F
    exact (interpolate_bound a y).trans_lt F
  let C := 2 * (‖a‖ * (12/(p:ℝ)))
  have hC : 0 < C+1 := by unfold C; positivity
  refine ⟨min ((p:ℝ)/2) (ε/(C+1)),lt_min (half_pos hp) (div_pos hε hC),?_⟩
  intro y hy
  rw [Subtype.dist_eq,Real.dist_eq,lt_min_iff] at hy
  have H : (p:ℝ)/2 ≤ y := by linarith [(abs_lt.mp hy.1).1]
  rw [Real.dist_eq]
  apply (interpolate_lip a hp H (half_le_self hp.le)).trans_lt
  change C * |(y:ℝ) - p| < ε
  linarith [(lt_div_iff₀ hC).mp hy.2,abs_nonneg ((y:ℝ) - p)]

def extend : NullSpace →L[ℝ] SegmentSlope := by
  refine LinearMap.mkContinuous
    { toFun := fun a => (⟨fun x => interpolate a x,continuous_interpolate a⟩ : SegmentSlope)
      map_add' := ?_
      map_smul' := ?_ } 1 ?_
  · intro a b
    ext x
    exact add_mul (a (slot x)) (b (slot x)) (tent (slot x) x)
  · intro c a
    ext x
    exact mul_assoc c (a (slot x)) (tent (slot x) x)
  intro a
  rw [one_mul]
  refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun x => ?_
  rw [Real.norm_eq_abs]
  exact (interpolate_bound a x).trans (coeff_le a _)

/-! ## Sampling and a bounded linear extension -/

theorem nodes_limit : Tendsto node atTop (𝓝 origin) := by
  apply tendsto_subtype_rng.mpr
  exact knot_limit

def sample (v : SegmentSlope) : NullSpace := by
  refine ⟨⟨fun n => v (node n) - v origin,continuous_of_discreteTopology⟩,?_⟩
  rw [cocompact_eq_atTop]
  simpa using (v.continuous.tendsto origin |>.comp nodes_limit).sub_const (v origin)

theorem sample_bound (v : SegmentSlope) : ‖sample v‖ ≤ 2 * ‖v‖ := by
  change ‖(sample v).toBCF‖ ≤ 2 * ‖v‖
  refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun n => ?_
  change ‖v (node n)-v origin‖ ≤ _
  rw [two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (v.norm_coe_le_norm _) (v.norm_coe_le_norm _))

def sampling : SegmentSlope →L[ℝ] NullSpace := by
  refine LinearMap.mkContinuous { toFun := sample, map_add' := ?_, map_smul' := ?_ }
    2 sample_bound
  · intro f g
    refine ZeroAtInftyContinuousMap.ext fun n => ?_
    change f (node n) + g (node n) - (f origin + g origin) =
      f (node n) - f origin + (g (node n) - g origin)
    abel
  intro c f
  exact ZeroAtInftyContinuousMap.ext fun n => (mul_sub c (f (node n)) (f origin)).symm

theorem sampling_extend (a : NullSpace) : sampling (extend a) = a := by
  refine ZeroAtInftyContinuousMap.ext fun n => ?_
  change interpolate a (knot n) - interpolate a 0 = a n
  rw [interpolate_knot,interpolate_zero,sub_zero]

theorem extend_bound (a : NullSpace) : ‖extend a‖ ≤ ‖a‖ := by
  refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun x => ?_
  rw [Real.norm_eq_abs]
  exact (interpolate_bound a x).trans (coeff_le a _)

/-! ## Projection onto the image of a section -/

theorem lower_bound {v : SegmentSlope} {a : NullSpace} (h : ∀ n, v (node n) = a n) :
    ‖a‖ ≤ ‖v‖ := by
  change ‖a.toBCF‖ ≤ ‖v‖
  refine (BoundedContinuousFunction.norm_le (norm_nonneg v)).mpr fun n => ?_
  change ‖a n‖ ≤ ‖v‖
  rw [← h]
  exact v.norm_coe_le_norm _

theorem sampling_bound : ‖sampling‖ ≤ 2 := by
  apply sampling.opNorm_le_bound (by norm_num)
  exact sample_bound

def retract (T : NullSpace →L[ℝ] SegmentSlope) : SegmentSlope →L[ℝ] SegmentSlope :=
  T.comp sampling

theorem projection {T : NullSpace →L[ℝ] SegmentSlope}
    (h : Function.LeftInverse sampling T) :
    IsClosedEmbedding T ∧ IsClosed (range T) ∧
    range (retract T) = range T ∧
    (∀ v, retract T (retract T v) = retract T v) ∧
    ‖retract T‖ ≤ 2 * ‖T‖ := by
  have hT := h.isClosedEmbedding sampling.continuous T.continuous
  refine ⟨hT,hT.isClosed_range,?_,?_,?_⟩
  · apply Subset.antisymm
    · rintro _ ⟨v,rfl⟩
      exact ⟨sampling v,rfl⟩
    · rintro _ ⟨a,rfl⟩
      exact ⟨T a,congrArg T (h a)⟩
  · exact fun v => congrArg T (h (sampling v))
  rw [mul_comm 2]
  exact (T.opNorm_comp_le sampling).trans (mul_le_mul_of_nonneg_left sampling_bound (norm_nonneg _))

/-! ## Interpolation of arbitrary convergent data -/

def data (a : ℕ → ℝ) (b : ℝ) (h : Tendsto a atTop (𝓝 b)) : NullSpace := by
  refine ⟨⟨fun n => a n - b,continuous_of_discreteTopology⟩,?_⟩
  rw [cocompact_eq_atTop]
  simpa using h.sub_const b

def bridge (a : ℕ → ℝ) (b : ℝ) (h : Tendsto a atTop (𝓝 b)) : SegmentSlope :=
  extend (data a b h) + ContinuousMap.const I01 b

theorem bridge_values {a : ℕ → ℝ} {b : ℝ} (h : Tendsto a atTop (𝓝 b)) :
    bridge a b h origin = b ∧ ∀ n, bridge a b h (node n) = a n := by
  constructor
  · change interpolate (data a b h) 0 + b = b; rw [interpolate_zero,zero_add]
  intro n
  change interpolate (data a b h) (knot n) + b = a n
  rw [interpolate_knot]
  exact sub_add_cancel _ _

theorem bridge_norm {a : ℕ → ℝ} {b M : ℝ} (h : Tendsto a atTop (𝓝 b))
    (hM : ∀ n, |a n| ≤ M) : ‖bridge a b h‖ ≤ M := by
  have hb : |b| ≤ M := le_of_tendsto h.abs (Eventually.of_forall hM)
  refine (ContinuousMap.norm_le _ ((abs_nonneg _).trans hb)).mpr fun x => ?_
  rw [Real.norm_eq_abs]
  let j := slot x
  let t := tent j x
  have ht : 0 ≤ t ∧ t ≤ 1 := tent_bounds _ _
  change |(a j - b)*t + b| ≤ M
  rw [show (a j - b)*t + b = a j*t + b*(1-t) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg ht.1,abs_of_nonneg (sub_nonneg.mpr ht.2)]
  linarith only [mul_le_mul_of_nonneg_right (hM j) ht.1,mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr ht.2)]

end Interpolate
end Rough
end
