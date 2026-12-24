module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Analysis.DyadicSeries.ProfileSpec
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Power moments on a dyadic grid

We bound every finite subsum by disjoint intervals in the positive
half-line. This proves summability as well as the full estimate (3.1),
without an interchange of an unproved series and an integral.
-/

@[expose] public section
noncomputable section
open Real Filter Finset Topology MeasureTheory
namespace MO94143.Dyadic.Correction

variable {x y : ℝ} {s k : ℕ}

def band (x : ℝ) (j : ℤ) : Set ℝ :=
  Set.Ioc (grid x j/2) (grid x j)

def momentCap (p : ℕ) : ℝ := 2^(p+1)*p.factorial

theorem grid_pos (hx : 0 < x) (j : ℤ) : 0 < grid x j := by
  unfold grid
  positivity

theorem grid_up (x : ℝ) (k : ℕ) : grid x k = 2^k*x := by
  simp [grid]

theorem grid_down (x : ℝ) (k : ℕ) : grid x (-(k:ℤ)-1) = x/2^(k+1) := by
  rw [grid,show -(k:ℤ)-1 = -((k:ℤ)+1) by omega,zpow_neg,← Int.natCast_succ,zpow_natCast,inv_mul_eq_div]

theorem grid_step (x : ℝ) (j : ℤ) : grid x (j+1) = 2*grid x j := by
  rw [grid,grid,zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),zpow_one]
  ring

theorem band_disjoint (hx : 0 < x) {i j : ℤ} (h : i < j) :
    Disjoint (band x i) (band x j) := by
  have e : grid x (i+1) ≤ grid x j :=
    mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (by omega : i+1 ≤ j)) hx.le
  rw [grid_step] at e
  exact Set.disjoint_left.mpr fun _ ha hb => not_lt_of_ge
    (ha.2.trans (by linarith only [e] : grid x i ≤ grid x j / 2)) hb.1

def kernel (p : ℕ) (t : ℝ) := exp (-t)*t^p

theorem kernel_integral (p : ℕ) : IntegrableOn (kernel p) (Set.Ioi 0) ∧
    (∫ t in Set.Ioi 0, kernel p t) = p.factorial := by
  have hp : 0 < (p:ℝ)+1 := by positivity
  have h := Real.GammaIntegral_convergent hp
  have e := (Real.Gamma_eq_integral hp).symm.trans (Real.Gamma_nat_eq_factorial p)
  simp only [add_sub_cancel_right,Real.rpow_natCast] at h e
  exact ⟨h,e⟩

theorem band_lower (p : ℕ) (hy : 0 < y) :
    moment (p+1) y ≤ (2:ℝ)^(p+1) * ∫ t in Set.Ioc (y/2) y, kernel p t := by
  have hi : y/2 ≤ y := by linarith
  have hh : Continuous (kernel p) := by
    unfold kernel
    exact (continuous_exp.comp continuous_id.neg).mul (continuous_id.pow p)
  have ht : (∫ _ : ℝ in y/2..y, exp (-y)*(y/2)^p) ≤
      ∫ t in y/2..y, kernel p t := by
    refine intervalIntegral.integral_mono_on hi intervalIntegrable_const
      (hh.intervalIntegrable _ _) ?_
    intro t h
    exact mul_le_mul (exp_le_exp.mpr (neg_le_neg h.2))
      (pow_le_pow_left₀ (by positivity) h.1 p) (by positivity) (exp_pos _).le
  rw [intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_of_le hi] at ht
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (2:ℝ)^(p+1)))
  rw [moment,pow_succ,pow_succ,div_pow]
  field_simp
  ring

theorem moment_finite (hx : 0 < x) (p : ℕ) (u : Finset ℤ) :
    ∑ j ∈ u, moment (p+1) (grid x j) ≤ momentCap p := by
  obtain ⟨hint,he⟩ := kernel_integral p
  have hb (j : ℤ) : band x j ⊆ Set.Ioi 0 := fun _ hh =>
    lt_trans (half_pos (grid_pos hx j)) hh.1
  have hu : (⋃ j ∈ u, band x j) ⊆ Set.Ioi 0 := Set.iUnion₂_subset fun j _ => hb j
  have hu' : Set.Pairwise (↑u : Set ℤ) (Function.onFun Disjoint (band x)) := by
    intro i _ j _ hij
    rcases lt_or_gt_of_ne hij with h|h
    · exact band_disjoint hx h
    · exact (band_disjoint hx h).symm
  have hz : 0 ≤ᵐ[volume.restrict (Set.Ioi 0)] kernel p := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0:ℝ)))] with t ht
    exact mul_nonneg (exp_pos _).le (pow_nonneg (le_of_lt ht) _)
  calc
    _ ≤ ∑ j ∈ u, (2:ℝ)^(p+1) * ∫ t in band x j, kernel p t :=
      sum_le_sum fun j _ => band_lower p (grid_pos hx j)
    _ = 2^(p+1) * ∫ t in ⋃ j ∈ u, band x j, kernel p t := by
      rw [← mul_sum,integral_biUnion_finset (s := band x) u (fun _ _ => measurableSet_Ioc)
        hu' (fun j _ => hint.mono_set (hb j))]
    _ ≤ momentCap p := by
      rw [momentCap,← he]
      exact mul_le_mul_of_nonneg_left (setIntegral_mono_set hint hz
        (Eventually.of_forall fun _ ht => hu ht)) (by positivity)

theorem moment_grid (hx : 0 < x) (p : ℕ) :
    Summable (fun j : ℤ => moment (p+1) (grid x j)) ∧
      (∑' j : ℤ, moment (p+1) (grid x j)) ≤ 2^(p+1)*(p.factorial:ℝ) := by
  have hn : 0 ≤ (fun j : ℤ => moment (p+1) (grid x j)) := fun i =>
    mul_nonneg (pow_nonneg (grid_pos hx i).le _) (exp_pos _).le
  exact ⟨summable_of_sum_le hn (moment_finite hx p),Real.tsum_le_of_sum_le hn (moment_finite hx p)⟩

theorem grow_pos (hx : 0 < x) (k : ℕ) : 0 < grow x k := by
  unfold grow
  positivity

theorem shrink_pos (hx : 0 < x) (k : ℕ) : 0 < shrink x k := by
  unfold shrink
  positivity

theorem moment_pos (hy : 0 < y) (p : ℕ) : 0 < moment p y :=
  mul_pos (pow_pos hy _) (exp_pos _)

theorem moment_along (hx : 0 < x) (p : ℕ) {z : ℕ → ℝ} (t : ℕ → ℤ)
    (ht : Function.Injective t) (hz : ∀ k, grid x (t k) = z k) :
    Summable (fun k => moment (p+1) (z k)) ∧
      (∑' k, moment (p+1) (z k)) ≤ momentCap p := by
  have hn : 0 ≤ (fun k : ℕ => moment (p+1) (z k)) := fun i =>
    (moment_pos ((grid_pos hx (t i)).trans_eq (hz i)) _).le
  have h (u : Finset ℕ) : ∑ i ∈ u, moment (p+1) (z i) ≤ momentCap p := by
    have h' := moment_finite hx p (u.image t)
    rw [sum_image ht.injOn] at h'
    simpa only [hz] using h'
  exact ⟨summable_of_sum_le hn h,Real.tsum_le_of_sum_le hn h⟩

theorem moment_grow (hx : 0 < x) (p : ℕ) :
    Summable (fun k => moment (p+1) (grow x k)) ∧
      (∑' k, moment (p+1) (grow x k)) ≤ momentCap p :=
  moment_along hx p Int.ofNat Nat.cast_injective (grid_up x)

theorem moment_shrink (hx : 0 < x) (p : ℕ) :
    Summable (fun k => moment (p+1) (shrink x k)) ∧
      (∑' k, moment (p+1) (shrink x k)) ≤ momentCap p :=
  moment_along hx p (fun k => -(k:ℤ)-1) (by intro i j h; dsimp at h; omega) (grid_down x)

/-- Split the bilateral sum with y_j = x 2^(-j) at j = 0. -/
theorem split_grid {f : ℝ → ℝ} (x : ℝ)
    (hu : Summable fun i => f (grow x i)) (hl : Summable fun i => f (shrink x i)) :
    Summable (fun j : ℤ => f (x * 2^(-j))) ∧
      (∑' j : ℤ, f (x * 2^(-j))) = (∑' i, f (grow x i)) + (∑' i, f (shrink x i)) := by
  have hu' (i : ℕ) : grid x i = grow x i := grid_up x i
  have he' (i : ℕ) : grid x (-(i+1)) = shrink x i := by
    rw [neg_add,← sub_eq_add_neg]
    exact grid_down _ _
  have hg : Summable fun i : ℕ => f (grid x i) := by simpa only [hu'] using hu
  have hh : Summable fun i : ℕ => f (grid x (-(i+1))) := by
    simpa only [he'] using hl
  have ht : Summable (fun j : ℤ => f (grid x j)) := Summable.of_nat_of_neg_add_one (f := fun j => f (grid x j)) hg hh
  have he := (Equiv.neg ℤ).tsum_eq (fun j => f (grid x j))
  have hneg := ht.comp_injective (Equiv.neg ℤ).injective
  have h (j : ℤ) : f (grid x ((Equiv.neg ℤ) j)) = f (x * 2^(-j)) := by
    change f (2^(-j)*x) = _
    rw [mul_comm]
  refine ⟨hneg.congr h,?_⟩
  rw [← tsum_congr h,he,tsum_of_nat_of_neg_add_one (f := fun j => f (grid x j)) hg hh]
  simp only [he',hu']

end MO94143.Dyadic.Correction
