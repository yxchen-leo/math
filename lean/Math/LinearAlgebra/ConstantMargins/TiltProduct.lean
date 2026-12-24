module

public import Math.LinearAlgebra.ConstantMargins.TiltPlane

/-!
# A sharp product inequality with one upper bound

If the total numbers of successes and failures are d times (m,r),
and no group contains more than m successes, the product of its
binomial coefficients is at most choose(m+r,m)^d. Equality permits
only empty groups and copies of the full pair.
-/

@[expose] public section
noncomputable section
namespace Margin.Tilt
open Finset Real
set_option autoImplicit false

variable {m n r x y : ℕ} {q : ℝ}


variable {I : Type*} {u : Finset I} {a b : I → ℕ} {d : ℕ}

theorem log_difference (hm : 0 < m) (ha : ∑ i ∈ u, a i = d*m)
    (hb : ∑ i ∈ u, b i = d*r) :
    log (((m+r).choose m ^ d : ℕ) : ℝ) -
      log (((∏ i ∈ u, (a i + b i).choose (a i)) : ℕ) : ℝ) =
      ∑ i ∈ u, slack m r (a i) (b i) := by
  have h₁ : ∑ i ∈ u, (a i:ℝ) = (d:ℝ)*m := by exact_mod_cast ha
  have h₂ : ∑ i ∈ u, (b i:ℝ) = (d:ℝ)*r := by exact_mod_cast hb
  have hp (i : I) (_hi : i ∈ u) : (((a i + b i).choose (a i) : ℕ) : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Nat.choose_pos (by omega))).ne'
  rw [Nat.cast_pow,Real.log_pow,Nat.cast_prod,Real.log_prod hp]
  simp only [slack,value,sum_sub_distrib,sum_add_distrib,← sum_mul,h₁,h₂]
  have h : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  field_simp
  ring

/-- The number of groups, and their individual failure counts, are unrestricted. -/
theorem product_ceiling (hm : 0 < m) (hr : 0 < r) (ha : ∑ i ∈ u, a i = d*m)
    (hb : ∑ i ∈ u, b i = d*r) (bound : ∀ i ∈ u, a i ≤ m) :
    (∏ i ∈ u, (a i + b i).choose (a i)) ≤ (m+r).choose m ^ d ∧
    ((∏ i ∈ u, (a i + b i).choose (a i)) = (m+r).choose m ^ d ↔
      ∀ i ∈ u, a i = 0 ∧ b i = 0 ∨ a i = m ∧ b i = r) := by
  let p := ∏ i ∈ u, (a i + b i).choose (a i)
  let c := (m+r).choose m ^ d
  have hp : 0 < (p:ℝ) := Nat.cast_pos.mpr
    (prod_pos fun i _ => Nat.choose_pos (by omega))
  have hc : 0 < (c:ℝ) := Nat.cast_pos.mpr (pow_pos (Nat.choose_pos (by omega)) _)
  have hd : log (c:ℝ) - log (p:ℝ) = ∑ i ∈ u, slack m r (a i) (b i) :=
    log_difference hm ha hb
  have hs (i : I) (hi : i ∈ u) := slack_plane hm hr (bound i hi) (b i)
  have hu : log (p:ℝ) ≤ log (c:ℝ) :=
    sub_nonneg.mp (hd.symm ▸ sum_nonneg (fun i hi => (hs i hi).1))
  refine ⟨Nat.cast_le.mp ((Real.log_le_log_iff hp hc).mp hu),?_⟩
  have he : p = c ↔ ∑ i ∈ u, slack m r (a i) (b i) = 0 := by
    rw [← hd,sub_eq_zero]
    exact ⟨fun h => by rw [h],fun h =>
      Nat.cast_injective (R := ℝ) (Real.log_injOn_pos hp hc h.symm)⟩
  rw [show (∏ i ∈ u, (a i+b i).choose (a i)) = (m+r).choose m ^ d ↔ _ from he,
    sum_eq_zero_iff_of_nonneg (fun i hi => (hs i hi).1)]
  exact forall_congr' fun i => forall_congr' fun hi => (hs i hi).2

end Margin.Tilt
