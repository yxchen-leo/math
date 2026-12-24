module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Geometry.RecordTriangles.WeightMain
public import Mathlib.NumberTheory.LSeries.Dirichlet
public import Mathlib.NumberTheory.ZetaValues

/-!
# Truncating the reciprocal zeta series

The value at zero is zero. This lets us use partial sums over
`range (l+1)` and over the closed interval from one to `l`.
-/

@[expose] public section
namespace LatticeTriangles.Primitive

open ArithmeticFunction Finset Real Filter
open scoped ArithmeticFunction.Moebius
open Weight

set_option autoImplicit false

theorem inv_zeta_sum : HasSum (fun i : ℕ => (μ i:ℝ) / (i:ℝ)^2) (1 / zetaTwo) := by
  have hz : LSeries 1 2 = (zetaTwo : ℂ) := by
    change (∑' i : ℕ, LSeries.term 1 2 i) = _
    rw [show zetaTwo = _ from hasSum_zeta_two.tsum_eq.symm, Complex.ofReal_tsum]
    apply tsum_congr
    intro i
    by_cases hi : i = 0
    · simp [hi]
    simp [hi]
  have hp : 1 < (2:ℂ).re := by norm_num
  have he := LSeries_one_mul_Lseries_moebius hp
  rw [hz,mul_comm] at he
  have hz' : (zetaTwo:ℂ) ≠ 0 := by exact_mod_cast zeta_bounds.1.ne'
  have hv : LSeries (fun i => (μ i:ℂ)) 2 = ↑(1 / zetaTwo) := by
    rw [Complex.ofReal_div,Complex.ofReal_one,eq_div_iff hz']
    exact he
  rw [← Complex.hasSum_ofReal,← hv]
  have hs := (LSeriesSummable_moebius_iff.mpr hp).hasSum
  apply hs.congr
  intro t
  apply sum_congr rfl
  intro i _
  by_cases hi : i = 0
  · simp [hi]
  simp [hi]

theorem mu_le (i : ℕ) : |(μ i:ℝ)| ≤ 1 := by
  exact_mod_cast (abs_moebius_le_one (n := i))

theorem summand_le {i : ℕ} (hi : 0 < i) :
    |(μ (i+1):ℝ) / ((i:ℝ)+1)^2| ≤ 1/(i:ℝ) - 1/((i:ℝ)+1) := by
  rw [abs_div,abs_of_pos (by positivity : 0 < ((i:ℝ)+1)^2)]
  refine le_trans (div_le_div_of_nonneg_right (mu_le _) (by positivity)) ?_
  field_simp
  linarith

theorem zeta_tail {l : ℕ} (hl : 0 < l) :
    |(∑ i ∈ Icc 1 l, (μ i:ℝ) / (i:ℝ)^2) - 1 / zetaTwo| ≤ 1/(l:ℝ) := by
  let f := fun i : ℕ => (μ i:ℝ) / (i:ℝ)^2
  have hfin : ∀ m, l ≤ m →
      |(∑ i ∈ Icc 1 l, f i) - (∑ i ∈ Icc 1 m, f i)| ≤ 1/(l:ℝ) - 1/(m:ℝ) := by
    intro m hm
    induction m,hm using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      rw [sum_Icc_succ_top (by omega : 1 ≤ m+1),← sub_sub,Nat.cast_add,Nat.cast_one]
      have h : |f (m+1)| ≤ 1/(m:ℝ) - 1/((m:ℝ)+1) := by
        simpa [f] using summand_le (lt_of_lt_of_le hl hm)
      exact le_trans (abs_sub _ _) (by linarith only [ih,h])
  have ht : Tendsto (fun m : ℕ => ∑ i ∈ Icc 1 m, f i) atTop (nhds (1 / zetaTwo)) := by
    have hu := inv_zeta_sum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    apply hu.congr'
    filter_upwards with m
    change ∑ i ∈ range (m+1), f i = _
    have hh : Icc 1 m = Ico 1 (m+1) := by ext i; simp
    rw [hh,sum_Ico_eq_sub _ (by omega)]
    simp [f]
  refine le_of_tendsto ((tendsto_const_nhds.sub ht).abs) ?_
  filter_upwards [eventually_ge_atTop l] with m hm
  exact (hfin m hm).trans (sub_le_self _ (by positivity))

end LatticeTriangles.Primitive
