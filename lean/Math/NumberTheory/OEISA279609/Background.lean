module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.NumberTheory.OEISA279609.RobinProof
public import Math.NumberTheory.OEISA279609.LagariasFinite

@[expose] public section

/-! # Background inequalities from Section 2 -/
namespace A279609Background
open Real Filter Finset A279609Converse OMA.S_oeis_a279609
open ArithmeticFunction (sigma)

theorem divisor_identity {n : ℕ} (hn : 0 < n) :
    (sigma 1 n:ℝ) / n = ∑ d ∈ n.divisors, (d:ℝ)⁻¹ := by
  rw [ArithmeticFunction.sigma_one_apply,← Nat.sum_div_divisors n (fun d => d),
    Nat.cast_sum,Finset.sum_div]
  refine Finset.sum_congr rfl ?_
  intro d hd
  have hd' := Nat.pos_of_mem_divisors hd
  rw [Nat.cast_div (Nat.dvd_of_mem_divisors hd) (by positivity)]
  field_simp

theorem divisor_upper {n : ℕ} (hn : 0 < n) :
    (sigma 1 n:ℝ) / n ≤ harmonic n ∧ (harmonic n:ℝ) ≤ 1+log n := by
  refine ⟨?_,harmonic_le_one_add_log n⟩
  rw [divisor_identity hn,harmonic_eq_sum_Icc]
  push_cast
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
  intro d hd
  exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors hd)⟩

theorem factorial_lower (r : ℕ) :
    (harmonic r:ℝ) ≤ (sigma 1 r.factorial:ℝ) / r.factorial := by
  rw [divisor_identity (Nat.factorial_pos _),harmonic_eq_sum_Icc]
  push_cast
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
  intro d hd
  exact Nat.mem_divisors.mpr ⟨Nat.dvd_factorial (mem_Icc.mp hd).1 (mem_Icc.mp hd).2,
    (Nat.factorial_pos _).ne'⟩

theorem unbounded_ratio :
    Tendsto (fun r : ℕ => (sigma 1 r.factorial:ℝ) / r.factorial) atTop atTop := by
  apply tendsto_atTop_mono factorial_lower
  apply tendsto_atTop_mono log_add_one_le_harmonic
  exact tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))

theorem strict_lagarias (rh : RiemannHypothesis) {n : ℕ} (hn : 1 < n) : 0 < D n := by
  rcases le_or_gt n 5040 with h | h
  · exact A279609Small.finite_lagarias hn h
  have h₁ := (div_le_iff₀ (Nat.cast_pos.mpr (Nat.zero_lt_of_lt hn))).mp
    (A279609Robin.equation4 rh n h)
  have h₂ : (0:ℝ) < harmonic n := Rat.cast_pos.mpr (harmonic_pos (by omega))
  have h₃ := Robin1984.robinBound_le_exp_harmonic_mul_log_harmonic (show 3 ≤ n by omega)
  unfold D B
  linarith only [h₁,h₂,h₃]

theorem lagarias_criterion :
    RiemannHypothesis ↔ ∀ n : ℕ, 0 < n → 0 ≤ D n ∧ (D n = 0 ↔ n = 1) := by
  constructor
  · intro rh n hn
    rcases (show 1 ≤ n from hn).eq_or_lt with rfl | h
    · norm_num [D,B,ArithmeticFunction.sigma_one,harmonic,Finset.sum_range_succ]
    · have hp := strict_lagarias rh h
      exact ⟨hp.le,iff_of_false hp.ne' h.ne'⟩
  · exact fun h => rh_of_boundedBelow ⟨0,fun n hn => (h n (Nat.zero_lt_of_lt hn.1)).1⟩

end A279609Background

#print axioms A279609Background.lagarias_criterion
