module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.NumberTheory.OEISA279609.ReverseEndpoints
public import Math.External.Robin1984.Lagarias.Reverse

@[expose] public section

/-!
# A279609, converse implication

The lcm argument below adapts Robin1984/Lagarias/Reverse.lean at
5ce18bf3487c68d9353276ef5811057f60d17808 (Robin1984 contributors,
Apache-2.0). The new statement permits any constant and an eventual bound.
No theorem asserting the Riemann hypothesis is imported as an input.
-/

namespace A279609Converse
open Real Filter Asymptotics Robin1984 OMA.S_oeis_a279609
open ArithmeticFunction (sigma)

/-- The oscillation input shared by the converse and Proposition 5. -/
theorem lcm_omega (hNotRH : ¬ RiemannHypothesis) :
    ∃ b : ℝ, 0 < b ∧ b < 1/2 ∧
      Robin1984.AtTopOmegaPlus lcmRobinLogMarginFloor (fun x : ℝ => x ^ (-b)) := by
  obtain ⟨b, hbPos, hbHalf, hJ⟩ :=
    exists_nicolasJ_omegaMinus_of_not_riemannHypothesis hNotRH
  have hbOne : b < 1 := lt_trans hbHalf (by norm_num)
  have hNicolas : Robin1984.AtTopOmegaMinus nicolasLogMertensOscillation
      (fun x : ℝ => x ^ (-b)) :=
    nicolasLogMertensOscillation_omegaMinus_of_J_proved_upper hbOne hJ
  exact ⟨b, hbPos, hbHalf,
    lcmRobinLogMarginFloor_atTopOmegaPlus_of_nicolasOmegaMinus hbHalf hNicolas⟩

/-- The logarithmic lcm margin under failure of RH cannot be bounded by a
fixed multiple of the reciprocal log-height, even just eventually. -/
theorem rh_of_upper {C : ℝ} (hC : 0 < C)
    (h : ∀ᶠ n : ℕ in atTop, (sigma 1 n : ℝ) / n ≤
      exp eulerMascheroniConstant * log (log n) + C / log n) :
    RiemannHypothesis := by
  by_contra hNotRH
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  obtain ⟨b, _, hbHalf, hMarginOmega⟩ := lcm_omega hNotRH
  have hError : IsLittleO atTop (fun x => C / 24 * lcmLagariasErrorFloor x)
      (fun x : ℝ => x ^ (-b)) :=
    (lcmLagariasErrorFloor_isLittleO_rpow_neg hbHalf).const_mul_left (C / 24)
  have hScalePos : ∀ᶠ x : ℝ in atTop, 0 < x ^ (-b) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact Real.rpow_pos_of_pos hx _
  have hDiffOmega : Robin1984.AtTopOmegaPlus
      (fun x => lcmRobinLogMarginFloor x - C / 24 * lcmLagariasErrorFloor x)
      (fun x : ℝ => x ^ (-b)) := by
    simpa only [sub_eq_add_neg] using
      hMarginOmega.add_isLittleO hScalePos hError.neg_left
  have hEventualUpper : ∀ᶠ x : ℝ in atTop,
      lcmRobinLogMarginFloor x ≤ C / 24 * lcmLagariasErrorFloor x := by
    filter_upwards [eventually_ge_atTop (5041 : ℝ), eventually_ge_atTop (N : ℝ)]
      with x hx hNx
    let P := Nat.floor x
    let n := Nat.lcmUpto P
    have hxPos : 0 ≤ x := le_trans (by norm_num) hx
    have hP : 5041 ≤ P := (Nat.le_floor_iff hxPos).2 hx
    have hNP : N ≤ P := (Nat.le_floor_iff hxPos).2 hNx
    have hPn : P ≤ n := frontier_le_lcmUpto (by omega : 1 ≤ P)
    have hCut : 5040 < n := by omega
    have hRatio : abundancy n ≤ robinBoundRatio n + C / log (n : ℝ) :=
      hN n (hNP.trans hPn)
    change lcmRobinLogMargin P ≤ C / 24 * (24 / log (n : ℝ))
    rw [← mul_div_assoc, show C / 24 * 24 = C by ring]
    by_cases hMargin : 0 ≤ lcmRobinLogMargin P
    · have hMarginBound : lcmRobinLogMargin P ≤ abundancy n - robinBoundRatio n :=
        lcmRobinLogMargin_le_abundancy_sub_robinBoundRatio hCut hMargin
      linarith only [hRatio,hMarginBound]
    · have hLogPos : 0 < log (n : ℝ) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      exact (lt_of_not_ge hMargin).le.trans (div_nonneg hC.le hLogPos.le)
  choose c hc hLarge using hDiffOmega
  choose Y hY using eventually_atTop.mp hEventualUpper
  choose x hx hExcursion using hLarge (max Y 1)
  have hxY : Y ≤ x := le_trans (le_max_left Y 1) hx
  have hxOne : (1 : ℝ) ≤ x := le_trans (le_max_right Y 1) hx
  have hUpperX := hY x hxY
  have hScaleX : 0 < x ^ (-b) :=
    Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one hxOne) _
  change c * x ^ (-b) ≤
    lcmRobinLogMarginFloor x - C / 24 * lcmLagariasErrorFloor x at hExcursion
  exact (not_lt_of_ge (hExcursion.trans (sub_nonpos.mpr hUpperX))) (mul_pos hc hScaleX)

/-- Theorem 1, (iv) implies (i). -/
theorem rh_of_boundedBelow (h : BoundedBelow) : RiemannHypothesis := by
  obtain ⟨C,hC,hbound⟩ := bound_on_all_integers h
  exact rh_of_upper hC hbound

/-- Theorem 1, (iii) implies (i). -/
theorem rh_of_eventuallyNondecreasing (h : EventuallyNondecreasing) : RiemannHypothesis :=
  rh_of_boundedBelow (bounded_of_eventual_monotonicity h)

/-- Theorem 1, (ii) implies (i), with exactly the Left to Solve predicate. -/
theorem rh_of_monotonicity (h : OMA.S_oeis_a279609.Monotonicity) :
    RiemannHypothesis :=
  rh_of_eventuallyNondecreasing (eventually_of_monotone h)

end A279609Converse

#check A279609Converse.rh_of_monotonicity
#print axioms A279609Converse.rh_of_upper
#print axioms A279609Converse.rh_of_boundedBelow
#print axioms A279609Converse.rh_of_eventuallyNondecreasing
#print axioms A279609Converse.rh_of_monotonicity
