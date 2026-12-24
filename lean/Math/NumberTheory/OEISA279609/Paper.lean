module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.NumberTheory.OEISA279609.Equivalence
public import Math.NumberTheory.OEISA279609.Background
public import Math.NumberTheory.OEISA279609.Analytic
public import Math.NumberTheory.OEISA279609.Details
public import Math.NumberTheory.OEISA279609.SupportPath
public import Math.NumberTheory.OEISA279609.Rounding
public import Math.NumberTheory.OEISA279609.PrimeCount
public import Math.NumberTheory.OEISA279609.NumericalTable

@[expose] public section

/-!
# The proof in the order of the manuscript

The strict growth theorem and the exact finite lemma yield the forward
implication. The transfer of (5) to CA numbers gives the converse. The
independent proof in Equivalence.lean remains available.
-/
namespace A279609Paper
open Real Filter A279609Converse A279609Enumeration A279609Certificate OMA.S_oeis_a279609

/-- Consecutive pairs, split at the endpoint supplied by Lemma 10. -/
theorem adjacent (rh : RiemannHypothesis) {m n : ℕ} (h : Next m n) : F m ≤ F n := by
  obtain ⟨v,hv,hvlog,_,_,_,_,hinc,_,_,_,hf,hf'⟩ := A279609Finite.lemma10
  by_cases he : m = 6 ∧ n = 12
  · rw [he.1,he.2,hf,hf']
  rw [floor_realGap,floor_realGap]
  apply Int.floor_mono
  change D m ≤ D n
  rcases le_or_gt n v with hnv | hnv
  · exact (hinc m n h hnv (by tauto)).le
  have hvm : v ≤ m := le_of_not_gt (fun hm => h.2.2.2 v hm hnv hv)
  have hm := hvlog.trans_le (log_le_log (Nat.cast_pos.mpr (Nat.zero_lt_of_lt hv.1))
    (Nat.cast_le.mpr hvm))
  have hn := hvlog.trans_le (log_le_log (Nat.cast_pos.mpr (Nat.zero_lt_of_lt hv.1))
    (Nat.cast_le.mpr hnv.le))
  have hd := A279609Growth.equation12 (A279609Robin.equation4 rh)
    h.1 h.2.1 h.2.2.1 h.2.2.2 (by linarith) (by linarith)
  have h₁ : (0:ℝ) < n - (m:ℝ) := sub_pos.mpr (Nat.cast_lt.mpr h.2.2.1)
  have h₂ : 0 < log n := by linarith
  exact (sub_pos.mp (lt_trans (by positivity) hd)).le

theorem forward (rh : RiemannHypothesis) : Monotonicity := by
  suffices aux : ∀ d m n : ℕ, n-m ≤ d → IsCA m → IsCA n → m < n → F m ≤ F n from
    fun m n => aux (n-m) m n le_rfl
  intro d
  induction d with
  | zero => intros; omega
  | succ d ih =>
    intro m n hd hm hn hmn
    by_cases ha : ∀ k, m < k → k < n → ¬IsCA k
    · exact adjacent rh ⟨hm,hn,hmn,ha⟩
    push Not at ha
    obtain ⟨k,hk,hkn,hc⟩ := ha
    exact (ih m k (by omega) hm hc hk).trans (ih k n (by omega) hc hn hkn)

/-- The quantitative conclusion of Proposition 5 rules out every lower bound. -/
theorem unbounded_of_excursions {b β : ℝ} (hb : 0 < b) (hu : β < 1/2)
    (hi : Set.Infinite {n : ℕ | IsCA n ∧ D n < -b*n*log (log n)/(log n)^β}) :
    ¬BoundedBelow := by
  rintro ⟨L,hL⟩
  have ht : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨n,⟨hn,hd⟩,hs,hs',hs''⟩ := ((Nat.frequently_atTop_iff_infinite.mpr hi).and_eventually
    (ht.eventually ((eventually_ge_atTop 10).and
      ((eventually_ge_atTop (exp 1)).and (eventually_ge_atTop (-L/b)))))).exists
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hn.1)
  have hlog : 0 < log n := by linarith
  have hl : 1 ≤ log (log n) := (Real.le_log_iff_exp_le hlog).mpr hs'
  have hp : (log n)^β ≤ log n := by
    simpa using rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ log n)
      (by linarith : β ≤ 1)
  obtain ⟨_,h₁,h₂,_⟩ := A279609Intervals.elementary_bounds hs
  rw [exp_log hn'] at h₂
  have h₃ : log n * (log n)^β ≤ n := calc
    _ ≤ log n * log n := mul_le_mul_of_nonneg_left hp hlog.le
    _ ≤ (n:ℝ) := by nlinarith
  have ht' : -L * (log n)^β ≤ b*n*log (log n) := calc
    _ ≤ log n * b * (log n)^β := mul_le_mul_of_nonneg_right
      ((div_le_iff₀ hb).mp hs'') (by positivity)
    _ = b*(log n*(log n)^β) := by ring
    _ ≤ b*n := mul_le_mul_of_nonneg_left h₃ hb.le
    _ ≤ _ := le_mul_of_one_le_right (by positivity) hl
  rw [neg_mul,neg_mul,neg_div] at hd
  exact (not_lt_of_ge (hL n hn)) (hd.trans_le (neg_le.mp ((le_div_iff₀ (by positivity)).mpr ht')))

theorem reverse (h : BoundedBelow) : RiemannHypothesis := by
  by_contra hf
  obtain ⟨c,β,hc,hb,hu,hi⟩ := A279609Robin.equation5 hf
  have hh := A279609Analytic.transfer_oscillation hc hb hu hi
  exact unbounded_of_excursions (by positivity) hu hh h

theorem main :
    (RiemannHypothesis ↔ Monotonicity) ∧
    (RiemannHypothesis ↔ EventuallyNondecreasing) ∧
    (RiemannHypothesis ↔ BoundedBelow) := by
  have h₁ := bounded_of_eventually maximizers
  exact ⟨⟨forward,fun h => reverse (h₁ (eventually_of_monotone h))⟩,
    ⟨A279609Analytic.analytic_eventual,fun h => reverse (h₁ h)⟩,
    ⟨fun h => h₁ (A279609Analytic.analytic_eventual h),reverse⟩⟩

end A279609Paper

-- Main statements and background
#check A279609Paper.main
#print axioms A279609Paper.main
#check A279609Equivalence.main
#print axioms A279609Equivalence.main
#check A279609Background.lagarias_criterion
#print axioms A279609Background.lagarias_criterion
#check A279609Background.divisor_identity
#print axioms A279609Background.divisor_identity
#check A279609Background.divisor_upper
#print axioms A279609Background.divisor_upper
#check A279609Background.factorial_lower
#print axioms A279609Background.factorial_lower
#check A279609Background.unbounded_ratio
#print axioms A279609Background.unbounded_ratio
#check A279609Converse.ca_large
#print axioms A279609Converse.ca_large
#check A279609Certificate.floor_realGap
#print axioms A279609Certificate.floor_realGap
#check CA279609.ca_iff
#print axioms CA279609.ca_iff
#check A279609Layers.figure_slope
#print axioms A279609Layers.figure_slope

-- Lemmas 2 to 4 and Proposition 5
#check A279609PaperReview.lemma2
#print axioms A279609PaperReview.lemma2
#check A279609PaperReview.lemma3
#print axioms A279609PaperReview.lemma3
#check A279609PaperReview.lemma3_integer
#print axioms A279609PaperReview.lemma3_integer
#check A279609Robin.equation4
#print axioms A279609Robin.equation4
#check A279609Robin.equation5
#print axioms A279609Robin.equation5
#check A279609Intervals.equation6
#print axioms A279609Intervals.equation6
#check A279609PaperReview.lemma4
#print axioms A279609PaperReview.lemma4
#check A279609Converse.proposition5
#print axioms A279609Converse.proposition5
#check A279609Analytic.second_derivative
#print axioms A279609Analytic.second_derivative
#check A279609Analytic.curvature_limit
#print axioms A279609Analytic.curvature_limit
#check A279609Analytic.strict_concavity
#print axioms A279609Analytic.strict_concavity
#check A279609Analytic.transfer_oscillation
#print axioms A279609Analytic.transfer_oscillation
#check A279609Paper.unbounded_of_excursions
#print axioms A279609Paper.unbounded_of_excursions

-- Prime layers, Lemma 6 and Corollary 7
#check A279609Layers.equation7
#print axioms A279609Layers.equation7
#check A279609Layers.equation8
#print axioms A279609Layers.equation8
#check A279609Layers.rate_strict
#print axioms A279609Layers.rate_strict
#check A279609Layers.rate_limit
#print axioms A279609Layers.rate_limit
#check A279609Layers.rate_first
#print axioms A279609Layers.rate_first
#check A279609Layers.finite_layers
#print axioms A279609Layers.finite_layers
#check A279609Layers.layer_criterion
#print axioms A279609Layers.layer_criterion
#check A279609Layers.large_parameter
#print axioms A279609Layers.large_parameter
#check A279609Details.central
#print axioms A279609Details.central
#check A279609Details.prime_estimates
#print axioms A279609Details.prime_estimates
#check CA279609.large_prime_power
#print axioms CA279609.large_prime_power
#check A279609PaperReview.corollary7
#print axioms A279609PaperReview.corollary7

-- Lemma 8 and Proposition 9
#check A279609Details.harmonic_limits
#print axioms A279609Details.harmonic_limits
#check A279609Details.compact_bounds
#print axioms A279609Details.compact_bounds
#check A279609.extension_harmonic
#print axioms A279609.extension_harmonic
#check A279609Details.hprime
#print axioms A279609Details.hprime
#check A279609Details.offset_monotone
#print axioms A279609Details.offset_monotone
#check A279609Details.lower_extension
#print axioms A279609Details.lower_extension
#check A279609Intervals.constants
#print axioms A279609Intervals.constants
#check A279609Intervals.elementary_bounds
#print axioms A279609Intervals.elementary_bounds
#check A279609Details.intermediate_bound
#print axioms A279609Details.intermediate_bound
#check A279609PaperReview.lemma8
#print axioms A279609PaperReview.lemma8
#check A279609Details.derivative_gap
#print axioms A279609Details.derivative_gap
#check A279609Growth.equation12
#print axioms A279609Growth.equation12
#check A279609Analytic.analytic_eventual
#print axioms A279609Analytic.analytic_eventual

-- Lemma 10, selection and the exceptional pair
#check A279609Numbers.initial_floors
#print axioms A279609Numbers.initial_floors
#check A279609Finite.initial_pairs
#print axioms A279609Finite.initial_pairs
#check A279609Numbers.endpoint_log
#print axioms A279609Numbers.endpoint_log
#check A279609Finite.lemma10
#print axioms A279609Finite.lemma10
#check A279609Finite.unique_drop
#print axioms A279609Finite.unique_drop
#check A279609Certificate.rate_formula
#print axioms A279609Certificate.rate_formula
#check A279609Rounding.update
#print axioms A279609Rounding.update
#check A279609Cutoff.terminal_ceiling
#print axioms A279609Cutoff.terminal_ceiling
#check A279609Cutoff.compulsory
#print axioms A279609Cutoff.compulsory
#check A279609Cutoff.cutoff_unique
#print axioms A279609Cutoff.cutoff_unique
#check A279609Path.prefix_chart
#print axioms A279609Path.prefix_chart
#check A279609Path.interval_test
#print axioms A279609Path.interval_test
#check A279609Path.all_separated
#print axioms A279609Path.all_separated
#check A279609Finite.extension_length
#print axioms A279609Finite.extension_length

-- Interval arithmetic and the appendix
#check A279609Rounding.rounded
#print axioms A279609Rounding.rounded
#check A279609Rounding.add
#print axioms A279609Rounding.add
#check A279609Rounding.sub
#print axioms A279609Rounding.sub
#check A279609Rounding.scale
#print axioms A279609Rounding.scale
#check A279609Rounding.product
#print axioms A279609Rounding.product
#check A279609Rounding.quotient
#print axioms A279609Rounding.quotient
#check A279609Rounding.log_split
#print axioms A279609Rounding.log_split
#check A279609Intervals.equation16
#print axioms A279609Intervals.equation16
#check A279609Intervals.exponential_remainder
#print axioms A279609Intervals.exponential_remainder
#check A279609Rounding.exp_four_squares
#print axioms A279609Rounding.exp_four_squares
#check A279609Certificate.offset_bounds
#print axioms A279609Certificate.offset_bounds
#check A279609Certificate.normalized_formula
#print axioms A279609Certificate.normalized_formula
#check A279609Rounding.strict_test
#print axioms A279609Rounding.strict_test
#check A279609Rounding.fallback
#print axioms A279609Rounding.fallback
#check A279609Sieve.sieve_bound
#print axioms A279609Sieve.sieve_bound
#check A279609Sieve.prime_count
#print axioms A279609Sieve.prime_count
#check A279609Table.initial
#print axioms A279609Table.initial
#check A279609Table.constants
#print axioms A279609Table.constants
#check A279609Table.terminal
#print axioms A279609Table.terminal
#check A279609Table.all_rows
#print axioms A279609Table.all_rows
