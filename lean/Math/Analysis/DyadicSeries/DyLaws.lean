module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Analysis.DyadicSeries.DyOccupancy
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.HasLaw

/-!
# The two independent models in Section 2

Indices start at one, with an unused dummy at zero. The binomial law
describes separate trials at each position. No independence is assumed
for cells of one shared multinomial sample.
-/

@[expose] public section
noncomputable section
open Real Filter Finset Topology MeasureTheory
namespace MO94143.Dyadic.Correction

variable {x y : ℝ} {s k : ℕ}

open ProbabilityTheory
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {X : ℕ → Ω → ℕ}

open scoped NNReal

theorem poisson_tail (hX : ∀ j, Measurable (X j)) (h : iIndepFun X μ)
    {a : ℝ≥0} (hl : ∀ j, 1 ≤ j → HasLaw (X j) (poissonMeasure (poissonRate a j)) μ)
    (k : ℕ) : μ.real (occupied X k) = P a k := by
  have hz (j : ℕ) (hj : 1 ≤ j) : μ.real {w | X j w = 0} = exp (-(a:ℝ)/2^j) := by
    have h₀ := (hl j hj).measureReal_eq (p:=fun u => u = 0) (measurableSet_singleton _)
    change μ.real {w | X j w = 0} = (poissonMeasure (poissonRate a j)).real {0} at h₀
    rw [h₀,poissonMeasure_real_singleton]
    simp [poissonRate,neg_div]
  rw [occupied_prob hX h]
  induction k with
  | zero => simp [P]
  | succ k ih =>
    rw [prod_Icc_succ_top (by omega),ih,P,hz _ (by omega)]

theorem binomial_tail (hX : ∀ j, Measurable (X j)) (h : iIndepFun X μ)
    (hl : ∀ j, 1 ≤ j → HasLaw (X j) (binomial s (successProb j)) μ)
    (k : ℕ) : μ.real (occupied X k) = term s k := by
  rw [occupied_prob hX h,term]
  refine prod_congr rfl (fun j hj => ?_)
  have h₀ := (hl j (mem_Icc.mp hj).1).measureReal_eq (p:=fun u => u = 0)
    (measurableSet_singleton _)
  change μ.real {w | X j w = 0} = (binomial s (successProb j)).real {0} at h₀
  rw [h₀,binomial_real_zero]
  rfl

theorem first_law (hX : ∀ j, Measurable (X j))
    {g : ℕ → ℝ} (hs : Summable g) (he : ∀ k, μ.real (occupied X k) = g k) :
    identifies X μ ∧ Integrable (firstEmpty X) μ ∧
    (∫ w, firstEmpty X w ∂μ) = ∑' k, g k := by
  have ht : Summable fun k => μ.real (occupied X k) := hs.congr fun k => (he k).symm
  have hm := (first_expectation hX ht).trans (tsum_congr he)
  refine ⟨(empty_ae ht).mono (fun w => first_index w),?_,hm⟩
  have hp : 0 < ∑' k, g k := by
    have h₀ : g 0 = 1 := by rw [← he];simp [occupied]
    exact hs.tsum_pos (fun k => by rw [← he];exact measureReal_nonneg) 0
      (by rw [h₀];exact zero_lt_one)
  exact by_contra fun h => hp.ne' (hm.symm.trans (integral_undef h))

theorem poisson_model (hX : ∀ j, Measurable (X j)) (h : iIndepFun X μ)
    {a : ℝ≥0} (hl : ∀ j, 1 ≤ j → HasLaw (X j) (poissonMeasure (poissonRate a j)) μ) :
    identifies X μ ∧ (∫ w, firstEmpty X w ∂μ) = B a ∧
      (∫ w, firstEmpty X w - 1 ∂μ) = B a - 1 := by
  obtain ⟨hi,ht,he⟩ := first_law hX (P_sum (show 0 ≤ (a:ℝ) from a.2)) (poisson_tail hX h hl)
  refine ⟨hi,he,?_⟩
  rw [integral_sub ht (integrable_const _),he,integral_const]
  simp [B]

theorem binomial_model (hs : 1 ≤ s) (hX : ∀ j, Measurable (X j)) (h : iIndepFun X μ)
    (hl : ∀ j, 1 ≤ j → HasLaw (X j) (binomial s (successProb j)) μ) :
    identifies X μ ∧ (∫ w, firstEmpty X w ∂μ) = series s := by
  obtain ⟨hi,_,he⟩ := first_law hX (summable_terms hs) (binomial_tail hX h hl)
  exact ⟨hi,he⟩
end MO94143.Dyadic.Correction
