module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Analysis.DyadicSeries.DyCoefficient
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The first empty position

The event at index k requires every position from 1 through k to
be occupied. It is automatic at k = 0. On the event that some
position is empty the sum of its indicators is the first empty index.
-/

@[expose] public section
noncomputable section
open Real Filter Finset Topology MeasureTheory
namespace MO94143.Dyadic.Correction

variable {x y : ℝ} {s k : ℕ}

open ProbabilityTheory
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {X : ℕ → Ω → ℕ}

omit [MeasurableSpace Ω] in
theorem occupied_iff (w : Ω) (k : ℕ) :
    w ∈ occupied X k ↔ ∀ j, 1 ≤ j → j ≤ k → X j w ≠ 0 := by
  simp [occupied,Finset.mem_Icc,and_imp]

theorem occupied_meas (hX : ∀ j, Measurable (X j)) (k : ℕ) :
    MeasurableSet (occupied X k) := by
  apply MeasurableSet.iInter
  intro j
  apply MeasurableSet.iInter
  intro _
  exact (hX j) (measurableSet_singleton (0:ℕ)).compl

theorem occupied_prob (hX : ∀ j, Measurable (X j)) (h : iIndepFun X μ) (k : ℕ) :
    μ.real (occupied X k) = ∏ j ∈ Icc 1 k, (1-μ.real {w | X j w = 0}) := by
  have he := h.meas_biInter (S:=Icc 1 k) (s:=fun j => {w | X j w ≠ 0})
    (fun _ _ => ⟨{0}ᶜ,(measurableSet_singleton (0:ℕ)).compl,rfl⟩)
  rw [occupied,measureReal_def,he,ENNReal.toReal_prod]
  refine prod_congr rfl (fun j _ => ?_)
  have hz : MeasurableSet {w | X j w = 0} := (hX j) (measurableSet_singleton 0)
  change μ.real {w | X j w = 0}ᶜ = _
  rw [measureReal_compl hz,probReal_univ]

omit [MeasurableSpace Ω] in
theorem first_index (w : Ω) (h : ∃ j, 1 ≤ j ∧ X j w = 0) :
    ∃ m : ℕ, 1 ≤ m ∧ X m w = 0 ∧ w ∈ occupied X (m-1) ∧ firstEmpty X w = m := by
  classical
  let m := Nat.find h
  obtain ⟨hm,hX⟩ : 1 ≤ m ∧ X m w = 0 := Nat.find_spec h
  have hp (k : ℕ) (hk : k < m) : w ∈ occupied X k :=
    (occupied_iff _ _).mpr fun j hj hj' he =>
      Nat.find_min h (hj'.trans_lt hk) ⟨hj,he⟩
  refine ⟨m,hm,hX,hp _ (by omega),?_⟩
  unfold firstEmpty
  rw [tsum_eq_sum (s:=range m) (fun k hk => Set.indicator_of_notMem
    (fun hw => (occupied_iff _ _).mp hw m hm (le_of_not_gt (mt mem_range.mpr hk)) hX) _)]
  exact (sum_congr rfl (g:=fun _ => (1:ℝ)) (fun k hk =>
    Set.indicator_of_mem (hp k (mem_range.mp hk)) _)).trans (by simp)

theorem empty_ae (hs : Summable fun k => μ.real (occupied X k)) :
    ∀ᵐ w ∂μ, ∃ j, 1 ≤ j ∧ X j w = 0 := by
  rw [ae_iff,← measureReal_eq_zero_iff]
  refine le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds
    hs.tendsto_atTop_zero (Eventually.of_forall fun k => ?_)) measureReal_nonneg
  refine measureReal_mono ?_
  intro w hw
  exact (occupied_iff _ _).mpr fun j hj _ hj' => hw ⟨j,hj,hj'⟩

theorem first_expectation (hX : ∀ j, Measurable (X j))
    (hs : Summable fun k => μ.real (occupied X k)) :
    (∫ w, firstEmpty X w ∂μ) = ∑' k, μ.real (occupied X k) := by
  let g (k : ℕ) := (occupied X k).indicator (1 : Ω → ℝ)
  have h (k : ℕ) : Integrable (g k) μ :=
    (integrable_const _).indicator (occupied_meas hX k)
  have hz (k : ℕ) (w : Ω) : ‖g k w‖ = g k w := by
    apply Real.norm_of_nonneg
    exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have hg (k : ℕ) : (∫ w, g k w ∂μ) = μ.real (occupied X k) :=
    integral_indicator_one (occupied_meas hX k)
  have he : Summable fun k => ∫ w, ‖g k w‖ ∂μ := by simp_rw [hz,hg];exact hs
  exact (integral_tsum_of_summable_integral_norm h he).symm.trans (tsum_congr hg)
end MO94143.Dyadic.Correction
