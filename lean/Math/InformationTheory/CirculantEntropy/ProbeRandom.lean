module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.InformationTheory.CirculantEntropy.ProbePlan

/-!
# Zero-error randomized algorithms on arbitrary probability spaces
-/

@[expose] public section
noncomputable section

open OMA.S_mo_176987 Finset Circulant Circulant.Conditional

namespace BinaryToeplitz.Online

set_option maxHeartbeats 950000

variable {w N : ℕ}

open MeasureTheory
open scoped ENNReal

universe u

variable {Ω : Type u} [MeasurableSpace Ω]

private theorem average_witness {X : Type} [Fintype X] [Nonempty X]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f : X → Ω → ℕ) (K : ℝ)
    (hm : ∀ x, AEMeasurable (fun ω => (f x ω : ℝ≥0∞)) μ)
    (hl : ∀ᵐ ω ∂μ, (Fintype.card X:ℝ) * K ≤ ∑ x, (f x ω : ℝ)) :
    ∃ x, ENNReal.ofReal K ≤ ∫⁻ ω, (f x ω : ℝ≥0∞) ∂μ := by
  have h : ∀ᵐ ω ∂μ, (∑ _x : X, ENNReal.ofReal K) ≤ ∑ x, (f x ω : ℝ≥0∞) := by
    filter_upwards [hl] with ω hw
    have ht := ENNReal.ofReal_le_ofReal hw
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity),
      ENNReal.ofReal_mul (by positivity)] at ht
    simpa only [sum_const,card_univ,nsmul_eq_mul,ENNReal.ofReal_natCast] using ht
  have hi := lintegral_mono_ae h
  rw [lintegral_const,measure_univ,mul_one,
    lintegral_finsetSum' univ (f:=fun x ω => (f x ω:ℝ≥0∞)) (fun x _ => hm x)] at hi
  by_contra! hn
  exact (not_lt.mpr hi) (ENNReal.sum_lt_sum_of_nonempty univ_nonempty (fun x _ => hn x))

/-- The online convolution corollary with an explicit constant. The
random tape selects the algorithm independently of the input. Correctness
is required almost surely on each individual input. The lower bound is
on the expected total number of probes for a single fixed input, with
no assumption of finite expectation. -/
theorem online_convolution (hN : 2^64 ≤ N) :
    ∃ F : Fin N → Bool, ∀ w : ℕ, 1 ≤ w →
      ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (A : Ω → Algorithm w),
        (∀ x : Fin N → Bool, AEMeasurable (fun ω => (probes (A ω) x : ℝ≥0∞)) μ) →
        (∀ x, ∀ᵐ ω ∂μ, CorrectOn F (A ω).machine x) →
        ∃ x : Fin N → Bool, ENNReal.ofReal ((N:ℝ) * rate N w) ≤
          ∫⁻ ω, (probes (A ω) x : ℝ≥0∞) ∂μ := by
  obtain ⟨F,hF⟩ := deterministic hN
  refine ⟨F,?_⟩
  intro w hw Ω' mΩ μ inst A hm ok
  apply average_witness μ (fun x ω => probes (A ω) x) _ hm
  have hall : ∀ᵐ ω ∂μ, Correct F (A ω).machine := ae_all_iff.mpr ok
  filter_upwards [hall] with ω h
  exact (hF w hw (A ω).machine h).trans (sum_le_sum (fun x _ => by
    exact_mod_cast total_le_probes (A ω) x))

end BinaryToeplitz.Online
end
