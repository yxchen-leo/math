module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Analysis.SkewHilbert.LeadingConstant

-- Adapted and reorganized for Lean 4.35.0. See NOTICE for attribution.

@[expose] public section

/-!
# The eigenvalue formulation of the sharp asymptotic

The original problem uses the top imaginary part of an eigenvalue of T.
We connect this to the Euclidean operator norm in the formal statement.
The check that iT is Hermitian follows the calculation in HilbertEdge.step1,
based on dzako's reduction (Left to Solve PR 275806).

Developed with OpenAI Codex (GPT-6).
-/

noncomputable section
namespace HilbertEdge
open OMA.S_oeis_a076823 Complex Filter
open scoped ComplexConjugate Topology
variable {R : ℕ}

abbrev space (R : ℕ) := EuclideanSpace ℂ (Fin R)
abbrev op (R : ℕ) := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin R) (T R)

private lemma eigen_iff {D : space R →L[ℂ] space R} {w : ℂ} :
    w ∈ spectrum ℂ D ↔ ∃ v, v ≠ 0 ∧ D v = w • v := by
  rw [ContinuousLinearMap.spectrum_eq, ← Module.End.hasEigenvalue_iff_mem_spectrum]
  constructor
  · intro h
    obtain ⟨v,hv⟩ := h.exists_hasEigenvector
    exact ⟨v, hv.2, hv.apply_eq_smul⟩
  · rintro ⟨v,hv,e⟩
    exact Module.End.hasEigenvalue_of_hasEigenvector
      (x := v) ⟨Module.End.mem_eigenspace_iff.mpr e, hv⟩

private lemma sp (R : ℕ) :
    spectrum ℂ (op R) = spectrum ℂ (T R) :=
  AlgEquiv.spectrum_eq (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin R)) (T R)

private lemma herm (R : ℕ) : IsSelfAdjoint (I • op R) := by
  have h : (I • T R).IsHermitian := by
    ext i j
    rw [Matrix.conjTranspose_apply]
    by_cases h : i = j
    · simp [T,h]
    · simp [T,h,Ne.symm h]
      rw [← neg_sub (i.val:ℂ) (j.val:ℂ), inv_neg, mul_neg, neg_neg]
  have e : Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin R) (I • T R) =
      I • op R := map_smul _ _ _
  rw [← e]
  exact (Matrix.isHermitian_iff_isSelfAdjoint.mp h).map _

/-- Complex conjugation of an eigenvector preserves the real matrix T. -/
private lemma reflect {w : ℂ} (hw : w ∈ spectrum ℂ (op R)) :
    conj w ∈ spectrum ℂ (op R) := by
  obtain ⟨v,hv,e⟩ := eigen_iff.mp hw
  let u : space R := WithLp.toLp 2 (fun i => conj (v i))
  apply eigen_iff.mpr
  refine ⟨u,?_,?_⟩
  · intro hu
    apply hv
    ext i
    have z : conj (v i) = 0 := congrArg (fun x : space R => x i) hu
    simpa using congrArg conj z
  · ext i
    have hi : (∑ j, T R i j * v j) = w * v i :=
      congrArg (fun x : space R => x i) e
    change (∑ j, T R i j * conj (v j)) = conj w * conj (v i)
    have hr (j : Fin R) : conj (T R i j) = T R i j := by
      by_cases h : i = j <;> simp [T,h]
    simpa only [map_sum, map_mul, hr] using congrArg conj hi

theorem imaginary {w : ℂ} (hw : w ∈ spectrum ℂ (T R)) : w.re = 0 := by
  rw [← sp] at hw
  obtain ⟨v,hv,e⟩ := eigen_iff.mp hw
  have h : I*w ∈ spectrum ℂ (I • op R) := by
    apply eigen_iff.mpr
    refine ⟨v,hv,?_⟩
    change I • op R v = (I*w) • v
    rw [e,smul_smul]
  simpa using (herm R).im_eq_zero_of_mem_spectrum h

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1300000 in
/-- The imaginary part furthest up the spectrum is exactly the norm,
including in the one-dimensional zero-matrix case. -/
theorem top_eigenvalue (hR : 0 < R) :
    (normT R : ℂ) * I ∈ spectrum ℂ (T R) ∧
      ∀ w ∈ spectrum ℂ (T R), Complex.im w ≤ normT R := by
  let _ : Nonempty (Fin R) := ⟨⟨0,hR⟩⟩
  rw [← sp]
  refine ⟨?_,fun w hw => (Complex.im_le_norm w).trans (spectrum.norm_le_norm_of_mem hw)⟩
  let D := I • op R
  obtain ⟨w,hw,e⟩ := spectrum.exists_nnnorm_eq_spectralRadius_of_nonempty
    (spectrum.nonempty D)
  have hs : IsSelfAdjoint D := herm R
  rw [hs.spectralRadius_eq_nnnorm] at e
  have hn : ‖w‖ = ‖D‖ := congrArg (fun x : NNReal => (x:ℝ)) (ENNReal.coe_injective e)
  have hr : w = (w.re : ℂ) := hs.mem_spectrum_eq_re hw
  have ha : |w.re| = normT R := by
    calc
      |w.re| = ‖(w.re : ℂ)‖ := by simp
      _ = ‖w‖ := by rw [← hr]
      _ = ‖D‖ := hn
      _ = normT R := by simp [D, norm_smul, normT, op]
  obtain ⟨v,hv,he⟩ := eigen_iff.mp hw
  have hm : (-((w.re : ℂ) * I)) ∈ spectrum ℂ (op R) := by
    apply eigen_iff.mpr
    refine ⟨v,hv,?_⟩
    change I • op R v = w • v at he
    have h := congrArg (fun x : space R => (-I) • x) he
    rw [hr] at h
    change (-I) • (I • op R v) = (-I) • ((w.re:ℂ) • v) at h
    rw [smul_smul, neg_mul, I_mul_I, neg_neg, one_smul, smul_smul, neg_mul, mul_comm I] at h
    exact h
  rw [← ha]
  rcases le_total 0 w.re with hp | hp
  · rw [abs_of_nonneg hp]
    simpa using reflect hm
  · rw [abs_of_nonpos hp, ofReal_neg, neg_mul]
    exact hm

/-- The limit for any sequence of top imaginary parts. -/
theorem eigenvalue_limit (μ : ℕ → ℝ)
    (h : ∀ R : ℕ, 0 < R → IsGreatest (Complex.im '' spectrum ℂ (T R)) (μ R)) :
    Tendsto (fun R : ℕ => (R:ℝ) * (Real.pi - μ R) / Real.log R)
      atTop (𝓝 (2 / Real.pi)) := by
  apply leading_constant.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with R hR
  obtain ⟨hw,hub⟩ := top_eigenvalue hR
  have he : IsGreatest (Complex.im '' spectrum ℂ (T R)) (normT R) := by
    refine ⟨⟨_,hw,by simp⟩,?_⟩
    rintro _ ⟨w,hw',rfl⟩
    exact hub w hw'
  rw [he.unique (h R hR)]

end HilbertEdge
end
