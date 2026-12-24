module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Analysis.SkewHilbert.SpectralEdge

/-!
# Spectral endpoints and the minimum first moment
-/

@[expose] public section

noncomputable section
namespace HilbertEdge
open OMA.S_oeis_a076823 Complex Filter Asymptotics
open scoped InnerProductSpace Topology Real
variable {R : ℕ}

/-- Pass from the matrix spectrum to an eigenvector in the Euclidean space. -/
theorem eigenvector {w : ℂ} (hw : w ∈ spectrum ℂ (T R)) :
    ∃ x : Vec R, x ≠ 0 ∧ op R x = w • x := by
  have h : w ∈ spectrum ℂ (op R) :=
    (AlgEquiv.spectrum_eq (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin R))
      (T R)).symm ▸ hw
  rw [ContinuousLinearMap.spectrum_eq, ← Module.End.hasEigenvalue_iff_mem_spectrum] at h
  obtain ⟨x, hx⟩ := h.exists_hasEigenvector
  exact ⟨x, hx.2, hx.apply_eq_smul⟩

/-- The first moment on the unit sphere attains its infimum. -/
theorem moment_min (hR : 0 < R) :
    IsLeast ((fun x : Vec R => loss x / (2 * π)) '' {x : Vec R | ‖x‖ = 1})
      (π - normT R) := by
  constructor
  · obtain ⟨x, hx, hxT⟩ := eigenvector (top_eigenvalue hR).1
    have hg : gain x = -(normT R : ℝ) * ‖x‖ ^ 2 := by
      rw [show gain x = (⟪x, I • op R x⟫_ℂ).re from (step2 R x).symm,
          hxT]
      simp [inner_self_eq_norm_sq_to_K, sq]
    obtain ⟨v, hv, he⟩ := unit_gain x hx
    obtain ⟨y, hy, hf⟩ := flip_vec v
    rw [hg, mul_div_cancel_right₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))] at he
    rw [gain_eq, hy, hv, one_pow, mul_one, he, neg_neg] at hf
    refine ⟨y, hy.trans hv, ?_⟩
    exact (sub_sub_cancel π _).symm.trans (congrArg (π - ·) hf)
  rintro _ ⟨y, hy, rfl⟩
  change ‖y‖ = 1 at hy
  have h := (step1 R (normT R) (norm_nonneg _)).mp le_rfl y
  rw [step2 R y, hy, one_pow, mul_one] at h
  have hy' : gain y ≤ normT R := (le_abs_self _).trans h
  rw [gain_eq, hy, one_pow, mul_one] at hy'
  exact sub_le_comm.mp hy'

/-- The first strictly positive endpoint occurs in size two. -/
theorem strict_endpoint (hR : 2 ≤ R) : 0 < normT R := by
  apply norm_pos_iff.mpr
  intro hz
  have he : T R = 0 := (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin R)).injective
    (hz.trans (map_zero _).symm)
  have h := congrArg (fun M : Matrix (Fin R) (Fin R) ℂ =>
    M ⟨0, by omega⟩ ⟨1, by omega⟩) he
  simp [T, Fin.ext_iff] at h

theorem size_one : normT 1 = 0 := by
  have h : T 1 = 0 := Matrix.ext fun i j => ite_eq_left (Subsingleton.elim i j)
  simp [normT, h]

theorem highest (hR : 0 < R) :
    IsGreatest (Complex.im '' spectrum ℂ (T R)) (normT R) :=
  ⟨⟨_, (top_eigenvalue hR).1, by simp⟩,
    fun _ ⟨w, hw, he⟩ => he ▸ (top_eigenvalue hR).2 w hw⟩

theorem furthest (hR : 0 < R) :
    IsGreatest ((fun w : ℂ => ‖w‖) '' spectrum ℂ (T R)) (normT R) := by
  have hn : 0 ≤ normT R := norm_nonneg _
  refine ⟨⟨_,(top_eigenvalue hR).1, by simp [abs_of_nonneg hn]⟩, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  obtain ⟨x, hx, hxT⟩ := eigenvector hw
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hx)
  change ‖w‖ * ‖x‖ ≤ ‖op R‖ * ‖x‖
  rw [← norm_smul, ← hxT]
  exact (op R).le_opNorm x

/-- The positive imaginary endpoint used by Matthews, for sizes at least two. -/
def UpperEdge (μ : ℕ → ℝ) : Prop :=
  ∀ R : ℕ, 2 ≤ R → 0 < μ R ∧ (μ R : ℂ) * I ∈ spectrum ℂ (T R) ∧
    ∀ w ∈ spectrum ℂ (T R), w.im ≤ μ R

theorem norm_edge : UpperEdge normT :=
  fun _ hR => ⟨strict_endpoint hR, top_eigenvalue (by omega)⟩

theorem edge_eq (μ : ℕ → ℝ) (h : UpperEdge μ) (hR : 2 ≤ R) :
    μ R = normT R :=
  IsGreatest.unique (s := Complex.im '' spectrum ℂ (T R))
    ⟨⟨_, (h R hR).2.1, by simp⟩, fun _ ⟨w, hw, he⟩ => he ▸ (h R hR).2.2 w hw⟩
    (highest (by omega))

theorem edge_iff (μ : ℕ → ℝ) (h : UpperEdge μ) (c : ℝ) :
    ((fun R : ℕ => π - μ R) ~[atTop] (fun R : ℕ => c * Real.log R / R)) ↔
      ((fun R : ℕ => π - normT R) ~[atTop] (fun R : ℕ => c * Real.log R / R)) := by
  have e : (fun R : ℕ => π - μ R) =ᶠ[atTop] (fun R : ℕ => π - normT R) :=
    (eventually_ge_atTop 2).mono fun _ hr => congrArg (π - ·) (edge_eq μ h hr)
  exact ⟨fun f => e.isEquivalent.symm.trans f, fun f => e.isEquivalent.trans f⟩

theorem sharp_edge (μ : ℕ → ℝ) (h : UpperEdge μ) :
    (fun R : ℕ => π - μ R) ~[atTop] (fun R : ℕ => 2 / π * Real.log R / R) :=
  (edge_iff μ h _).mpr exact_equivalence

/-- A coefficient in either asymptotic is forced, even without a sign hypothesis. -/
theorem coefficient {c : ℝ}
    (hc : (fun R : ℕ => π - normT R) ~[atTop] (fun R : ℕ => c * Real.log R / R)) :
    c = 2 / π := by
  have e := ((IsEquivalent.refl (u := fun R : ℕ => (R : ℝ))).mul hc).div
    (IsEquivalent.refl (u := fun R : ℕ => Real.log R))
  refine tendsto_nhds_unique (f := fun _ : ℕ => c) (l := atTop) tendsto_const_nhds ?_
  apply (e.tendsto_nhds leading_constant).congr'
  filter_upwards [eventually_gt_atTop (1 : ℕ)] with R hR
  have hr : 1 < (R : ℝ) := by exact_mod_cast hR
  have hl := Real.log_pos hr
  change (R : ℝ) * (c * Real.log R / R) / Real.log R = c
  field_simp

/-- The two existence questions agree, even with no sign condition in the second. -/
theorem catalogue_iff (μ : ℕ → ℝ) (h : UpperEdge μ) :
    Target ↔ ∃ c : ℝ, (fun R : ℕ => π - μ R) ~[atTop]
      (fun R : ℕ => c * Real.log R / R) :=
  ⟨fun ⟨c, _, hc⟩ => ⟨c, (edge_iff μ h c).mpr hc⟩,
   fun ⟨c, hc⟩ =>
     let t := (edge_iff μ h c).mp hc
     ⟨c, (coefficient t).symm ▸ (by positivity : (0 : ℝ) < 2 / π), t⟩⟩

theorem sharp_iff (μ : ℕ → ℝ) (h : UpperEdge μ) (c : ℝ) :
    ((fun R : ℕ => π - μ R) ~[atTop] (fun R : ℕ => c * Real.log R / R)) ↔
      c = 2 / π :=
  ⟨fun e => coefficient ((edge_iff μ h c).mp e), fun he => he.symm ▸ sharp_edge μ h⟩

end HilbertEdge
end
