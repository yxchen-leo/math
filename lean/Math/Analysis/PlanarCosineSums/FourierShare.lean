module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Analysis.PlanarCosineSums.SecondMoment

-- Supplement to MO209236 by Chen Yanxi with OpenAI Codex (GPT-6). See NOTICE.

@[expose] public section

/-!
# Squared Fourier amplitudes on one side of a single frequency circle

The constant term is excluded. Each pair of opposite frequencies contributes
one squared modulus. The normalization is the spatial mean square computed
by SquareWave.moments. No other radii or higher harmonics are included.
-/

noncomputable section
namespace HexWave.SingleRing
open Real Finset OMA.S_mo_209236

def share {N : ℕ} (a φ : Fin N → ℝ) (r : ℝ) : ℝ :=
  ∑ i, ‖(↑(r * a i / 2) : ℂ) * Complex.exp (↑(φ i) * Complex.I)‖^2

lemma exact_share {N : ℕ} (a φ : Fin N → ℝ) (r : ℝ) (ha : ∑ i, a i^2 = 1) :
    share a φ r = r^2/4 := by
  calc
    _ = ∑ i, r^2/4 * a i^2 := by
      apply sum_congr rfl
      intro i _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp_ofReal_mul_I,
        mul_one, sq_abs]
      ring
    _ = _ := by rw [← mul_sum,ha,mul_one]

theorem share_bound {N : ℕ} (a θ φ : Fin N → ℝ)
    (hi : Function.Injective θ) (ht : ∀ i, θ i ∈ Set.Ico 0 π) (ha : ∑ i, a i^2 = 1)
    (b r : ℝ) (hr : 0 ≤ r) (hn : b^2 + r^2/2 = 1)
    (pos : ∀ z, 0 ≤ b + r * wave a θ φ z) : share a φ r ≤ 1/5 := by
  have h := (SquareWave.sharp_bound a θ φ hi ht ha b r hr pos).2.2
  rw [exact_share a φ r ha]
  linarith only [hn,h]

def attainable (N : ℕ) : Set ℝ :=
  {t | ∃ (a θ φ : Fin N → ℝ) (b r : ℝ), Function.Injective θ ∧
    (∀ i, θ i ∈ Set.Ico 0 π ∧ φ i ∈ Set.Ico 0 π) ∧ (∑ i, a i^2) = 1 ∧
    0 ≤ r ∧ b^2 + r^2/2 = 1 ∧ (∀ z, 0 ≤ b + r * wave a θ φ z) ∧ share a φ r = t}

/-- Exact maximum for the normalized constant plus a single frequency ring. -/
theorem optimal_share (N : ℕ) (hN : 3 ≤ N) :
    IsGreatest (attainable N) (1/5) := by
  constructor
  · obtain ⟨a,θ,φ,hi,ht,ha,he⟩ := HexWave.Example.realization N hN
    refine ⟨a,θ,φ,√3/√5,2/√5,hi,ht,ha,by positivity,?_,?_,?_⟩
    · rw [div_pow,div_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 3),
        sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
      norm_num
    · intro z
      rw [he]
      have hb : -(√3)/2 ≤ hex z := hex_best.2 (Set.mem_range_self z)
      rw [div_mul_eq_mul_div,← add_div]
      exact div_nonneg (by linarith) (by positivity)
    · rw [exact_share a φ _ ha,div_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
      norm_num
  rintro _ ⟨a,θ,φ,b,r,hi,ht,ha,hr,hn,hp,rfl⟩
  exact share_bound a θ φ hi (fun i => (ht i).1) ha b r hr hn hp

end HexWave.SingleRing
end
