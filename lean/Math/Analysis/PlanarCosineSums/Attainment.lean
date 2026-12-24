module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Analysis.PlanarCosineSums.Optimum

-- Supplement to the proof of MO209236 by Chen Yanxi with OpenAI Codex (GPT-6).
-- See NOTICE for the sources and contributor credits.

@[expose] public section

/-!
# Comparison at a point and optimization over actual minima

A wave need not have a least value. We compare all waves to the hexagon
at actual points and optimize both the attained minima and the uniform
lower bounds. These comparisons use no infimum operator.
-/

noncomputable section
namespace HexWave
open Real Set OMA.S_mo_209236

/-- Direct interpretation with a prescribed N and an admissible hexagon.
    The last clause compares every competitor at a point to every hexagon
    value. No infimum operator occurs in this statement. -/
theorem original_comparison (N : ℕ) (hN : 3 ≤ N) :
    (∃ a θ φ : Fin N → ℝ, Function.Injective θ ∧
      (∀ i, θ i ∈ Set.Ico 0 π ∧ φ i ∈ Set.Ico 0 π) ∧
      (∑ i, a i^2) = 1 ∧ wave a θ φ = hex) ∧
    IsLeast (Set.range hex) (-(√3)/2) ∧
    ∀ a θ φ : Fin N → ℝ, Function.Injective θ →
      (∀ i, θ i ∈ Set.Ico 0 π ∧ φ i ∈ Set.Ico 0 π) →
      (∑ i, a i^2) = 1 → ∃ z, ∀ w, wave a θ φ z ≤ hex w := by
  refine ⟨Example.realization N hN,hex_best,?_⟩
  intro a θ φ hi ht ha
  obtain ⟨z,hz⟩ := exists_point a θ φ hi (fun i => (ht i).1) ha
  exact ⟨z,fun w => hz.trans (hex_low w)⟩

/-- Least values of the waves that have a minimum. -/
def attainedValues (N : ℕ) : Set ℝ :=
  {b | ∃ a θ φ : Fin N → ℝ, Function.Injective θ ∧
       (∀ i, θ i ∈ Ico 0 π ∧ φ i ∈ Ico 0 π) ∧
       (∑ i, a i^2) = 1 ∧ IsLeast (Set.range (wave a θ φ)) b}

/-- The pointwise guaranteed levels, without an infimum in the definition. -/
def guarantees (N : ℕ) : Set ℝ :=
  {b | ∃ a θ φ : Fin N → ℝ, Function.Injective θ ∧
       (∀ i, θ i ∈ Ico 0 π ∧ φ i ∈ Ico 0 π) ∧
       (∑ i, a i^2) = 1 ∧ ∀ z : ℝ × ℝ, b ≤ wave a θ φ z}

theorem max_of_minima (N : ℕ) (hN : 3 ≤ N) :
    IsGreatest (attainedValues N) (-√3/2) := by
  obtain ⟨⟨a,θ,φ,hi,ht,ha,hw⟩,hmin,hcomp⟩ := original_comparison N hN
  constructor
  · exact ⟨a,θ,φ,hi,ht,ha,hw.symm ▸ hmin⟩
  rintro b ⟨a',θ',φ',hi',ht',ha',hm⟩
  obtain ⟨z,hz⟩ := hcomp a' θ' φ' hi' ht' ha'
  obtain ⟨w,hw'⟩ := hmin.1
  exact (hm.2 (mem_range_self z)).trans ((hz w).trans_eq hw')

theorem max_guarantee (N : ℕ) (hN : 3 ≤ N) :
    IsGreatest (guarantees N) (-√3/2) := by
  constructor
  · obtain ⟨a,θ,φ,hi,ht,ha,hm⟩ := (max_of_minima N hN).1
    exact ⟨a,θ,φ,hi,ht,ha,fun z => hm.2 (mem_range_self z)⟩
  rintro b ⟨a,θ,φ,hi,ht,ha,hl⟩
  obtain ⟨z,hz⟩ := exists_point a θ φ hi (fun i => (ht i).1) ha
  exact (hl z).trans hz

theorem near_upper_bound (N : ℕ) (hN : 3 ≤ N) (a θ φ : Fin N → ℝ)
    (hi : Function.Injective θ) (ht : ∀ i, θ i ∈ Ico 0 π ∧ φ i ∈ Ico 0 π)
    (ha : ∑ i, a i^2 = 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ z, wave a θ φ z < -(√3)/2 + ε := by
  by_contra! h
  have h' : -(√3)/2 + ε ∈ guarantees N := ⟨a,θ,φ,hi,ht,ha,h⟩
  exact (lt_add_of_pos_right _ hε).not_ge ((max_guarantee N hN).2 h')

/-- The two equally weighted balanced triples in note 2499061 have
    p = x and x² = 1/2. They violate the new two-point inequality. -/
theorem two_class_test (x : ℝ) (hx : 0 ≤ x) (hsq : x^2 = 1/2) :
    (1-x)*(1-193/200*x) < 13/60*(1-x^2) := by
  have hx' : 707/1000 < x := by
    by_contra! h
    nlinarith [mul_self_le_mul_self hx h]
  linarith

theorem hex_origin : hex (0,0) = √3 := by
  norm_num [hex]

theorem hex_not_sign_symmetric :
    ¬ (∀ y : ℝ, y ∈ Set.range hex → -y ∈ Set.range hex) := by
  intro h
  have hm := hex_best.2 (h _ ⟨(0,0),hex_origin⟩)
  linarith [show (0:ℝ) < √3 by positivity]

/-- Two independent periods generating a triangular period lattice. -/
theorem hex_periods (z : ℝ × ℝ) :
    hex (z + (2*π, 2*π/√3)) = hex z ∧
    hex (z + (-2*π, 2*π/√3)) = hex z := by
  have h : √(3:ℝ) * (2*π/√3) = 2*π := by field_simp
  simp only [hex,Prod.fst_add,Prod.snd_add,mul_add,h,cos_add_two_pi]
  rw [show (z.1+2*π)/2+(√3*z.2+2*π)/2 = (z.1/2+√3*z.2/2)+2*π by ring,
    show -(z.1+2*π)/2+(√3*z.2+2*π)/2 = -z.1/2+√3*z.2/2 by ring,
    show (z.1+ -2*π)/2+(√3*z.2+2*π)/2 = z.1/2+√3*z.2/2 by ring,
    show -(z.1+ -2*π)/2+(√3*z.2+2*π)/2 = (-z.1/2+√3*z.2/2)+2*π by ring,
    show z.1+ -2*π = z.1-2*π by ring]
  simp only [cos_add_two_pi,cos_sub_two_pi,and_self]

end HexWave
end
