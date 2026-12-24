module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Analysis.PlanarCosineSums.Hexagon

-- Reorganized for Lean 4.35.0. See NOTICE for sources and credits.

@[expose] public section

/-!
# The infimum in MO 209236 need not be attained

A fully admissible three-direction example. Integer approximants are
constructed from powers of 1 - sqrt 2. This also verifies the example
in the opening of the review draft. Prepared with OpenAI Codex (GPT-6).
-/

noncomputable section
namespace NonattainingWave
open Real Filter Finset OMA.S_mo_209236
open scoped Topology

def angles : Fin 3 → ℝ := ![0,π/2,π/4]
def weights : Fin 3 → ℝ := fun _ => 1/√3
def phases : Fin 3 → ℝ := fun _ => 0
def g := wave weights angles phases

theorem admissible : Function.Injective angles ∧
    (∀ i, angles i ∈ Set.Ico 0 π ∧ phases i ∈ Set.Ico 0 π) ∧
    ∑ i, weights i^2 = 1 := by
  have hp := pi_pos
  refine ⟨?_,?_,?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> norm_num [angles] at * <;> linarith
  · intro i
    refine ⟨⟨?_,?_⟩,le_rfl,hp⟩
    all_goals fin_cases i <;> norm_num [angles] <;> linarith
  · norm_num [weights,div_pow,Real.sq_sqrt]

lemma explicit (x y : ℝ) :
    g (x,y) = (cos x + cos y + cos (√2/2*x+√2/2*y)) / √3 := by
  simp [g,wave,weights,phases,angles,Fin.sum_univ_succ,Real.cos_pi_div_four,Real.sin_pi_div_four]
  ring

lemma obstruction (x y : ℝ) (hx : cos x = -1) (hy : cos y = -1)
    (hz : cos (√2/2*x+√2/2*y) = -1) : False := by
  obtain ⟨k,hk⟩ := Real.cos_eq_neg_one_iff.mp hx
  obtain ⟨l,hl⟩ := Real.cos_eq_neg_one_iff.mp hy
  obtain ⟨j,hj⟩ := Real.cos_eq_neg_one_iff.mp hz
  have h : √2*((1+k+l:ℤ):ℝ) = ((1+2*j:ℤ):ℝ) := by
    rw [← hk,← hl] at hj
    apply mul_right_cancel₀ pi_pos.ne'
    push_cast
    linarith only [hj]
  have hn : ((1+k+l:ℤ):ℝ) ≠ 0 := by
    intro hz'
    rw [hz',mul_zero] at h
    have hz'' : (0:ℤ) = 1+2*j := by exact_mod_cast h
    omega
  exact irrational_sqrt_two.ne_rational (1+2*j) (1+k+l) ((eq_div_iff hn).mpr h)

theorem strict (z : ℝ × ℝ) : -3/√3 < g z := by
  rcases z with ⟨x,y⟩
  rw [explicit]
  apply div_lt_div_of_pos_right _ (by positivity)
  have h1 := Real.neg_one_le_cos x
  have h2 := Real.neg_one_le_cos y
  have h3 := Real.neg_one_le_cos (√2/2*x+√2/2*y)
  by_contra! h
  exact obstruction x y (by linarith) (by linarith) (by linarith)

lemma approx (n : ℕ) :
    ∃ j k : ℤ, (1-√2)^n = 1+2*(j:ℝ) - √2*k := by
  induction n with
  | zero => exact ⟨0,0,by simp⟩
  | succ n ih =>
    obtain ⟨j,k,h⟩ := ih
    refine ⟨j+k,1+2*j+k,?_⟩
    rw [pow_succ,h]
    push_cast
    linarith only [congrArg (fun x : ℝ => x * k) (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2))]

def value (n : ℕ) := (-1 + -1 + cos (π - π*(1-√2)^n))/√3

lemma approached (n : ℕ) : value n ∈ Set.range g := by
  obtain ⟨j,k,h⟩ := approx n
  refine ⟨(k*(2*π)-π,π),?_⟩
  rw [explicit,Real.cos_int_mul_two_pi_sub_pi, Real.cos_pi]
  have he : √2/2*((k:ℝ)*(2*π)-π)+√2/2*π = π-π*(1-√2)^n+(j:ℝ)*(2*π) := by
    rw [h]; ring
  rw [he,Real.cos_add_int_mul_two_pi]
  rfl

lemma limit : Tendsto value atTop (𝓝 (-3/√3)) := by
  have ha : |1-√(2:ℝ)| < 1 := by
    have hp : 0 < √(2:ℝ) := by positivity
    rw [abs_lt]
    constructor <;> nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have h := tendsto_pow_atTop_nhds_zero_of_abs_lt_one ha
  have hc : Continuous (fun z : ℝ => (-1 + -1 + cos (π-π*z))/√3) := by fun_prop
  have he : ((-1:ℝ) + -1 + cos (π-π*0))/√3 = -3/√3 := by rw [mul_zero,sub_zero,Real.cos_pi];ring
  rw [← he]
  exact (hc.tendsto _).comp h

theorem infimum : bottom weights angles phases = -√3 := by
  have h₁ : -3/√3 ≤ sInf (Set.range g) := by
    apply le_csInf (Set.range_nonempty _)
    rintro _ ⟨x,rfl⟩
    exact (strict x).le
  have bb : BddBelow (Set.range g) := by
    refine ⟨-3/√3,?_⟩
    rintro _ ⟨x,rfl⟩
    exact (strict x).le
  have h₂ : sInf (Set.range g) ≤ -3/√3 :=
    ge_of_tendsto limit (Eventually.of_forall (fun n => csInf_le bb (approached n)))
  change sInf (Set.range g) = _
  rw [le_antisymm h₂ h₁]
  exact (div_eq_iff (by positivity : √(3:ℝ) ≠ 0)).mpr
    (by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)])

theorem no_minimum : ¬∃ x, ∀ y, g x ≤ g y := by
  rintro ⟨x,hx⟩
  apply (strict x).not_ge
  apply ge_of_tendsto limit
  filter_upwards with n
  obtain ⟨y,hy⟩ := approached n
  exact hy ▸ hx y

end NonattainingWave
end
