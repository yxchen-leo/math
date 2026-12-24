module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Analysis.PlanarCosineSums.Hexagon

-- Reorganized for Lean 4.35.0. See NOTICE for sources and credits.

@[expose] public section

/-!
# Maximum over admissible families at each prescribed size

The common three-term example can be padded by zero coefficients without
repeating any direction. This verifies admissibility as well as attainment
of the optimum for every natural number N ≥ 3.
-/

noncomputable section
namespace HexWave.Example
open Real Set OMA.S_mo_209236

def angle {N : ℕ} (i : Fin N) : ℝ :=
  if i.val < 3 then (i.val:ℝ) * π / 3 else π - π / (i.val + 1 : ℝ)

def weight {N : ℕ} (i : Fin N) : ℝ :=
  if i.val < 3 then 1 / √3 else 0

lemma angle_small {N : ℕ} {i : Fin N} (h : i.val < 3) :
    angle i ∈ Icc 0 (2 * π / 3) := by
  rw [angle,ite_eq_left h]
  have hi : (i.val:ℝ) ≤ 2 := by exact_mod_cast (show i.val ≤ 2 by omega)
  exact ⟨by positivity,div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hi pi_pos.le) (by norm_num)⟩

lemma angle_large {N : ℕ} {i : Fin N} (h : ¬i.val < 3) :
    angle i ∈ Ioo (2 * π / 3) π := by
  rw [angle,ite_eq_right h]
  have hi : 4 ≤ (i.val:ℝ) + 1 := by exact_mod_cast (show 4 ≤ i.val + 1 by omega)
  have hq : π / (i.val + 1 : ℝ) ≤ π / 4 :=
    div_le_div_of_nonneg_left pi_pos.le (by norm_num) hi
  exact ⟨by linarith [pi_pos],sub_lt_self _ (by positivity)⟩

lemma angle_mono (N : ℕ) : StrictMono (@angle N) := by
  intro i j hij
  have h : i.val < j.val := hij
  by_cases hj : j.val < 3
  · rw [angle,angle,ite_eq_left (h.trans hj),ite_eq_left hj]
    exact div_lt_div_of_pos_right
      (mul_lt_mul_of_pos_right (by exact_mod_cast h) pi_pos) (by norm_num)
  by_cases hi : i.val < 3
  · exact (angle_small hi).2.trans_lt (angle_large hj).1
  rw [angle,angle,ite_eq_right hi,ite_eq_right hj]
  exact sub_lt_sub_left
    (div_lt_div_of_pos_left pi_pos (by positivity) (by exact_mod_cast Nat.succ_lt_succ h)) _

lemma angles {N : ℕ} (i : Fin N) : angle i ∈ Ico 0 π := by
  by_cases h : i.val < 3
  · exact ⟨(angle_small h).1,(angle_small h).2.trans_lt (by linarith [pi_pos])⟩
  exact ⟨le_trans (by positivity) (angle_large h).1.le, (angle_large h).2⟩

lemma norm_eq (n : ℕ) : ∑ i : Fin (n+3), (weight i)^2 = 1 := by
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ]
  have h2 : 2 % (n+3) = 2 := Nat.mod_eq_of_lt (by omega)
  have hz (i : Fin n) : weight i.succ.succ.succ = 0 := by
    rw [weight,ite_eq_right (by simp)]
  simp only [hz]
  norm_num [weight,h2, div_pow, Real.sq_sqrt]

lemma wave_eq (n : ℕ) : wave (@weight (n+3)) angle (fun _ => 0) = hex := by
  funext z
  rw [wave,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ]
  have h2 : 2 % (n+3) = 2 := Nat.mod_eq_of_lt (by omega)
  have hz (i : Fin n) : weight i.succ.succ.succ = 0 := by
    rw [weight,ite_eq_right (by simp)]
  simp only [hz,zero_mul,Finset.sum_const_zero,add_zero]
  have hcos : cos (2 * π / 3) = -(1 / 2) := by
    rw [show 2*π/3 = π-π/3 by ring,Real.cos_pi_sub,Real.cos_pi_div_three]
  have hsin : sin (2 * π / 3) = √3 / 2 := by
    rw [show 2*π/3 = π-π/3 by ring,Real.sin_pi_sub,Real.sin_pi_div_three]
  norm_num [angle,weight,h2,hex,hcos,hsin,Real.cos_pi_div_three,Real.sin_pi_div_three]
  ring_nf

/-- The actual admissible set when the number of directions is prescribed. -/
def values (N : ℕ) : Set ℝ :=
  {b | ∃ a θ φ : Fin N → ℝ, Function.Injective θ ∧
       (∀ i, θ i ∈ Ico 0 π ∧ φ i ∈ Ico 0 π) ∧
       (∑ i, a i^2) = 1 ∧ bottom a θ φ = b}

/-- An admissible realization of the same hexagonal wave at every prescribed size. -/
theorem realization (N : ℕ) (hN : 3 ≤ N) :
    ∃ a θ φ : Fin N → ℝ, Function.Injective θ ∧
      (∀ i, θ i ∈ Ico 0 π ∧ φ i ∈ Ico 0 π) ∧
      (∑ i, a i^2) = 1 ∧ wave a θ φ = hex := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hN
  rw [Nat.add_comm]
  exact ⟨weight,angle,fun _ => 0,(angle_mono _).injective,
    fun i => ⟨angles i,le_rfl,pi_pos⟩,norm_eq n,wave_eq n⟩

theorem optimum (N : ℕ) (hN : 3 ≤ N) : IsGreatest (values N) (-√3/2) := by
  constructor
  · obtain ⟨a,θ,φ,hi,ht,ha,hw⟩ := realization N hN
    refine ⟨a,θ,φ,hi,ht,ha,?_⟩
    rw [bottom,hw]
    exact HexWave.hex_best.csInf_eq
  rintro _ ⟨a,θ,φ,hθ,hφ,ha,rfl⟩
  exact OMA.S_mo_209236.main.2 N hN a θ φ hθ hφ ha

end HexWave.Example
end
