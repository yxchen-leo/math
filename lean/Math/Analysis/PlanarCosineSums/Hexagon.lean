module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Analysis.PlanarCosineSums.SharpBound

-- Reorganized for Lean 4.35.0. See NOTICE for sources and credits.

@[expose] public section

-- 19. Express the given cosine sum as a real finite wave with mass 2/3.
noncomputable section
namespace HexWave
open Real Set Filter Finset
open scoped Topology

variable {N : ℕ}

def vec (t : ℝ) : Plane := (cos t,sin t)
def allVec (θ : Fin N → ℝ) : Finset Plane := univ.biUnion fun i => orbit (vec (θ i))

lemma vec_unit (t : ℝ) : dot (vec t) (vec t) = 1 := by
  simp only [vec,dot]
  linarith only [Real.sin_sq_add_cos_sq t]

lemma vec_inj {θ : Fin N → ℝ} (hi : Function.Injective θ)
    (ht : ∀ i, θ i ∈ Set.Ico 0 π) : Function.Injective (fun i => vec (θ i)) := by
  intro i j he
  apply hi
  exact Real.strictAntiOn_cos.injOn ⟨(ht i).1,(ht i).2.le⟩
    ⟨(ht j).1,(ht j).2.le⟩ (congrArg Prod.fst he)

lemma vec_neg {θ : Fin N → ℝ} (ht : ∀ i, θ i ∈ Set.Ico 0 π) (i j : Fin N) :
    -vec (θ i) ≠ vec (θ j) := by
  intro eq
  have he : dot (vec (θ i)) (vec (θ j)) = -1 := by rw [← eq,dot_neg,vec_unit]
  have hh : |θ i - θ j| < π := abs_lt.mpr
    ⟨by linarith [(ht i).1,(ht j).2],by linarith [(ht i).2,(ht j).1]⟩
  have h := cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) le_rfl hh
  rw [cos_abs,Real.cos_sub,Real.cos_pi] at h
  exact h.ne he.symm

lemma all_mem (θ : Fin N → ℝ) (i : Fin N) : vec (θ i) ∈ allVec θ :=
  mem_biUnion.mpr ⟨i,mem_univ _,by simp [orbit]⟩

lemma shell_all (θ : Fin N → ℝ) : Shell (allVec θ) where
  unit v hv := by
    obtain ⟨i,_,h⟩ := mem_biUnion.mp hv
    exact orbit_unit (vec_unit (θ i)) h
  neg v hv := by
    obtain ⟨i,_,h⟩ := mem_biUnion.mp hv
    exact mem_biUnion.mpr ⟨i,mem_univ _,orbit_neg h⟩

lemma rot_all (θ : Fin N → ℝ) : ∀ v ∈ allVec θ, rot v ∈ allVec θ := by
  intro v hv
  obtain ⟨i,_,h⟩ := mem_biUnion.mp hv
  refine mem_biUnion.mpr ⟨i,mem_univ _,?_⟩
  simp only [orbit,Finset.mem_insert,Finset.mem_singleton] at h ⊢
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> simp

def pol (a b : ℝ) : ℂ := ↑(a / √3 : ℝ) * Complex.exp (↑b * Complex.I)

def coeff (a θ φ : Fin N → ℝ) : Coefs := fun v =>
  ∑ i, ((if vec (θ i) = v then pol (a i) (φ i) else 0) +
         (if -vec (θ i) = v then star (pol (a i) (φ i)) else 0))

lemma herm_all (a θ φ : Fin N → ℝ) : Herm (allVec θ) (coeff a θ φ) := by
  intro v _
  rw [coeff,coeff,star_sum]
  apply sum_congr rfl
  intro i _
  simp only [star_add,apply_ite (star : ℂ → ℂ),star_star,star_zero,← neg_eq_iff_eq_neg,neg_neg]
  exact add_comm _ _

lemma coeff_vec (a θ φ : Fin N → ℝ) (hi : Function.Injective θ)
    (ht : ∀ i, θ i ∈ Set.Ico 0 π) (i : Fin N) :
    coeff a θ φ (vec (θ i)) = pol (a i) (φ i) := by
  unfold coeff
  rw [sum_eq_single_of_mem i (mem_univ i)]
  · rw [ite_eq_left rfl,ite_eq_right (vec_neg ht i i),add_zero]
  intro j _ hji
  rw [ite_eq_right (show vec (θ j) ≠ vec (θ i) from fun k => hji (vec_inj hi ht k)),
    ite_eq_right (vec_neg ht j i),add_zero]

lemma coeff_use (a θ φ : Fin N → ℝ) (f : Plane → ℂ) :
    ∑ v ∈ allVec θ, coeff a θ φ v * f v =
      ∑ i, (pol (a i) (φ i) * f (vec (θ i)) + star (pol (a i) (φ i)) * f (-vec (θ i))) := by
  simp only [coeff,sum_mul,add_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp only [ite_mul,zero_mul,sum_add_distrib,Finset.sum_ite_eq,ite_eq_left (all_mem θ i),
    ite_eq_left ((shell_all θ).neg _ (all_mem θ i))]

lemma pol_sq (a b : ℝ) : ‖pol a b‖^2 = a^2/3 := by
  simp [pol,div_pow]

lemma mass_all (a θ φ : Fin N → ℝ) (hi : Function.Injective θ)
    (ht : ∀ i, θ i ∈ Set.Ico 0 π) (ha : ∑ i, a i^2 = 1) :
    mass (allVec θ) (coeff a θ φ) = 2/3 := by
  have hc := herm_all a θ φ
  have e := coeff_use a θ φ (fun v => coeff a θ φ (-v))
  have he : (↑(mass (allVec θ) (coeff a θ φ)) : ℂ) =
      ∑ v ∈ allVec θ, coeff a θ φ v * coeff a θ φ (-v) := by
    unfold mass
    rw [Complex.ofReal_sum]
    exact sum_congr rfl fun v hv => (mul_neg_herm hc hv).symm
  apply Complex.ofReal_injective
  rw [he,e]
  calc
    _ = ∑ i, (↑(2/3*a i^2:ℝ) : ℂ) := by
      apply sum_congr rfl
      intro i _
      rw [neg_neg,hc _ (all_mem θ i),coeff_vec a θ φ hi ht,mul_comm (star _),
        ← two_mul,Complex.star_def,Complex.mul_conj']
      have hs := congrArg Complex.ofReal (pol_sq (a i) (φ i))
      push_cast at hs ⊢
      rw [hs]
      ring
    _ = _ := by rw [← Complex.ofReal_sum,← mul_sum,ha,mul_one]

lemma coeff_val (a θ φ : Fin N → ℝ) (z : Plane) :
    val (allVec θ) (coeff a θ φ) z =
      2/√3 * ∑ i, a i * cos (cos (θ i)*z.1 + sin (θ i)*z.2 + φ i) := by
  unfold val spec
  rw [coeff_use a θ φ (fun v => ch v z),Complex.re_sum,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [neg_ch,← star_mul',Complex.add_re,Complex.star_def,Complex.conj_re]
  simp only [pol,mul_assoc,ch,← Complex.exp_add,← add_mul,← Complex.ofReal_add,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    Complex.exp_ofReal_mul_I_re,dot,vec]
  rw [add_comm (φ i)]
  ring

end HexWave
end

-- 20. An actual comparison point, attainment at the optimum and the hexagonal example.
noncomputable section
namespace HexWave
open Real Set Filter Finset
open scoped Topology

open OMA.S_mo_209236

lemma wave_bddBelow {N : ℕ} (a θ φ : Fin N → ℝ) :
    BddBelow (Set.range (wave a θ φ)) := by
  refine ⟨∑ i, -|a i|,?_⟩
  rintro _ ⟨z,rfl⟩
  unfold wave
  apply sum_le_sum
  intro i _
  apply neg_le_of_abs_le
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_left (abs_cos_le_one _) (abs_nonneg _)).trans_eq (mul_one _)

/-- The competitor may have no minimum. Nevertheless one can compare at an
    actual point of the plane, with no loss of ε. -/
theorem exists_point {N : ℕ} (a θ φ : Fin N → ℝ)
    (hi : Function.Injective θ) (ht : ∀ i, θ i ∈ Set.Ico 0 π)
    (ha : ∑ i, a i^2 = 1) :
    ∃ z : ℝ × ℝ, wave a θ φ z ≤ -(√3)/2 := by
  obtain ⟨z,hz⟩ := wave_point (shell_all θ) (rot_all θ) (herm_all a θ φ)
    (mass_all a θ φ hi ht ha)
  refine ⟨z,?_⟩
  rw [coeff_val] at hz
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2 / √3 by positivity)
  rwa [show (2 / √3) * (-√3/2) = (-1:ℝ) by field_simp]

/-- In particular, an optimal lower bound for an individual wave forces
    that wave to have a true minimum at the same level. -/
theorem optimizer_attains {N : ℕ} (a θ φ : Fin N → ℝ)
    (hi : Function.Injective θ) (ht : ∀ i, θ i ∈ Set.Ico 0 π)
    (ha : ∑ i, a i^2 = 1)
    (optimal : ∀ z, -(√3)/2 ≤ wave a θ φ z) :
    IsLeast (Set.range (wave a θ φ)) (-(√3)/2) := by
  obtain ⟨z,hz⟩ := exists_point a θ φ hi ht ha
  refine ⟨⟨z,le_antisymm hz (optimal z)⟩,?_⟩
  rintro _ ⟨y,rfl⟩
  exact optimal y

/-- Every competitor whose infimum is optimal achieves a minimum. -/
theorem inf_eq_implies_minimum {N : ℕ} (a θ φ : Fin N → ℝ)
    (hi : Function.Injective θ) (ht : ∀ i, θ i ∈ Set.Ico 0 π)
    (ha : ∑ i, a i^2 = 1) (he : bottom a θ φ = -(√3)/2) :
    IsLeast (Set.range (wave a θ φ)) (-(√3)/2) := by
  apply HexWave.optimizer_attains a θ φ hi ht ha
  intro z
  rw [← he]
  exact csInf_le (wave_bddBelow a θ φ) (Set.mem_range_self z)

lemma bottom_bound {N : ℕ} (a θ φ : Fin N → ℝ)
    (hi : Function.Injective θ) (ht : ∀ i, θ i ∈ Set.Ico 0 π)
    (ha : ∑ i, a i^2 = 1) : bottom a θ φ ≤ -√3/2 := by
  obtain ⟨z,hz⟩ := exists_point a θ φ hi ht ha
  exact (csInf_le (wave_bddBelow a θ φ) (Set.mem_range_self z)).trans hz

lemma hex_low (z : Plane) : -√3/2 ≤ hex z := by
  let b := z.1/2 + √3*z.2/2
  let d := -z.1/2 + √3*z.2/2
  have h : z.1 = b-d := by unfold b d; ring
  have e : -3/2 ≤ cos z.1 + cos b + cos d := by
    rw [h,Real.cos_sub]
    linarith only [sq_nonneg (1+cos b+cos d),sq_nonneg (sin b+sin d),
      sin_sq_add_cos_sq b,sin_sq_add_cos_sq d]
  apply (le_div_iff₀ (show (0:ℝ)<√3 by positivity)).mpr
  change -√3/2*√3 ≤ cos z.1+cos b+cos d
  linarith only [rt_sq,e]

lemma hex_best : IsLeast (Set.range hex) (-√3/2) := by
  refine ⟨⟨(2*π/3,2*π/√3),?_⟩,?_⟩
  · have hr : 0 < √3 := by positivity
    change (cos (2*π/3)+cos (2*π/3/2+√3*(2*π/√3)/2)+
      cos (-(2*π/3)/2+√3*(2*π/√3)/2))/√3 = _
    rw [show 2*π/3/2+√3*(2*π/√3)/2 = π/3+π by field_simp,
      show -(2*π/3)/2+√3*(2*π/√3)/2 = π-π/3 by field_simp; ring,
      show 2*π/3=π-π/3 by ring,Real.cos_pi_sub,Real.cos_add_pi,Real.cos_pi_div_three]
    apply (div_eq_iff hr.ne').mpr
    linarith only [rt_sq]
  rintro _ ⟨z,rfl⟩
  exact hex_low z

end HexWave
end

namespace OMA.S_mo_209236

theorem main : IsLeast (Set.range hex) (-(Real.sqrt 3)/2) ∧
    ∀ N : ℕ, 3 ≤ N → ∀ a θ φ : Fin N → ℝ,
    Function.Injective θ → (∀ i, θ i ∈ Set.Ico 0 Real.pi ∧ φ i ∈ Set.Ico 0 Real.pi) →
    (∑ i, a i^2) = 1 → bottom a θ φ ≤ -(Real.sqrt 3)/2 := by
  refine ⟨HexWave.hex_best,?_⟩
  intro N _ a θ φ hi ht ha
  exact HexWave.bottom_bound a θ φ hi (fun i => (ht i).1) ha

end OMA.S_mo_209236
