module

public import Math.Library.Analysis.RelativeFredholm
public import Math.Library.Analysis.SpinModel
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

@[expose] public section

/-!
# Spinor estimates and a definite obstruction for the flow problem

This module derives an L⁶ estimate on a coupled system from an unweighted
quadratic identity on dense subspaces. It uses the relative sphere theorem
to bound the real Fredholm index. The final sections show how to deduce
the quadratic identity from a pointwise commutator and Stokes' formula.

The frame conventions are fixed here, including the factor of two in
the self-dual curvature map. We use the max norm on pairs of complex
numbers. In contrast, `dot` is the Euclidean real pairing.

The construction of the geometric and analytic data for an actual
four-manifold is not formalized. The geometric application and its hypotheses
are kept in the separate Math.Support directory. See the companion notes for attribution and scope.
Chen Yanxi (@yxchen-leo) and OpenAI Codex (gpt-6.3-astra).
-/

open Set Filter Topology Module MeasureTheory PinModel Complex
open scoped ENNReal ComplexConjugate
noncomputable section
namespace RelativeSphere
namespace Energy

/-! ## Spinor algebra and Clifford multiplication -/

/-- Real inner product in a unitary spin frame. The ambient norm on
pairs in this file is still the max norm. -/
def dot (v w : Spinor) : ℝ :=
  (v.1 * conj w.1).re + (v.2 * conj w.2).re

def power (v : Spinor) := size v • v

def dPower (v w : Spinor) := size v • w + (2 * dot v w) • v

theorem dot_self (v : Spinor) : dot v v = size v := by
  simp [dot,size,normSq_apply]

theorem dot_symm (v w : Spinor) : dot v w = dot w v := by
  simp [dot]
  ring

theorem dot_add (u v w : Spinor) : dot u (v+w) = dot u v + dot u w := by
  simp [dot]
  ring

theorem dot_smul (u v : Spinor) (r : ℝ) : dot u (r • v) = r * dot u v := by
  simp [dot,real_smul]
  ring

theorem power_positive (v w : Spinor) : 0 ≤ dot w (dPower v w) := by
  rw [dPower,dot_add,dot_smul,dot_smul,dot_self,dot_symm w v]
  have b := mul_nonneg (size_nonneg v) (size_nonneg w)
  nlinarith [sq_nonneg (dot v w)]

theorem hopf_lift (v : Spinor) : PinModel.lift v (hopf v) = power v := by
  refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_)
  all_goals simp [PinModel.lift,hopf,power,size,normSq_apply,real_smul]; ring

theorem potential (v : Spinor) : dot (PinModel.lift v (hopf v)) (power v) = size v ^ 3 := by
  rw [hopf_lift,power,dot_smul,dot_symm,dot_smul,dot_self]
  ring

/-- Clifford multiplication in a pair of half-spin frames. -/
def gamma (a v : Spinor) : Spinor :=
  (a.1*v.1 - conj a.2*v.2, a.2*v.1 + conj a.1*v.2)

def star (a : Spinor) : Spinor := (conj a.1,-a.2)

def variation (a v : Spinor) : Spinor := (1/2:ℝ) • (I • gamma a v)

theorem gamma_star (a u v : Spinor) : dot (gamma a u) v = dot u (gamma (star a) v) := by
  simp [gamma,dot,star]
  ring

theorem gamma_square (a v : Spinor) : gamma (star a) (gamma a v) = size a • v := by
  refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_)
  all_goals simp [gamma,star,size,normSq_apply,real_smul]; ring

theorem clifford (a b v : Spinor) :
    gamma (star a) (gamma b v) + gamma (star b) (gamma a v) = (2 * dot a b) • v := by
  refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_)
  all_goals simp [gamma,star,dot,real_smul]; ring

def cliffordL : Spinor →L[ℝ] Spinor →L[ℝ] Spinor := by
  let g : Spinor →ₗ[ℝ] Spinor →ₗ[ℝ] Spinor := by
    refine LinearMap.mk₂ ℝ variation ?_ ?_ ?_ ?_
    all_goals intros; refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_)
    all_goals simp [variation,gamma,real_smul]; ring
  exact LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp g)

theorem cliffordL_apply (a v : Spinor) : cliffordL a v = variation a v := by
  rfl

def polarized : Spinor →L[ℝ] Spinor →L[ℝ] Triple := by
  let g : Spinor →ₗ[ℝ] Spinor →ₗ[ℝ] Triple := by
    refine LinearMap.mk₂ ℝ lin ?_ ?_ ?_ ?_
    all_goals intros; refine Prod.ext ?_ (Complex.ext ?_ ?_)
    all_goals simp [lin,real_smul]; ring
  exact (1/2:ℝ) • LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp g)

theorem polarized_self (v : Spinor) : polarized v v = hopf v := by
  change (1/2:ℝ) • lin v v = _
  refine Prod.ext ?_ (Complex.ext ?_ ?_)
  all_goals simp [lin,hopf,real_smul,normSq_apply]
  all_goals ring

/-! ## The Hölder exponents -/

theorem holder63 : ENNReal.HolderTriple 6 6 3 := by
  constructor
  have a : (6:ℝ≥0∞)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr (by norm_num)
  have b : (3:ℝ≥0∞)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr (by norm_num)
  apply (ENNReal.toReal_eq_toReal_iff' (ENNReal.add_ne_top.mpr ⟨a,a⟩) b).mp
  rw [ENNReal.toReal_add a a]
  norm_num [ENNReal.toReal_inv]

/-! ## Normed spaces -/

section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
attribute [local instance] holder63

theorem six_ge : Fact (1 ≤ (6:ℝ≥0∞)) := ⟨by norm_num⟩

theorem three_ge : Fact (1 ≤ (3:ℝ≥0∞)) := ⟨by norm_num⟩

end

/-! ## Nonlinearities and the bound from negative curvature -/

section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
attribute [local instance] holder63 six_ge three_ge

abbrev Six (μ : Measure Ω) := Lp Spinor 6 μ
abbrev Three (μ : Measure Ω) := Lp Spinor 3 μ
abbrev Curv (μ : Measure Ω) := Lp Triple 3 μ

def cliff (μ : Measure Ω) : Six μ →L[ℝ] Six μ →L[ℝ] Three μ :=
  cliffordL.holderL μ 6 6 3

def moment (μ : Measure Ω) : Six μ →L[ℝ] Six μ →L[ℝ] Curv μ :=
  polarized.holderL μ 6 6 3

theorem cliff_ae (a v : Six μ) :
    ∀ᵐ x ∂μ, cliff μ a v x = variation (a x) (v x) := by
  exact cliffordL.coeFn_holder (r := 3) a v

theorem moment_ae (v : Six μ) :
    ∀ᵐ x ∂μ, moment μ v v x = hopf (v x) := by
  filter_upwards [polarized.coeFn_holder (r := 3) v v] with x hx
  exact hx.trans (polarized_self _)

theorem six_integrable (v : Six μ) : Integrable (fun x => ‖v x‖ ^ 6) μ := by
  apply MemLp.integrable_norm_pow _ (by decide)
  simpa using (Lp.memLp v)

theorem six_norm (v : Six μ) : ‖v‖ ^ 6 = ∫ x, ‖v x‖^6 ∂μ := by
  have hp : (0:ℝ) ≤ ∫ x, ‖v x‖^6 ∂μ := integral_nonneg fun x => by positivity
  have q := MemLp.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num) (Lp.memLp v)
  norm_num [Real.rpow_ofNat] at q
  rw [Lp.norm_def,q,ENNReal.toReal_ofReal (by positivity)]
  simpa using Real.rpow_inv_natCast_pow hp (by decide : (6:ℕ) ≠ 0)

def potentialTerm (r : ℝ) (v : Spinor) (k : Triple) :=
  r * size v ^ 2 + dot (PinModel.lift v k) (power v)

theorem young {a x : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) :
    3 * a * x ^ 2 ≤ 2 * x ^ 3 + a ^ 3 := by
  have b := mul_nonneg (sq_nonneg (x-a)) (show 0 ≤ 2*x+a by positivity)
  linarith only [b]

theorem size_cubed (v : Spinor) :
    ‖v‖^6 ≤ size v ^ 3 ∧ size v ^ 3 ≤ 8 * ‖v‖^6 := by
  obtain ⟨a,b⟩ := bounds_spin v
  have h := pow_le_pow_left₀ (sq_nonneg _) a 3
  have k := pow_le_pow_left₀ (size_nonneg v) b 3
  rw [← pow_mul] at h
  rw [mul_pow,← pow_mul] at k
  norm_num at h k
  exact ⟨h,k⟩

theorem pointwise (r : ℝ) (v : Spinor) :
    ‖v‖^6 ≤ 3 * potentialTerm r v (hopf v) + (max (-r) 0) ^ 3 := by
  rw [potentialTerm,potential]
  have a := young (le_max_right (-r) 0) (size_nonneg v)
  have d := mul_le_mul_of_nonneg_right (le_max_left (-r) 0) (sq_nonneg (size v))
  linarith only [a,d,(size_cubed v).1]

theorem dominated (r : ℝ) (v : Spinor) :
    ‖potentialTerm r v (hopf v)‖ ≤ 16 * ‖v‖^6 + ‖r‖^3 := by
  rw [potentialTerm,potential,Real.norm_eq_abs,Real.norm_eq_abs]
  have a := young (abs_nonneg r) (size_nonneg v)
  have d := mul_le_mul_of_nonneg_right (le_abs_self r) (sq_nonneg (size v))
  have e := mul_le_mul_of_nonneg_right (neg_le_abs r) (sq_nonneg (size v))
  have u := pow_nonneg (size_nonneg v) 3
  have t := pow_nonneg (abs_nonneg r) 3
  rw [abs_le]
  constructor <;> linarith only [a,d,e,u,t,(size_cubed v).2]

theorem curvature_integrable (s : Lp ℝ 3 μ) :
    Integrable (fun x => ‖s x‖^3) μ := by
  apply MemLp.integrable_norm_pow _ (by decide)
  simpa using Lp.memLp s

theorem negative_integrable (s : Lp ℝ 3 μ) :
    Integrable (fun x => (max (-(s x)) 0)^3) μ := by
  have h : Continuous (fun r : ℝ => (max (-r) 0)^3) := by fun_prop
  apply (curvature_integrable s).mono' (h.comp_aestronglyMeasurable (Lp.aestronglyMeasurable s))
  filter_upwards with x
  have a : 0 ≤ max (-s x) 0 := le_max_right ..
  rw [Real.norm_of_nonneg (pow_nonneg a 3),Real.norm_eq_abs]
  exact pow_le_pow_left₀ a (max_le (neg_le_abs _) (abs_nonneg _)) _

theorem potential_integrable (s : Lp ℝ 3 μ) (v : Six μ) :
    Integrable (fun x => potentialTerm (s x) (v x) (hopf (v x))) μ := by
  have c : Continuous (fun p : ℝ × Spinor => p.1 * size p.2 ^ 2 + size p.2 ^ 3) := by
    unfold size
    fun_prop
  have m := c.comp_aestronglyMeasurable ((Lp.aestronglyMeasurable s).prodMk (Lp.aestronglyMeasurable v))
  have d : AEStronglyMeasurable (fun x => potentialTerm (s x) (v x) (hopf (v x))) μ := by
    simpa only [potentialTerm,potential] using m
  exact (((six_integrable v).const_mul 16).add (curvature_integrable s)).mono' d
    (Filter.Eventually.of_forall fun _ => dominated _ _)

theorem norm_estimate (s : Lp ℝ 3 μ) (v : Six μ)
    (h : (∫ x, potentialTerm (s x) (v x) (hopf (v x)) ∂μ) ≤ 0) :
    ‖v‖^6 ≤ ∫ x, (max (-(s x)) 0)^3 ∂μ := by
  have a := (potential_integrable s v).const_mul 3
  have b := negative_integrable s
  have e := integral_mono_ae (six_integrable v) (a.add b) (Filter.Eventually.of_forall fun x => pointwise _ _)
  rw [six_norm]
  simp only [Pi.add_apply] at e
  rw [integral_add a b,integral_const_mul] at e
  linarith only [e,h]

end

/-! ## The cubic test and its derivative -/

theorem power_expand (v w : Spinor) (t : ℝ) :
    size (v + t • w) = size v + t * (2 * dot v w) + t ^ 2 * size w := by
  simp [dot,size,real_smul,normSq_apply]
  ring

theorem derivative_power (v w : Spinor) :
    HasDerivAt (fun t : ℝ => power (v + t • w)) (dPower v w) 0 := by
  have a : HasDerivAt (fun t : ℝ => size (v + t • w)) (2 * dot v w) 0 := by
    simp_rw [power_expand]
    have e := (((hasDerivAt_id' (0:ℝ)).mul_const (2 * dot v w)).const_add (size v)).add
      (((hasDerivAt_id' (0:ℝ)).pow 2).mul_const (size w))
    simpa [Pi.add_def] using e
  have b : HasDerivAt (fun t : ℝ => v + t • w) w 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const w).const_add v
  change HasDerivAt ((fun t : ℝ => size (v + t • w)) • (fun t : ℝ => v + t • w)) (dPower v w) 0
  simpa [dPower,add_comm] using a.smul b

abbrev Jet := Fin 4 → Spinor

def unit : Fin 4 → Spinor := ![(1,0),(I,0),(0,1),(0,I)]

def dirac (p : Jet) : Spinor := ∑ i, gamma (unit i) (p i)

def gradient (p t : Jet) : ℝ := ∑ i, dot (p i) (t i)

def testJet (v : Spinor) (p : Jet) : Jet := fun i => dPower v (p i)

theorem gradient_nonneg (v : Spinor) (p : Jet) : 0 ≤ gradient p (testJet v p) := by
  exact Finset.sum_nonneg fun i _ => power_positive v (p i)

theorem test_potential (r : ℝ) (v : Spinor) (k : Triple) :
    r * dot v (power v) + dot (PinModel.lift v k) (power v) = potentialTerm r v k := by
  rw [potentialTerm,power,dot_smul,dot_self,sq]

/-! ## Using the test in the integrated formula -/

section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
attribute [local instance] holder63 six_ge three_ge

/-- Evaluation of the polarized integrated Weitzenböck identity on a
test spinor b with covariant derivative t.  The normalization puts the
factor four on both derivative terms. -/
def Identity (s : Lp ℝ 3 μ) (v : Six μ) (k : Curv μ) (F : Three μ)
    (p : Ω → Jet) (b : Ω → Spinor) (t : Ω → Jet) : Prop :=
  4 * (∫ x, dot (F x) (dirac (t x)) ∂μ) =
    4 * (∫ x, gradient (p x) (t x) ∂μ) +
      ∫ x, s x * dot (v x) (b x) + dot (PinModel.lift (v x) (k x)) (b x) ∂μ

def Cubic (s : Lp ℝ 3 μ) (v : Six μ) (k : Curv μ) (F : Three μ) (p : Ω → Jet) : Prop :=
  Identity s v k F p (fun x => power (v x)) (fun x => testJet (v x) (p x))

theorem dirac_vanish {F : Three μ} (h : F = 0) (t : Ω → Jet) :
    (∫ x, dot (F x) (dirac (t x)) ∂μ) = 0 := by
  subst F
  rw [← integral_zero Ω ℝ (μ := μ)]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_zero Spinor 3 μ] with x hx
  rw [hx]
  simp [dot]

theorem cubic_bound {s : Lp ℝ 3 μ} {v : Six μ} {k : Curv μ}
    {F : Three μ} {p : Ω → Jet} (id : Cubic s v k F p)
    (e : k = moment μ v v) (z : F = 0) :
    ‖v‖^6 ≤ ∫ x, (max (-(s x)) 0)^3 ∂μ := by
  apply norm_estimate
  subst k
  unfold Cubic Identity at id
  rw [dirac_vanish z] at id
  have a : 0 ≤ ∫ x, gradient (p x) (testJet (v x) (p x)) ∂μ :=
    integral_nonneg fun _ => gradient_nonneg _ _
  have d : (∫ x, s x * dot (v x) (power (v x)) +
    dot (PinModel.lift (v x) (moment μ v v x)) (power (v x)) ∂μ) =
      ∫ x, potentialTerm (s x) (v x) (hopf (v x)) ∂μ := by
    apply integral_congr_ae
    filter_upwards [moment_ae v] with x hx
    rw [hx,test_potential]
  linarith only [a,d,id]

end

/-! ## Application to a compact perturbation -/

section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
attribute [local instance] holder63 six_ge three_ge
open Fredholm
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
variable {A : V →L[ℝ] Three μ} {B : W ≃L[ℝ] Curv μ}
  {i : V →L[ℝ] Six μ} {j : W →L[ℝ] Six μ}

/-- Analytic data required on the spinor spaces and the Coulomb slice.
The identity is required on arbitrary inputs, before solving the system. -/
structure Data (A : V →L[ℝ] Three μ) (B : W ≃L[ℝ] Curv μ)
    (i : V →L[ℝ] Six μ) (j : W →L[ℝ] Six μ) (s : Lp ℝ 3 μ) : Prop where
  fred : A.IsFredholm
  inj : Function.Injective i
  cmp : IsCompactOperator i.toLinearMap
  cmp' : IsCompactOperator j.toLinearMap
  formula : ∀ v w, ∃ p : Ω → Jet, Cubic s (i v) (B w) (A v + cliff μ (j w) (i v)) p

theorem Data.estimate {s : Lp ℝ 3 μ} (d : Data A B i j s) {x : V × W}
    (h : system A B i j (cliff μ) (moment μ) x = 0) :
    ‖i x.1‖ ^ 6 ≤ ∫ a, (max (-(s a)) 0)^3 ∂μ := by
  obtain ⟨p,a⟩ := d.formula x.1 x.2
  apply cubic_bound a
  · exact sub_eq_zero.mp (congrArg Prod.snd h)
  exact congrArg Prod.fst h

theorem Data.index {s : Lp ℝ 3 μ} (d : Data A B i j s) :
    finrank ℝ A.ker ≤ finrank ℝ ((Three μ) ⧸ A.range) := by
  let D := ∫ a, (max (-(s a)) 0)^3 ∂μ
  apply system_rank A B i j (cliff μ) (moment μ) d.fred d.cmp d.cmp'
    (fun v _ hv => d.inj (hv.trans (map_zero i).symm)) (D := max D 1)
  intro x hx
  have a := d.estimate hx
  rcases le_total ‖i x.1‖ 1 with h|h
  · exact h.trans (le_max_right ..)
  exact (le_self_pow₀ h (by decide : (6:ℕ) ≠ 0)).trans (a.trans (le_max_left ..))

end

/-! ## Continuous linear and bilinear maps on the fibres -/

abbrev dual3 : ℝ≥0∞ := 3 / 2

theorem dual3_ge : Fact (1 ≤ dual3) := by
  constructor
  apply (ENNReal.toReal_le_toReal ENNReal.one_ne_top (by unfold dual3; finiteness)).mp
  norm_num [dual3,ENNReal.toReal_div]

theorem conjugate3 : ENNReal.HolderTriple 3 dual3 1 := by
  apply ENNReal.holderConjugate_iff.mpr
  have a : (3:ℝ≥0∞)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr (by norm_num)
  have b : dual3⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr (by norm_num [dual3])
  apply (ENNReal.toReal_eq_toReal_iff' (ENNReal.add_ne_top.mpr ⟨a,b⟩) ENNReal.one_ne_top).mp
  rw [ENNReal.toReal_add a b]
  norm_num [dual3,ENNReal.toReal_inv,ENNReal.toReal_div]

theorem holder632 : ENNReal.HolderTriple 6 3 2 := by
  constructor
  have a : (6:ℝ≥0∞)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr (by norm_num)
  have b : (3:ℝ≥0∞)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr (by norm_num)
  have c : (2:ℝ≥0∞)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr (by norm_num )
  apply (ENNReal.toReal_eq_toReal_iff' (ENNReal.add_ne_top.mpr ⟨a,b⟩) c).mp
  rw [ENNReal.toReal_add a b]
  norm_num [ENNReal.toReal_inv]

theorem holder62 : ENNReal.HolderTriple 6 2 dual3 := by
  constructor
  have a : (6:ℝ≥0∞)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr (by norm_num)
  have b : (2:ℝ≥0∞)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr (by norm_num)
  have c : (dual3:ℝ≥0∞)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr (by norm_num [dual3])
  apply (ENNReal.toReal_eq_toReal_iff' (ENNReal.add_ne_top.mpr ⟨a,b⟩) c).mp
  rw [ENNReal.toReal_add a b]
  norm_num [dual3,ENNReal.toReal_inv,ENNReal.toReal_div]

theorem holder33 : ENNReal.HolderTriple 3 3 dual3 := by
  constructor
  have a : (3:ℝ≥0∞)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr (by norm_num)
  have b : (3:ℝ≥0∞)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr (by norm_num)
  have c : (dual3:ℝ≥0∞)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr (by norm_num [dual3])
  apply (ENNReal.toReal_eq_toReal_iff' (ENNReal.add_ne_top.mpr ⟨a,b⟩) c).mp
  rw [ENNReal.toReal_add a b]
  norm_num [dual3,ENNReal.toReal_inv,ENNReal.toReal_div]

theorem dot_add_left (u v w : Spinor) : dot (u+v) w = dot u w + dot v w := by
  rw [dot_symm,dot_add,dot_symm w u,dot_symm w v]

theorem dot_smul_left (r : ℝ) (u v : Spinor) : dot (r • u) v = r * dot u v := by
  rw [dot_symm,dot_smul,dot_symm]

def bilinear {A B C : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]
    [FiniteDimensional ℝ A] [FiniteDimensional ℝ B] (f : A → B → C)
    (l : ∀ a b c, f (a+b) c = f a c + f b c) (r : ∀ (k : ℝ) a b, f (k • a) b = k • f a b)
    (m : ∀ a b c, f a (b+c) = f a b + f a c) (n : ∀ (k : ℝ) a b, f a (k • b) = k • f a b) :
    A →L[ℝ] B →L[ℝ] C :=
  LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp (LinearMap.mk₂ ℝ f l r m n))

def dotL : Spinor →L[ℝ] Spinor →L[ℝ] ℝ :=
  bilinear dot dot_add_left dot_smul_left dot_add (fun r x y => dot_smul x y r)

def liftL : Spinor →L[ℝ] Triple →L[ℝ] Spinor := by
  refine bilinear PinModel.lift ?_ ?_ ?_ ?_
  all_goals intros; refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_)
  all_goals simp [PinModel.lift,real_smul]
  all_goals ring

def gradL : Jet →L[ℝ] Jet →L[ℝ] ℝ := by
  refine bilinear gradient ?_ ?_ ?_ ?_
  all_goals intros; simp [gradient,dot_add_left,dot_smul_left,dot_add,dot_smul,Finset.sum_add_distrib,Finset.mul_sum]

def diracL : Jet →L[ℝ] Spinor := by
  refine LinearMap.toContinuousLinearMap ?_
  refine {toFun := dirac, map_add' := ?_, map_smul' := ?_}
  · intro x y
    rw [dirac,dirac,dirac,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp [gamma,mul_add]
    constructor <;> abel
  intro c x
  rw [dirac,dirac,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_)
  all_goals simp [gamma,real_smul]; ring

abbrev Four := Fin 4 → ℝ

def profile (v : Spinor) (p : Jet) : Four := fun k => 2 * dot v (p k)
def combine (v : Spinor) (r : Four) : Jet := fun k => r k • v

def profileL : Spinor →L[ℝ] Jet →L[ℝ] Four := by
  refine bilinear profile ?_ ?_ ?_ ?_
  all_goals intros; funext i; simp [profile,dot_add_left,dot_smul_left,dot_add,dot_smul]
  all_goals ring

def combineL : Spinor →L[ℝ] Four →L[ℝ] Jet := by
  refine bilinear combine ?_ ?_ ?_ ?_
  all_goals intros; funext i; simp only [combine,Pi.add_apply,Pi.smul_apply,smul_eq_mul,smul_add,add_smul,smul_smul]
  all_goals rw [mul_comm]

def scaleL : ℝ →L[ℝ] Spinor →L[ℝ] Spinor := ContinuousLinearMap.lsmul ℝ ℝ
def scaleJet : ℝ →L[ℝ] Jet →L[ℝ] Jet := ContinuousLinearMap.lsmul ℝ ℝ

theorem combine_test (v : Spinor) (p : Jet) :
    scaleJet (dotL v v) p + combineL v (profileL v p) = testJet v p := by
  change dot v v • p + combine v (profile v p) = _
  rw [dot_self]
  rfl

/-! ## Continuous pairings for the weak equation -/

section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
attribute [local instance] holder63 six_ge three_ge dual3_ge conjugate3 holder632 holder62 holder33

abbrev Fields (μ : Measure Ω) := Lp Jet 3 μ
abbrev Test (μ : Measure Ω) := Lp Jet dual3 μ
abbrev Square (μ : Measure Ω) := Lp Spinor 2 μ

def differentiate (v : Six μ) (p : Fields μ) : Test μ :=
  scaleJet.holderL μ 3 3 dual3 (dotL.holderL μ 6 6 3 v v) p +
    combineL.holderL μ 6 2 dual3 v (profileL.holderL μ 6 3 2 v p)

def cube (v : Six μ) : Square μ :=
  scaleL.holderL μ 3 6 2 (dotL.holderL μ 6 6 3 v v) v

def potentialField (s : Lp ℝ 3 μ) (v : Six μ) (k : Curv μ) : Square μ :=
  scaleL.holderL μ 3 6 2 s v + liftL.holderL μ 6 3 2 v k

theorem hold_ae {A B C : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]
    {p q : ℝ≥0∞} (r : ℝ≥0∞) [ENNReal.HolderTriple p q r]
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)]
    (L : A →L[ℝ] B →L[ℝ] C) (f : Lp A p μ) (g : Lp B q μ) :
    ∀ᵐ x ∂μ, L.holderL μ p q r f g x = L (f x) (g x) := by
  exact L.coeFn_holder f g

theorem cube_ae (v : Six μ) : ∀ᵐ x ∂μ, cube v x = power (v x) := by
  filter_upwards [hold_ae 3 dotL v v,
    hold_ae 2 scaleL (dotL.holderL μ 6 6 3 v v) v] with x a b
  unfold cube
  rw [b,a]
  change dot (v x) (v x) • v x = _
  rw [dot_self]
  rfl

theorem test_ae (v : Six μ) (p : Fields μ) :
    ∀ᵐ x ∂μ, differentiate v p x = testJet (v x) (p x) := by
  let f := dotL.holderL μ 6 6 3 v v
  let g := profileL.holderL μ 6 3 2 v p
  filter_upwards [hold_ae 3 dotL v v,hold_ae 2 profileL v p,
    hold_ae dual3 scaleJet f p,hold_ae dual3 combineL v g,
    Lp.coeFn_add (scaleJet.holderL μ 3 3 dual3 f p) (combineL.holderL μ 6 2 dual3 v g)] with x a b d e u
  refine u.trans ?_
  rw [Pi.add_apply,d,e]
  unfold f g
  rw [a,b,combine_test]

theorem potential_ae (s : Lp ℝ 3 μ) (v : Six μ) (k : Curv μ) :
    ∀ᵐ x ∂μ, potentialField s v k x = s x • v x + PinModel.lift (v x) (k x) := by
  filter_upwards [hold_ae 2 scaleL s v,hold_ae 2 liftL v k,
    Lp.coeFn_add (scaleL.holderL μ 3 6 2 s v) (liftL.holderL μ 6 3 2 v k)] with x a b u
  refine u.trans ?_
  rw [Pi.add_apply,a,b]
  rfl

def residual (s : Lp ℝ 3 μ) (v : Six μ) (k : Curv μ) (F : Three μ) (p : Fields μ) : ℝ :=
  4 * dotL.lpPairing μ 3 dual3 F (diracL.compLpL dual3 μ (differentiate v p)) -
    4 * gradL.lpPairing μ 3 dual3 p (differentiate v p) -
    dotL.lpPairing μ 2 2 (potentialField s v k) (cube v)

theorem dirac_term (F : Three μ) (v : Six μ) (p : Fields μ) :
    dotL.lpPairing μ 3 dual3 F (diracL.compLpL dual3 μ (differentiate v p)) =
      ∫ x, dot (F x) (dirac (testJet (v x) (p x))) ∂μ := by
  rw [ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae
  filter_upwards [test_ae v p,diracL.coeFn_compLpL (differentiate v p)] with x hx h
  rw [h,hx]
  rfl

theorem kinetic_term (v : Six μ) (p : Fields μ) :
    gradL.lpPairing μ 3 dual3 p (differentiate v p) =
      ∫ x, gradient (p x) (testJet (v x) (p x)) ∂μ := by
  rw [ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae
  filter_upwards [test_ae v p] with x hx
  rw [hx]
  rfl

theorem curvature_term (s : Lp ℝ 3 μ) (v : Six μ) (k : Curv μ) :
    dotL.lpPairing μ 2 2 (potentialField s v k) (cube v) =
      ∫ x, s x * dot (v x) (power (v x)) +
        dot (PinModel.lift (v x) (k x)) (power (v x)) ∂μ := by
  rw [ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae
  filter_upwards [potential_ae s v k,cube_ae v] with x a b
  rw [a,b]
  change dot (s x • v x + PinModel.lift (v x) (k x)) (power (v x)) = _
  rw [dot_add_left,dot_smul_left]

theorem residual_zero (s : Lp ℝ 3 μ) (v : Six μ) (k : Curv μ) (F : Three μ) (p : Fields μ) :
    residual s v k F p = 0 ↔ Cubic s v k F p := by
  rw [residual,dirac_term,kinetic_term,curvature_term,sub_eq_zero,sub_eq_iff_eq_add']
  rfl

end

/-! ## Extension from a dense subspace -/

section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
attribute [local instance] holder63 six_ge three_ge dual3_ge conjugate3 holder632 holder62 holder33
variable {Z : Type*} [TopologicalSpace Z]

theorem diff_cont {v : Z → Six μ} {p : Z → Fields μ} (hv : Continuous v) (hp : Continuous p) :
    Continuous (fun z => differentiate (v z) (p z)) := by
  unfold differentiate
  fun_prop

theorem cube_cont {v : Z → Six μ} (hv : Continuous v) :
    Continuous (fun z => cube (v z)) := by
  unfold cube
  fun_prop

theorem potential_cont (s : Lp ℝ 3 μ) {v : Z → Six μ} {k : Z → Curv μ}
    (hv : Continuous v) (hk : Continuous k) :
    Continuous (fun z => potentialField s (v z) (k z)) := by
  unfold potentialField
  fun_prop

theorem residual_cont (s : Lp ℝ 3 μ) {v : Z → Six μ} {k : Z → Curv μ}
    {F : Z → Three μ} {p : Z → Fields μ}
    (hv : Continuous v) (hk : Continuous k) (hF : Continuous F) (hp : Continuous p) :
    Continuous (fun z => residual s (v z) (k z) (F z) (p z)) := by
  have t := diff_cont hv hp
  have e := cube_cont hv
  have a := potential_cont s hv hk
  unfold residual
  fun_prop

theorem cubic_of_dense (s : Lp ℝ 3 μ) {v : Z → Six μ} {k : Z → Curv μ}
    {F : Z → Three μ} {p : Z → Fields μ}
    (hv : Continuous v) (hk : Continuous k) (hF : Continuous F) (hp : Continuous p)
    {S : Set Z} (d : Dense S) (test : ∀ z ∈ S, Cubic s (v z) (k z) (F z) (p z)) (z : Z) :
    Cubic s (v z) (k z) (F z) (p z) := by
  rw [← residual_zero]
  have a := isClosed_eq (residual_cont s hv hk hF hp) (continuous_const (y := (0:ℝ)))
  exact closure_minimal (fun x hx => (residual_zero ..).mpr (test x hx)) a (d z)

end

/-! ## Connection variation and covariance -/

def realParts (a : Spinor) : Four := ![a.1.re,a.1.im,a.2.re,a.2.im]

def gauge (a v : Spinor) : Jet := fun i => (realParts a i / 2) • (I • v)

theorem gauge_symbol (a v : Spinor) : dirac (gauge a v) = variation a v := by
  refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_)
  all_goals simp [dirac,gauge,unit,realParts,variation,gamma,real_smul,Fin.sum_univ_four]
  all_goals ring

theorem realParts_add (a b : Spinor) : realParts (a+b) = realParts a + realParts b := by
  funext i
  fin_cases i <;> simp [realParts]

theorem realParts_smul (a : Spinor) (r : ℝ) : realParts (r • a) = r • realParts a := by
  funext i
  fin_cases i <;> simp [realParts,real_smul]

def gaugeL : Spinor →L[ℝ] Spinor →L[ℝ] Jet := by
  refine bilinear gauge ?_ ?_ ?_ ?_
  · intro a b v
    funext i
    simp [gauge,realParts_add,add_div,add_smul]
  · intro r a v
    funext i
    simp [gauge,realParts_smul,mul_div_assoc,smul_smul]
  · intro a v w
    funext i
    simp [gauge,smul_add]
  intro r a v
  funext i
  rw [gauge,Pi.smul_apply,gauge,smul_comm I r,smul_smul,smul_smul,mul_comm]

theorem dot_I (v : Spinor) : dot v (I • v) = 0 := by
  simp [dot]
  ring

theorem test_covariance (a v : Spinor) (p : Jet) :
    testJet v (p + gauge a v) = testJet v p + gauge a (power v) := by
  funext i
  simp only [testJet,dPower,Pi.add_apply,gauge,dot_add,dot_smul,dot_I,mul_zero,add_zero,smul_add,power]
  rw [smul_comm I (size v), smul_comm (realParts a i / 2) (size v)]
  abel

/-! ## The coupled first derivative -/

section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
attribute [local instance] holder63 six_ge three_ge dual3_ge conjugate3 holder632 holder62 holder33

def coupled (p : Fields μ) (a v : Six μ) : Fields μ := p + gaugeL.holderL μ 6 6 3 a v

def slash (p : Fields μ) : Three μ := diracL.compLpL 3 μ p

theorem coupled_ae (p : Fields μ) (a v : Six μ) :
    ∀ᵐ x ∂μ, coupled p a v x = p x + gauge (a x) (v x) := by
  filter_upwards [hold_ae 3 gaugeL a v,Lp.coeFn_add p (gaugeL.holderL μ 6 6 3 a v)] with x h e
  refine e.trans ?_
  rw [Pi.add_apply,h]
  rfl

theorem slash_ae (p : Fields μ) : ∀ᵐ x ∂μ, slash p x = dirac (p x) := by
  exact diracL.coeFn_compLpL p

theorem slash_coupled (p : Fields μ) (a v : Six μ) :
    slash (coupled p a v) = slash p + cliff μ a v := by
  apply Lp.ext
  filter_upwards [slash_ae (coupled p a v),coupled_ae p a v,slash_ae p,
    cliff_ae a v,Lp.coeFn_add (slash p) (cliff μ a v)] with x e h j k u
  rw [e,u,Pi.add_apply,h,j,k]
  change diracL (p x + gauge (a x) (v x)) = _
  rw [map_add]
  exact congrArg (dirac (p x) + ·) (gauge_symbol _ _)

theorem test_coupled {p t : Fields μ} {v b : Six μ}
    (hb : ∀ᵐ x ∂μ, b x = power (v x)) (ht : ∀ᵐ x ∂μ, t x = testJet (v x) (p x))
    (a : Six μ) :
    ∀ᵐ x ∂μ, coupled t a b x = testJet (v x) (coupled p a v x) := by
  filter_upwards [hb,ht,coupled_ae t a b,coupled_ae p a v] with x h k y z
  rw [y,z,h,k,test_covariance]

theorem cubic_of_test {s : Lp ℝ 3 μ} {k : Curv μ} {p t : Fields μ} {a v b : Six μ}
    (hb : ∀ᵐ x ∂μ, b x = power (v x)) (ht : ∀ᵐ x ∂μ, t x = testJet (v x) (p x))
    (eq : Identity s v k (slash (coupled p a v)) (coupled p a v) b (coupled t a b)) :
    Cubic s v k (slash p + cliff μ a v) (coupled p a v) := by
  rw [← slash_coupled]
  unfold Cubic Identity at *
  have u := test_coupled hb ht a
  refine Eq.trans (congrArg (4 * ·) (integral_congr_ae ?_)) (eq.trans ?_)
  · filter_upwards [u] with x h
    rw [h]
  refine congrArg₂ (· + ·) (congrArg (4 * ·) (integral_congr_ae ?_)) (integral_congr_ae ?_)
  · filter_upwards [u] with x h
    rw [h]
  filter_upwards [hb] with x h
  rw [h]

end

/-! ## Pointwise polarization -/

def defects (s : ℝ) (k : Triple) (v b : Spinor) (p t : Jet) : ℝ :=
  4 * dot (dirac p) (dirac t) - 4 * gradient p t -
    (s * dot v b + dot (PinModel.lift v k) b)

theorem lift_hermitian (v b : Spinor) (k : Triple) :
    dot (PinModel.lift v k) b = dot (PinModel.lift b k) v := by
  simp [dot,PinModel.lift]
  ring

theorem defects_symm (s : ℝ) (k : Triple) (v b : Spinor) (p t : Jet) :
    defects s k v b p t = defects s k b v t p := by
  have g : gradient p t = gradient t p := Finset.sum_congr rfl fun i _ => dot_symm _ _
  rw [defects,defects,g,lift_hermitian,dot_symm v b,dot_symm (dirac p)]

theorem defects_add (s : ℝ) (k : Triple) (u v b : Spinor) (d p t : Jet) :
    defects s k u (v+b) d (p+t) = defects s k u v d p + defects s k u b d t := by
  have a : dirac (p+t) = dirac p + dirac t := map_add diracL p t
  have e : gradient d (p+t) = gradient d p + gradient d t := map_add (gradL d) p t
  rw [defects,defects,defects,a,e,dot_add,dot_add,dot_add]
  ring

theorem defects_double (s : ℝ) (k : Triple) (v b : Spinor) (p t : Jet) :
    defects s k (v+b) (v+b) (p+t) (p+t) =
      defects s k v v p p + defects s k b b t t + 2 * defects s k v b p t := by
  rw [defects_add,defects_symm s k (v+b) v,defects_symm s k (v+b) b,defects_add,defects_add,defects_symm s k b v]
  ring

/-! ## Polarization after integration -/

section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
attribute [local instance] holder63 six_ge three_ge dual3_ge conjugate3 holder632 holder62 holder33
variable [IsFiniteMeasure μ]

theorem curvature_L1 (s : Lp ℝ 3 μ) (k : Curv μ) (v b : Six μ) :
    Integrable (fun x => s x * dot (v x) (b x) + dot (PinModel.lift (v x) (k x)) (b x)) μ := by
  have a := (Lp.memLp b).mono_exponent (show (2:ℝ≥0∞) ≤ 6 by norm_num)
  have e := dotL.memLp_of_bilin 1 (Lp.memLp (potentialField s v k)) a
  apply (memLp_one_iff_integrable.mp e).congr
  filter_upwards [potential_ae s v k] with x h
  rw [h]
  change dot (s x • v x + PinModel.lift (v x) (k x)) (b x) = _
  rw [dot_add_left,dot_smul_left]

theorem kinetic_L1 (p t : Fields μ) :
    Integrable (fun x => gradient (p x) (t x)) μ := by
  exact (gradL.memLp_of_bilin dual3 (Lp.memLp p) (Lp.memLp t)).integrable dual3_ge.out

theorem dirac_L1 (p t : Fields μ) :
    Integrable (fun x => dot (dirac (p x)) (dirac (t x))) μ := by
  have b := (dotL.memLp_of_bilin dual3 (Lp.memLp (slash p)) (Lp.memLp (slash t))).integrable dual3_ge.out
  apply b.congr
  filter_upwards [slash_ae p,slash_ae t] with x hx ht
  rw [hx,ht]
  rfl

theorem defects_L1 (s : Lp ℝ 3 μ) (k : Curv μ) (v b : Six μ) (p t : Fields μ) :
    Integrable (fun x => defects (s x) (k x) (v x) (b x) (p x) (t x)) μ := by
  exact (((dirac_L1 p t).const_mul 4).sub ((kinetic_L1 p t).const_mul 4)).sub (curvature_L1 s k v b)

def defect (s : Lp ℝ 3 μ) (k : Curv μ) (v b : Six μ) (p t : Fields μ) :=
  ∫ x, defects (s x) (k x) (v x) (b x) (p x) (t x) ∂μ

theorem defect_zero (s : Lp ℝ 3 μ) (k : Curv μ) (v b : Six μ) (p t : Fields μ) :
    defect s k v b p t = 0 ↔ Identity s v k (slash p) p b t := by
  have z : (∫ x, dot (slash p x) (dirac (t x)) ∂μ) = ∫ x, dot (dirac (p x)) (dirac (t x)) ∂μ := by
    apply integral_congr_ae
    filter_upwards [slash_ae p] with x h
    rw [h]
  unfold Identity defect defects
  have d := (dirac_L1 p t).const_mul 4
  have e := (kinetic_L1 p t).const_mul 4
  have w := integral_sub (d.sub e) (curvature_L1 s k v b)
  simp only [Pi.sub_apply] at w
  rw [z,w,integral_sub d e,integral_const_mul,integral_const_mul,sub_eq_zero,sub_eq_iff_eq_add']

theorem defect_double (s : Lp ℝ 3 μ) (k : Curv μ) (v b : Six μ) (p t : Fields μ) :
    defect s k (v+b) (v+b) (p+t) (p+t) =
      defect s k v v p p + defect s k b b t t + 2 * defect s k v b p t := by
  unfold defect
  rw [← integral_const_mul 2,← integral_add (defects_L1 ..) (defects_L1 ..)]
  have z := integral_add ((defects_L1 s k v v p p).add (defects_L1 s k b b t t))
    ((defects_L1 s k v b p t).const_mul 2)
  simp only [Pi.add_apply] at z
  rw [← z]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_add v b,Lp.coeFn_add p t] with x a e
  rw [a,e,Pi.add_apply,Pi.add_apply,defects_double]

theorem polarize {s : Lp ℝ 3 μ} {k : Curv μ} {v b : Six μ} {p t : Fields μ}
    (h : defect s k v v p p = 0) (a : defect s k b b t t = 0)
    (e : defect s k (v+b) (v+b) (p+t) (p+t) = 0) :
    Identity s v k (slash p) p b t := by
  rw [defect_double,h,a] at e
  exact (defect_zero ..).mp (by linarith only [e])

end

/-! ## Linearity for a fixed connection -/

section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
attribute [local instance] holder63 six_ge three_ge dual3_ge conjugate3 holder632 holder62 holder33

theorem coupled_add (p t : Fields μ) (a v b : Six μ) :
    coupled (p+t) a (v+b) = coupled p a v + coupled t a b := by
  unfold coupled
  rw [map_add,add_add_add_comm]

end

/-! ## Data on smooth classes -/

section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
attribute [local instance] holder63 six_ge three_ge dual3_ge conjugate3 holder632 holder62 holder33
variable [IsFiniteMeasure μ]
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
variable {G : V →L[ℝ] Fields μ} {B : W ≃L[ℝ] Curv μ}
  {i : V →L[ℝ] Six μ} {j : W →L[ℝ] Six μ}

def diracMap (G : V →L[ℝ] Fields μ) : V →L[ℝ] Three μ :=
  (diracL.compLpL 3 μ).comp G

/-- Elementary dense-domain hypotheses. The formula is an unweighted
quadratic integral identity on the dense classes S and T. -/
structure Core (G : V →L[ℝ] Fields μ) (B : W ≃L[ℝ] Curv μ)
    (i : V →L[ℝ] Six μ) (j : W →L[ℝ] Six μ) (s : Lp ℝ 3 μ)
    (S : Submodule ℝ V) (T : Set W) : Prop where
  fred : (diracMap G).IsFredholm
  inj : Function.Injective i
  cmp : IsCompactOperator i.toLinearMap
  cmp' : IsCompactOperator j.toLinearMap
  dense : Dense (S : Set V)
  dense' : Dense T
  chain : ∀ v ∈ S, ∃ b ∈ S, (∀ᵐ x ∂μ, i b x = power (i v x)) ∧
    ∀ᵐ x ∂μ, G b x = testJet (i v x) (G v x)
  diagonal : ∀ v ∈ S, ∀ w ∈ T, defect s (B w) (i v) (i v)
    (coupled (G v) (j w) (i v)) (coupled (G v) (j w) (i v)) = 0

end

/-! ## Deriving the index inequality from a dense subspace -/

section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
attribute [local instance] holder63 six_ge three_ge dual3_ge conjugate3 holder632 holder62 holder33
variable [IsFiniteMeasure μ]
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
variable {G : V →L[ℝ] Fields μ} {B : W ≃L[ℝ] Curv μ}
  {i : V →L[ℝ] Six μ} {j : W →L[ℝ] Six μ}
variable {s : Lp ℝ 3 μ} {S : Submodule ℝ V} {T : Set W}

theorem Core.cubic_on (h : Core G B i j s S T) {v : V} (hv : v ∈ S) {w : W} (hw : w ∈ T) :
    Cubic s (i v) (B w) (diracMap G v + cliff μ (j w) (i v)) (coupled (G v) (j w) (i v)) := by
  obtain ⟨b,hb,a,u⟩ := h.chain v hv
  apply cubic_of_test a u
  have e := h.diagonal _ (S.add_mem hv hb) w hw
  rw [map_add,map_add,coupled_add] at e
  exact polarize (h.diagonal v hv w hw) (h.diagonal b hb w hw) e

theorem Core.data (h : Core G B i j s S T) : Data (diracMap G) B i j s := by
  refine ⟨h.fred,h.inj,h.cmp,h.cmp',?_⟩
  intro v w
  refine ⟨coupled (G v) (j w) (i v),?_⟩
  have a : Continuous (fun z : V × W => i z.1) := i.continuous.comp continuous_fst
  have b : Continuous (fun z : V × W => B z.2) := B.continuous.comp continuous_snd
  have u : Continuous (fun z : V × W => diracMap G z.1 + cliff μ (j z.2) (i z.1)) := by fun_prop
  have c : Continuous (fun z : V × W => coupled (G z.1) (j z.2) (i z.1)) := by unfold coupled; fun_prop
  exact cubic_of_dense s a b u c (h.dense.prod h.dense') (fun z hz => h.cubic_on hz.1 hz.2) (v,w)

theorem Core.index (h : Core G B i j s S T) :
    finrank ℝ (diracMap G).ker ≤ finrank ℝ (Three μ ⧸ (diracMap G).range) := by
  exact h.data.index

end

/-! ## Deriving the pointwise curvature identity -/

abbrev Hess := Fin 4 → Jet
abbrev DJ := Fin 4 → Four
abbrev ThreeR := Fin 3 → ℝ
abbrev Block := Fin 3 → ThreeR

/-- Components of the real current in an orthonormal coframe. -/
def current (v : Spinor) (p : Jet) : Four :=
  fun i => dot (gamma (unit i) v) (dirac p) - dot v (p i)

/-- Covariant derivative of the current in a normal frame. -/
def currentJet (v : Spinor) (p : Jet) (H : Hess) : DJ :=
  fun i => current (p i) p + current v (H i)

def div4 (a : DJ) : ℝ := ∑ i, a i i
def tr3 (a : Block) : ℝ := ∑ i, a i i

theorem dot_sum (v : Jet) (b : Spinor) :
    dot (∑ i, v i) b = ∑ i, dot (v i) b := by
  rw [Fin.sum_univ_four,Fin.sum_univ_four]
  simp only [dot_add_left]

theorem div_current (v : Spinor) (p : Jet) (H : Hess) :
    div4 (currentJet v p H) =
      dot (dirac p) (dirac p) - gradient p p + ∑ i, current v (H i) i := by
  simp only [div4,currentJet,Pi.add_apply,Finset.sum_add_distrib]
  congr 1
  simp only [current,Finset.sum_sub_distrib,gradient]
  exact congrArg (· - ∑ i, dot (p i) (p i)) (dot_sum (fun i => gamma (unit i) (p i)) (dirac p)).symm

/-- Twice the coefficients in the self-dual basis
01+23, 02−13, 03+12 of the alternated tensor. -/
def plusPart {E : Type*} [AddCommGroup E] (h : Fin 4 → Fin 4 → E) : Fin 3 → E :=
  ![h 0 1 - h 1 0 + (h 2 3 - h 3 2), h 0 2 - h 2 0 - (h 1 3 - h 3 1),
    h 0 3 - h 3 0 + (h 1 2 - h 2 1)]

def U (v : Spinor) : Spinor := (I*v.1,-I*v.2)
def V₀ (v : Spinor) : Spinor := (-v.2,v.1)
def W₀ (v : Spinor) : Spinor := (I*v.2,I*v.1)

def contraction (v : Spinor) (q : Fin 3 → Spinor) :=
  dot v (U (q 0) + V₀ (q 1) + W₀ (q 2))

theorem current_contract (v : Spinor) (H : Hess) :
    ∑ i, current v (H i) i = contraction v (plusPart H) := by
  simp [current,dirac,unit,dot,gamma,Fin.sum_univ_four,contraction,plusPart,U,V₀,W₀]
  ring

/-- The self-dual part of a traceless unitary curvature endomorphism. -/
def su (r : ThreeR) (v : Spinor) :=
  r 0 • U v + r 1 • V₀ v + r 2 • W₀ v

def curvatureJet (R : Block) (v : Spinor) : Fin 3 → Spinor :=
  fun i => su (R i) v

def twistJet (f : ThreeR) (v : Spinor) : Fin 3 → Spinor :=
  fun i => (f i / 2) • (I • v)

/-- Normalization of the real one-form curvature in the moment coordinates. -/
def encode (f : ThreeR) : Triple :=
  (2 * f 0, 2 * ((f 2 : ℂ) + I * f 1))

theorem contraction_add (v : Spinor) (q t : Fin 3 → Spinor) :
    contraction v (q+t) = contraction v q + contraction v t := by
  simp [contraction,U,V₀,W₀,dot]
  ring

theorem curvature_trace (v : Spinor) (R : Block) :
    contraction v (curvatureJet R v) = -tr3 R * dot v v := by
  simp [contraction,curvatureJet,su,U,V₀,W₀,dot,tr3,Fin.sum_univ_three,real_smul]
  ring

theorem twist_moment (v : Spinor) (f : ThreeR) :
    -4 * contraction v (twistJet f v) = dot (PinModel.lift v (encode f)) v := by
  have a (r : ℝ) (z : ℂ) : ((r/2 : ℝ) • z).re = r/2 * z.re := Complex.smul_re ..
  have b (r : ℝ) (z : ℂ) : ((r/2 : ℝ) • z).im = r/2 * z.im := Complex.smul_im ..
  simp [contraction,twistJet,U,V₀,W₀,dot,encode,PinModel.lift,a,b,-Complex.real_smul]
  ring

theorem local_identity (R : Block) (f : ThreeR) (v : Spinor) (p : Jet) (H : Hess)
    (h : plusPart H = curvatureJet R v + twistJet f v) :
    defects (4 * tr3 R) (encode f) v v p p = 4 * div4 (currentJet v p H) := by
  rw [div_current,current_contract,h,contraction_add,curvature_trace,defects,← twist_moment]
  ring

/-- Second derivative for ∇ + (i/2)a, with d the full first derivative of a. -/
def twisted (H : Hess) (p : Jet) (v a : Spinor) (d : DJ) : Hess :=
  fun r t => H r t + (d r t / 2) • (I • v) +
    (realParts a t / 2) • (I • p r) + (realParts a r / 2) • (I • p t) -
    (realParts a r * realParts a t / 4) • v

theorem twisted_commute (H : Hess) (p : Jet) (v a : Spinor) (d : DJ) (r t : Fin 4) :
    twisted H p v a d r t - twisted H p v a d t r =
      H r t - H t r + ((d r t - d t r) / 2) • (I • v) := by
  unfold twisted
  rw [mul_comm (realParts a t) (realParts a r),sub_div,sub_smul]
  abel

theorem twisted_plus (H : Hess) (p : Jet) (v a : Spinor) (d : DJ) :
    plusPart (twisted H p v a d) = plusPart H + twistJet (plusPart d) v := by
  funext i
  fin_cases i <;> simp [plusPart,twisted_commute,twistJet,sub_div,add_div,sub_smul,add_smul]
  all_goals abel

/-! ## Divergence and the quadratic identity -/

section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
attribute [local instance] holder63 six_ge three_ge dual3_ge conjugate3 holder632 holder62 holder33

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
variable {G : V →L[ℝ] Fields μ} {B : W ≃L[ℝ] Curv μ}
  {i : V →L[ℝ] Six μ} {j : W →L[ℝ] Six μ}

/-- The current and its derivative formed from untwisted jets and the
one-form variable. The choice of representatives only matters a.e. -/
def flux (v : Spinor) (p : Jet) (a : Spinor) :=
  current v (p + gauge a v)

def fluxJet (v : Spinor) (p : Jet) (a : Spinor) (H : Hess) (d : DJ) :=
  currentJet v (p + gauge a v) (twisted H p v a d)

theorem integrate_current (s : Lp ℝ 3 μ) (k : Curv μ) (v a : Six μ) (p : Fields μ)
    (R : Ω → Block) (H : Ω → Hess) (d : Ω → DJ)
    (hs : ∀ᵐ x ∂μ, s x = 4 * tr3 (R x))
    (hH : ∀ᵐ x ∂μ, plusPart (H x) = curvatureJet (R x) (v x))
    (hd : ∀ᵐ x ∂μ, k x = encode (plusPart (d x)))
    (h : ∫ x, div4 (fluxJet (v x) (p x) (a x) (H x) (d x)) ∂μ = 0) :
    defect s k v v (coupled p a v) (coupled p a v) = 0 := by
  unfold defect
  refine Eq.trans (integral_congr_ae ?_) ((integral_const_mul 4
    (fun x => div4 (fluxJet (v x) (p x) (a x) (H x) (d x)))).trans ?_)
  · filter_upwards [hs,hH,hd,coupled_ae p a v] with x es eH ed r
    rw [es,ed,r]
    exact local_identity _ _ _ _ _ ((twisted_plus ..).trans (by rw [eH]))
  rw [h,mul_zero]

end

/-! ## A sufficient criterion in terms of jets -/

section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
attribute [local instance] holder63 six_ge three_ge dual3_ge conjugate3 holder632 holder62 holder33

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
variable {G : V →L[ℝ] Fields μ} {B : W ≃L[ℝ] Curv μ}
  {i : V →L[ℝ] Six μ} {j : W →L[ℝ] Six μ}

/-- The smoothness requirement is given by a predicate on a vector
field and its covariant derivative. A chart criterion is given separately.
Everything involving the spin bundle remains an explicit hypothesis. -/
structure Jets (G : V →L[ℝ] Fields μ) (B : W ≃L[ℝ] Curv μ)
    (i : V →L[ℝ] Six μ) (j : W →L[ℝ] Six μ) (s : Lp ℝ 3 μ)
    (S : Submodule ℝ V) (T : Set W)
    (P : (Ω → Four) → (Ω → DJ) → Prop)
    (R : Ω → Block) (H : V → Ω → Hess) (d : W → Ω → DJ) : Prop where
  fred : (diracMap G).IsFredholm
  inj : Function.Injective i
  cmp : IsCompactOperator i.toLinearMap
  cmp' : IsCompactOperator j.toLinearMap
  dense : Dense (S : Set V)
  dense' : Dense T
  chain : ∀ v ∈ S, ∃ b ∈ S, (∀ᵐ x ∂μ, i b x = power (i v x)) ∧
    ∀ᵐ x ∂μ, G b x = testJet (i v x) (G v x)
  trace : ∀ᵐ x ∂μ, s x = 4 * tr3 (R x)
  commute : ∀ v ∈ S, ∀ᵐ x ∂μ, plusPart (H v x) = curvatureJet (R x) (i v x)
  curl : ∀ w ∈ T, ∀ᵐ x ∂μ, B w x = encode (plusPart (d w x))
  regular : ∀ v ∈ S, ∀ w ∈ T,
    P (fun x => flux (i v x) (G v x) (j w x))
      (fun x => fluxJet (i v x) (G v x) (j w x) (H v x) (d w x))

theorem Jets.core {s : Lp ℝ 3 μ} {S : Submodule ℝ V} {T : Set W}
    {P : (Ω → Four) → (Ω → DJ) → Prop}
    {R : Ω → Block} {H : V → Ω → Hess} {d : W → Ω → DJ}
    (h : Jets G B i j s S T P R H d)
    (stokes : ∀ J D, P J D → ∫ x, div4 (D x) ∂μ = 0) :
    Core G B i j s S T := by
  refine ⟨h.fred,h.inj,h.cmp,h.cmp',h.dense,h.dense',h.chain,?_⟩
  intro v hv w hw
  exact integrate_current s (B w) (i v) (j w) (G v) R (H v) (d w) h.trace
    (h.commute v hv) (h.curl w hw) (stokes _ _ (h.regular v hv w hw))

end

end Energy
end RelativeSphere
end
