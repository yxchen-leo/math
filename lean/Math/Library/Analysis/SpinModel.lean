module

public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.NormNum
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.Deriv.Linear
public import Mathlib.Tactic.Module
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.GroupTheory.Perm.Sign

@[expose] public section

/-!
# Orbits, transverse equations and oriented continuation

The first part proves the local theorem on ℂ². The second solves the
auxiliary equation on a Banach space, shifts the extra kernel onto the
cokernel and counts the regular solution classes. The third derives the
signed endpoint formula for compact spaces covered by oriented arcs.

In the last part the irreducible classes are paired by a quaternionic
action. Theorem PinModel.Count.orientation deduces positivity of a
multiplier from the local equations and continuation data. The compact
moduli spaces, gauge slices, transversality away from the reducible, and
orientation transport in Seiberg-Witten theory are not constructed here.
The theorem is conditional on these inputs in its geometric application.

Motivated by §2 of Morgan and Szabó, *Homotopy K3 surfaces and mod 2
Seiberg-Witten invariants*, Math. Res. Lett. 4 (1997), 17–21.
Chen Yanxi (@yxchen-leo) and OpenAI Codex (gpt-6.3-astra).
-/

open Complex Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace PinModel

/-! ## Fibres of the Hopf map -/

abbrev Spinor := ℂ × ℂ
abbrev Triple := ℝ × ℂ

def size (q : Spinor) : ℝ := normSq q.1 + normSq q.2

def lenSq (x : Triple) : ℝ := x.1 ^ 2 + normSq x.2

def hopf (q : Spinor) : Triple := (normSq q.1 - normSq q.2, 2 * q.1 * conj q.2)

def J (q : Spinor) : Spinor := (-conj q.2,conj q.1)

/-- Two spinors differ by a phase of modulus one. -/
def SamePhase (q r : Spinor) : Prop := ∃ z : ℂ, normSq z = 1 ∧ r = z • q

theorem size_nonneg (q : Spinor) : 0 ≤ size q :=
  add_nonneg (normSq_nonneg _) (normSq_nonneg _)

theorem size_zero (q : Spinor) : size q = 0 ↔ q = 0 := by
  rw [size,add_eq_zero_iff_of_nonneg (normSq_nonneg _) (normSq_nonneg _),normSq_eq_zero,normSq_eq_zero]
  exact ⟨fun h => Prod.ext h.1 h.2,fun e => by rw [e]; exact ⟨rfl,rfl⟩⟩

theorem lenSq_zero (x : Triple) : lenSq x = 0 ↔ x = 0 := by
  rw [lenSq,add_eq_zero_iff_of_nonneg (sq_nonneg _) (normSq_nonneg _),sq_eq_zero_iff,normSq_eq_zero]
  exact ⟨fun h => Prod.ext h.1 h.2,fun e => by rw [e]; exact ⟨rfl,rfl⟩⟩

theorem hopf_norm (q : Spinor) : lenSq (hopf q) = size q ^ 2 := by
  simp only [lenSq,hopf,size,normSq_mul,normSq_conj]
  rw [show normSq 2 = 4 by norm_num [normSq_apply]]
  ring

theorem hopf_zero (q : Spinor) : hopf q = 0 ↔ q = 0 := by
  rw [← lenSq_zero,hopf_norm,sq_eq_zero_iff,size_zero]

theorem hopf_J (q : Spinor) : hopf (J q) = -hopf q := by
  refine Prod.ext ?_ ?_
  · simp [hopf,J,sub_eq_add_neg]
  · simp [hopf,J,mul_comm,mul_assoc]

theorem J_sq (q : Spinor) : J (J q) = -q := by
  exact Prod.ext (by simp [J]) (by simp [J])

theorem hopf_phase (q : Spinor) {z : ℂ} (hz : normSq z = 1) : hopf (z • q) = hopf q := by
  refine Prod.ext ?_ ?_
  · simp [hopf,normSq_mul,hz]
  change 2 * (z * q.1) * conj (z*q.2) = 2*q.1 * conj q.2
  rw [map_mul]
  calc
    _ = (z * conj z) * (2*q.1 * conj q.2) := by ring
    _ = _ := by rw [Complex.mul_conj,hz,ofReal_one,one_mul]

theorem phase_of_normSq {a b : ℂ} (h : normSq a = normSq b) :
    ∃ z : ℂ, normSq z = 1 ∧ b = z*a := by
  by_cases ha : a = 0
  · rw [ha,normSq_zero] at h
    exact ⟨1,by simp,by rw [ha,mul_zero]; exact normSq_eq_zero.mp h.symm⟩
  exact ⟨b/a,by rw [normSq_div,← h,div_self (normSq_pos.mpr ha).ne'],(div_mul_cancel₀ b ha).symm⟩

theorem hopf_components {q r : Spinor} (h : hopf q = hopf r) :
    normSq q.1 = normSq r.1 ∧ normSq q.2 = normSq r.2 ∧
    q.1 * conj q.2 = r.1 * conj r.2 := by
  have hs := congrArg lenSq h
  rw [hopf_norm,hopf_norm] at hs
  have sz : size q = size r := by nlinarith [size_nonneg q,size_nonneg r]
  have H : normSq q.1 - normSq q.2 = normSq r.1 - normSq r.2 := congrArg Prod.fst h
  unfold size at sz
  refine ⟨by linarith,by linarith,?_⟩
  have e : 2*q.1 * conj q.2 = 2*r.1 * conj r.2 := congrArg Prod.snd h
  rw [mul_assoc,mul_assoc] at e
  exact mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0) e

theorem hopf_orbit (q r : Spinor) : hopf q = hopf r ↔ SamePhase q r := by
  constructor
  · intro h
    obtain ⟨a,b,_⟩ := hopf_components h
    by_cases e : q.1 = 0
    · obtain ⟨z,hz,D⟩ := phase_of_normSq b
      have w : r.1 = 0 := normSq_eq_zero.mp (a.symm.trans (normSq_eq_zero.mpr e))
      exact ⟨z,hz,Prod.ext (by change r.1 = z*q.1; rw [w,e,mul_zero]) D⟩
    obtain ⟨z,hz,D⟩ := phase_of_normSq a
    have hn : r.1 ≠ 0 := normSq_pos.mp ((normSq_pos.mpr e).trans_eq a)
    have E := (hopf_components (h.symm.trans (hopf_phase q hz).symm)).2.2
    change r.1 * conj r.2 = z*q.1 * conj (z*q.2) at E
    rw [← D] at E
    exact ⟨z,hz,Prod.ext D ((starRingEnd ℂ).injective (mul_left_cancel₀ hn E))⟩
  rintro ⟨z,hz,rfl⟩
  exact (hopf_phase q hz).symm

theorem J_free {q : Spinor} (h : q ≠ 0) : ¬ SamePhase q (J q) := by
  intro e
  have u := (hopf_orbit _ _).mpr e
  rw [hopf_J] at u
  apply h
  rw [← hopf_zero]
  have w : (2:ℝ) • hopf q = 0 := by rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr u
  exact (smul_eq_zero.mp w).resolve_left (by norm_num)

theorem hopf_chart {t a : ℝ} {z : ℂ} (ha : 0 < a)
    (E : normSq z = 4 * a * a * (a*a - t)) :
    hopf (a,conj (z/(2*(a:ℂ)))) = (t,z) := by
  refine Prod.ext ?_ ?_
  · change normSq ↑a - normSq (conj (z/(2*(a:ℂ)))) = t
    rw [normSq_conj,normSq_div,normSq_mul,normSq_ofReal,show normSq 2 = 4 by norm_num [normSq_apply],E]
    field_simp
    ring
  change 2*(a:ℂ)*conj (conj (z/(2*(a:ℂ)))) = z
  rw [starRingEnd_apply,starRingEnd_apply,star_star]
  exact mul_div_cancel₀ _ (by exact mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr ha.ne'))

theorem surjective_hopf : Function.Surjective hopf := by
  rintro ⟨t,z⟩
  let R := Real.sqrt (t^2 + normSq z)
  have hn : 0 ≤ R := Real.sqrt_nonneg _
  have hR : R^2 = t^2 + normSq z := Real.sq_sqrt (add_nonneg (sq_nonneg _) (normSq_nonneg _))
  rcases lt_or_ge 0 (R+t) with hp | hp
  · let a := Real.sqrt ((R+t)/2)
    have ha : 0 < a := Real.sqrt_pos.mpr (half_pos hp)
    have h : a*a = (R+t)/2 := Real.mul_self_sqrt (half_pos hp).le
    refine ⟨_, hopf_chart (t := t) (z := z) ha ?_⟩
    rw [mul_assoc (4:ℝ) a a,h]
    nlinarith
  have ht : t ≤ 0 := by linarith
  have z0 : z = 0 := normSq_eq_zero.mp (by nlinarith [normSq_nonneg z,mul_nonpos_of_nonneg_of_nonpos hn hp])
  refine ⟨(0,(Real.sqrt (-t):ℂ)),?_⟩
  rw [z0]
  exact Prod.ext (by simp [hopf,normSq_ofReal,Real.mul_self_sqrt (neg_nonneg.mpr ht)]) (by simp [hopf])

/-! ## Quadratic maps and the two symmetries -/

section Quadratic

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
variable {Q : QuadraticMap ℝ Spinor V}

def Pin (Q : QuadraticMap ℝ Spinor V) : Prop :=
  (∀ x, Q (I • x) = Q x) ∧ (∀ x, Q (J x) = -Q x)

theorem Pin.polar_I (h : Pin Q) (x y : Spinor) :
    Q.polarBilin (I • x) (I • y) = Q.polarBilin x y := by
  simp only [QuadraticMap.polarBilin_apply_apply,QuadraticMap.polar,← smul_add,h.1]

theorem Pin.skew (h : Pin Q) (x y : Spinor) :
    Q.polarBilin (I • x) y = -Q.polarBilin x (I • y) := by
  have a := h.polar_I x (I • y)
  rw [smul_smul,I_mul_I,neg_one_smul,map_neg] at a
  exact neg_eq_iff_eq_neg.mp a

theorem csplit (z : ℂ) (x : Spinor) :
    z • x = z.re • x + z.im • (I • x) := by
  refine Prod.ext ?_ ?_
  · change z*x.1 = z.re • x.1 + z.im • (I * x.1)
    rw [real_smul,real_smul,← mul_assoc,← add_mul,re_add_im]
  change z*x.2 = z.re • x.2 + z.im • (I * x.2)
  rw [real_smul,real_smul,← mul_assoc,← add_mul,re_add_im]

theorem Pin.balance (h : Pin Q) (z : ℂ) (x y : Spinor) :
    Q.polarBilin (z • x) y = Q.polarBilin x (conj z • y) := by
  rw [csplit,csplit (conj z),conj_re,conj_im]
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,h.skew,neg_smul,smul_neg,map_neg]

theorem Pin.scale (h : Pin Q) (z : ℂ) (x : Spinor) :
    Q (z • x) = normSq z • Q x := by
  have a := h.balance z x (z • x)
  rw [smul_smul,mul_comm (conj z),Complex.mul_conj] at a
  have b : (normSq z:ℂ) • x = normSq z • x :=
    Prod.ext (real_smul.symm) (real_smul.symm)
  rw [b,map_smul (Q.polarBilin x) (normSq z),
    QuadraticMap.polarBilin_apply_apply,QuadraticMap.polar_self,QuadraticMap.polarBilin_apply_apply,QuadraticMap.polar_self] at a
  apply smul_right_injective V (by norm_num : (2:ℝ) ≠ 0)
  simpa [two_smul,smul_add] using a

def axis : Spinor := (1,0)
def other : Spinor := (0,1)

def coeff (Q : QuadraticMap ℝ Spinor V) : Triple →ₗ[ℝ] V :=
  (LinearMap.fst ℝ ℝ ℂ).smulRight (Q axis) +
    (1/2:ℝ) • (Q.polarBilin axis).comp
      ((LinearMap.inr ℝ ℂ ℂ).comp
        (conjCLE.toLinearEquiv.toLinearMap.comp (LinearMap.snd ℝ ℝ ℂ)))

theorem Pin.expand (h : Pin Q) (q : Spinor) :
    Q q = (normSq q.1 - normSq q.2) • Q axis + Q.polarBilin axis ((conj q.1 * q.2) • other) := by
  have e : q.1 • axis + q.2 • other = q := by exact Prod.ext (by simp [axis,other]) (by simp [axis,other])
  have f : Q other = -Q axis := by rw [← h.2]; congr 1; simp [J,other,axis]
  have a := QuadraticMap.map_add Q (q.1 • axis) (q.2 • other)
  rw [e,h.scale,h.scale,f,← QuadraticMap.polarBilin_apply_apply,h.balance,smul_smul] at a
  rw [sub_smul,sub_eq_add_neg]
  simpa only [smul_neg] using a

theorem Pin.factor (h : Pin Q) (q : Spinor) : Q q = coeff Q (hopf q) := by
  change Q q = (normSq q.1 - normSq q.2) • Q axis +
    (1/2:ℝ) • Q.polarBilin axis (0,conj (2*q.1*conj q.2))
  rw [h.expand q]
  congr 1
  have e : ((0,conj (2*q.1*conj q.2)) : Spinor) = (2:ℝ) • ((conj q.1 * q.2) • other) := by
    refine Prod.ext (by simp [other]) ?_
    simp [other,real_smul,mul_assoc,map_ofNat]
  rw [e,map_smul (Q.polarBilin axis) (2:ℝ),smul_smul,one_div,inv_mul_cancel₀ (by norm_num : (2:ℝ) ≠ 0),one_smul]

theorem factor_unique (h : Pin Q) :
    ∃! A : Triple →ₗ[ℝ] V, ∀ q, Q q = A (hopf q) := by
  refine ⟨coeff Q,h.factor,?_⟩
  intro A hA
  refine LinearMap.ext fun t => ?_
  obtain ⟨q,rfl⟩ := surjective_hopf t
  exact (hA q).symm.trans (h.factor q)

theorem pin_iff_factor : Pin Q ↔ ∃ A : Triple →ₗ[ℝ] V, ∀ q, Q q = A (hopf q) := by
  refine ⟨fun h => (factor_unique h).exists,?_⟩
  rintro ⟨A,hA⟩
  exact ⟨fun q => by rw [hA,hA,hopf_phase _ normSq_I],fun q => by rw [hA,hA,hopf_J,map_neg]⟩

end Quadratic

/-! ## Perturbing the quadratic part -/

theorem shift {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (A : Module.End ℝ E) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t ∈ Set.Ioo 0 δ, ∃ F : E ≃ₗ[ℝ] E, ∀ x, F x = A x + t • x := by
  obtain ⟨t,ht,he⟩ := ((Set.Ioo_infinite hδ).sdiff (Module.End.finite_hasEigenvalue (-A))).nonempty
  let F := A + t • LinearMap.id
  have hi : Function.Injective F := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    by_contra h
    apply he
    refine Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr ?_,h⟩
    change A x + t • x = 0 at hx
    change -(A x) = t • x
    exact neg_eq_of_add_eq_zero_right hx
  exact ⟨t,ht,LinearEquiv.ofBijective F ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩,fun _ => rfl⟩

theorem Pin.perturb {Q : QuadraticMap ℝ Spinor Triple} (h : Pin Q)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ t ∈ Set.Ioo 0 δ, ∃ F : Triple ≃ₗ[ℝ] Triple, ∀ q, Q q + t • hopf q = F (hopf q) := by

  obtain ⟨t,ht,F,hF⟩ := shift (coeff Q) hδ
  refine ⟨t,ht,F,fun q => ?_⟩
  rw [h.factor,hF]

theorem Pin.single_orbit {Q : QuadraticMap ℝ Spinor Triple} (h : Pin Q)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ t ∈ Set.Ioo 0 δ, ∀ y : Triple, ∃ q : Spinor,
      (q = 0 ↔ y = 0) ∧ ∀ r, Q r + t • hopf r = y ↔ SamePhase q r := by
  obtain ⟨t,ht,F,hF⟩ := h.perturb hδ
  refine ⟨t,ht,?_⟩
  intro y
  obtain ⟨q,hq⟩ := surjective_hopf (F.symm y)
  have E : F (hopf q) = y := by rw [hq,F.apply_symm_apply]
  refine ⟨q,?_,fun r => ?_⟩
  · rw [← hopf_zero,hq,map_eq_zero_iff _ F.symm.injective]
  rw [hF,← E,F.injective.eq_iff,eq_comm,hopf_orbit]

/-! ## The differential and a right inverse -/

def lin (q v : Spinor) : Triple :=
  (2 * ((v.1 * conj q.1).re - (v.2 * conj q.2).re),
    2 * (v.1 * conj q.2 + q.1 * conj v.2))

def lift (q : Spinor) (x : Triple) : Spinor :=
  (x.1 * q.1 + x.2 * q.2, conj x.2 * q.1 - x.1 * q.2)

def vertical (q v : Spinor) : ℝ :=
  (v.1 * conj q.1 + v.2 * conj q.2).im

theorem lin_lift (q : Spinor) (x : Triple) :
    lin q (lift q x) = (2 * size q) • x := by
  refine Prod.ext ?_ (Complex.ext ?_ ?_)
  all_goals simp [lin, lift, size, normSq_apply, real_smul]; ring

theorem lift_lin (q v : Spinor) :
    lift q (lin q v) = (2 * size q) • v - (2 * vertical q v) • (I • q) := by
  refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_)
  all_goals simp [lin, lift, vertical, size, normSq_apply, real_smul]; ring

theorem hopf_expand (q v : Spinor) (t : ℝ) :
    hopf (q + t • v) = hopf q + t • lin q v + t^2 • hopf v := by
  refine Prod.ext ?_ (Complex.ext ?_ ?_)
  all_goals simp [lin, hopf, normSq_apply, real_smul, pow_two]; ring

theorem smooth_hopf : ContDiff ℝ ⊤ hopf := by
  unfold hopf
  simp only [normSq_apply, ← reCLM_apply, ← imCLM_apply, ← conjCLE_apply]
  fun_prop

theorem hasDeriv_line (q v : Spinor) :
    HasDerivAt (fun t : ℝ => hopf (q + t • v)) (lin q v) 0 := by
  have h := hasDerivAt_id' (0:ℝ)
  simp only [hopf_expand]
  simpa using (((hasDerivAt_const (0:ℝ) (hopf q)).fun_add (h.smul_const (lin q v))).fun_add
    ((h.fun_pow 2).smul_const (hopf v)))

theorem dhopf (q v : Spinor) :
    fderiv ℝ hopf q v = lin q v := by
  have h : HasDerivAt (fun t : ℝ => q + t • v) v 0 := by
    simpa using (hasDerivAt_const (0:ℝ) q).fun_add ((hasDerivAt_id' (0:ℝ)).smul_const v)
  have f : HasFDerivAt hopf (fderiv ℝ hopf q) (q + (0:ℝ) • v) := by
    simpa using ((smooth_hopf.differentiable (by simp)) q).hasFDerivAt
  exact (HasFDerivAt.comp_hasDerivAt (l := hopf) (f := fun t : ℝ => q + t • v) 0 f h).unique (hasDeriv_line q v)

theorem regular {q : Spinor} (hq : q ≠ 0) : Function.Surjective (fderiv ℝ hopf q) := by
  intro x
  have h : 2 * size q ≠ 0 := mul_ne_zero two_ne_zero (mt (size_zero q).mp hq)
  refine ⟨(2 * size q)⁻¹ • lift q x, ?_⟩
  rw [map_smul, dhopf, lin_lift, inv_smul_smul₀ h]

theorem phase_direction (q : Spinor) : fderiv ℝ hopf q (I • q) = 0 := by
  rw [dhopf]
  refine Prod.ext ?_ (Complex.ext ?_ ?_)
  all_goals simp [lin]
  all_goals ring

theorem kernel {q : Spinor} (hq : q ≠ 0) (v : Spinor) :
    fderiv ℝ hopf q v = 0 ↔ ∃ t : ℝ, v = t • (I • q) := by
  constructor
  · intro h
    rw [dhopf] at h
    have e := lift_lin q v
    rw [h,show lift q 0 = 0 by simp [lift],eq_comm,sub_eq_zero] at e
    refine ⟨(2 * size q)⁻¹ * (2 * vertical q v), ?_⟩
    rw [mul_smul,← e, inv_smul_smul₀ (mul_ne_zero two_ne_zero (mt (size_zero q).mp hq))]
  rintro ⟨t,rfl⟩
  rw [map_smul,phase_direction,smul_zero]

theorem Pin.regular_model {Q : QuadraticMap ℝ Spinor Triple} (h : Pin Q)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ t ∈ Set.Ioo 0 δ, ∀ y : Triple, y ≠ 0 → ∃ q : Spinor,
      (∀ r, Q r + t • hopf r = y ↔ SamePhase q r) ∧
        Function.Surjective (fderiv ℝ (fun r => Q r + t • hopf r) q) := by
  obtain ⟨t,ht,F,hF⟩ := h.perturb hδ
  refine ⟨t,ht,?_⟩
  intro y hy
  obtain ⟨q,hq⟩ := surjective_hopf (F.symm y)
  have E : F (hopf q) = y := by rw [hq,F.apply_symm_apply]
  have hn : q ≠ 0 := by
    rintro rfl
    exact hy (by rw [← E,(hopf_zero _).mpr rfl,map_zero])
  refine ⟨q,fun r => ?_,?_⟩
  · rw [hF,← E,F.injective.eq_iff,eq_comm,hopf_orbit]
  have A : HasFDerivAt hopf (fderiv ℝ hopf q) q := ((smooth_hopf.differentiable (by simp)) q).hasFDerivAt
  have B := F.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp q A
  have eq : (fun r => Q r + t • hopf r) = F.toContinuousLinearEquiv.toContinuousLinearMap ∘ hopf := funext hF
  rw [eq,B.fderiv]
  exact F.surjective.comp (regular hn)

/-! ## Estimating distances modulo phases -/

theorem bounds_spin (q : Spinor) : ‖q‖^2 ≤ size q ∧ size q ≤ 2 * ‖q‖^2 := by
  rw [Prod.norm_def, size,normSq_eq_norm_sq,normSq_eq_norm_sq]
  rcases le_total ‖q.1‖ ‖q.2‖ with h|h
  · rw [max_eq_right h]
    constructor <;> nlinarith [norm_nonneg q.1]
  rw [max_eq_left h]
  constructor <;> nlinarith [norm_nonneg q.2]

theorem bounds_three (x : Triple) : ‖x‖^2 ≤ lenSq x ∧ lenSq x ≤ 2 * ‖x‖^2 := by
  rw [Prod.norm_def, lenSq,normSq_eq_norm_sq,← sq_abs x.1,Real.norm_eq_abs]
  rcases le_total |x.1| ‖x.2‖ with h|h
  · rw [max_eq_right h]
    constructor <;> nlinarith [abs_nonneg x.1]
  rw [max_eq_left h]
  constructor <;> nlinarith [norm_nonneg x.2]

def herm (q r : Spinor) : ℂ := q.1 * conj r.1 + q.2 * conj r.2

theorem align (q r : Spinor) :
    ∃ z : ℂ, normSq z = 1 ∧ herm (z • r) q = ↑‖herm r q‖ := by
  have h : normSq (herm r q) = normSq (↑‖herm r q‖) := by
    simp [normSq_eq_norm_sq]
  obtain ⟨z,hz,e⟩ := phase_of_normSq h
  refine ⟨z,hz,?_⟩
  rw [e]
  simp [herm,mul_add,mul_assoc]

theorem size_diff (q r : Spinor) :
    size (q - r) = size q + size r - 2 * (herm r q).re := by
  simp [size, herm, normSq_apply]
  ring

theorem hopf_diff (q r : Spinor) :
    lenSq (hopf q - hopf r) = (size q + size r)^2 - 4 * normSq (herm r q) := by
  simp [lenSq, hopf, size, herm, normSq_apply]
  ring

theorem size_phase (r : Spinor) {z : ℂ} (hz : normSq z = 1) :
    size (z • r) = size r := by
  simp [size,normSq_mul,hz]

theorem norm_phase (r : Spinor) {z : ℂ} (hz : normSq z = 1) :
    ‖z • r‖ = ‖r‖ := by
  rw [norm_smul,show ‖z‖ = 1 by rw [Complex.norm_def,hz,Real.sqrt_one],one_mul]

theorem aligned_identity (q r : Spinor) {a : ℝ} (ha : herm r q = ↑a) :
    lenSq (hopf q - hopf r) = (size q + size r + 2*a) * size (q-r) := by
  rw [hopf_diff,size_diff,ha,ofReal_re]
  simp [normSq_apply]
  ring

theorem quotient_estimate (q r : Spinor) :
    ∃ z : ℂ, normSq z = 1 ∧
      max ‖q‖ ‖r‖ * ‖q - z • r‖ ≤ 2 * ‖hopf q - hopf r‖ := by
  obtain ⟨z,hz,e⟩ := align q r
  refine ⟨z,hz,?_⟩
  have b : (max ‖q‖ ‖r‖)^2 ≤ size q + size (z • r) + 2 * ‖herm r q‖ := by
    rw [size_phase r hz]
    rcases le_total ‖q‖ ‖r‖ with h|h
    · rw [max_eq_right h]
      linarith [(bounds_spin r).1,size_nonneg q,norm_nonneg (herm r q)]
    rw [max_eq_left h]
    linarith [(bounds_spin q).1,size_nonneg r,norm_nonneg (herm r q)]
  have a := mul_le_mul b (bounds_spin (q-z • r)).1 (sq_nonneg _) ((sq_nonneg _).trans b)
  rw [← mul_pow,← aligned_identity q (z • r) e,hopf_phase r hz] at a
  exact le_of_sq_le_sq (by nlinarith [(bounds_three (hopf q - hopf r)).2]) (by positivity)

/-! ## Vanishing of the two-jet and strict differentiability on the quotient -/

/-- Invariance and vanishing two-jet at the fixed spinor. -/
structure Remainder (R : Spinor → Triple) : Prop where
  phase : ∀ q : Spinor, ∀ z : ℂ, normSq z = 1 → R (z • q) = R q
  zero : R 0 = 0
  diff : ∀ᶠ q in 𝓝 0, DifferentiableAt ℝ R q
  first : HasFDerivAt R (0 : Spinor →L[ℝ] Triple) 0
  second : HasFDerivAt (fderiv ℝ R) (0 : Spinor →L[ℝ] (Spinor →L[ℝ] Triple)) 0

def rep (y : Triple) : Spinor := (surjective_hopf y).choose

theorem hopf_rep (y : Triple) : hopf (rep y) = y := (surjective_hopf y).choose_spec

theorem rep_zero : rep 0 = 0 := (hopf_zero _).mp (hopf_rep _)

theorem rep_small {δ : ℝ} (hδ : 0 < δ) {y : Triple} (hy : ‖y‖ < δ^2 / 2) :
    ‖rep y‖ < δ := by
  have h := (bounds_three (hopf (rep y))).2
  rw [hopf_norm,hopf_rep] at h
  have e : size (rep y) < δ^2 := by
    nlinarith [norm_nonneg y, sq_nonneg (δ^2),mul_pos (sub_pos.mpr hy) (show 0 < δ^2/2 + ‖y‖ by positivity)]
  nlinarith [(bounds_spin (rep y)).1, norm_nonneg (rep y)]

theorem Remainder.small_derivative {R : Spinor → Triple} (h : Remainder R)
    {c : ℝ} (hc : 0 < c) :
    ∀ᶠ q in 𝓝 0, ‖fderiv ℝ R q‖ ≤ c * ‖q‖ := by
  have e := Asymptotics.isLittleO_iff.mp (hasFDerivAt_iff_isLittleO.mp h.second) hc
  simpa [h.first.fderiv] using e

theorem Remainder.respects {R : Spinor → Triple} (h : Remainder R) (q : Spinor) :
    R (rep (hopf q)) = R q := by
  obtain ⟨z,hz,eq⟩ := (hopf_orbit q _).mp (hopf_rep _).symm
  rw [eq,h.phase q z hz]

theorem Remainder.estimate {R : Spinor → Triple} (h : Remainder R)
    {c : ℝ} (hc : 0 < c) :
    ∃ δ > 0, ∀ q r : Spinor, ‖q‖ < δ → ‖r‖ < δ →
      ‖R q - R r‖ ≤ c * ‖hopf q - hopf r‖ := by
  obtain ⟨δ,hδ,hb⟩ := Metric.eventually_nhds_iff.mp (h.diff.and (h.small_derivative (half_pos hc)))
  refine ⟨δ,hδ,?_⟩
  intro q r hq hr
  obtain ⟨z,hz,he⟩ := quotient_estimate q r
  let m := max ‖q‖ ‖r‖
  have b : ∀ u ∈ Metric.closedBall (0:Spinor) m, DifferentiableAt ℝ R u ∧ ‖fderiv ℝ R u‖ ≤ c/2 * m := by
    intro u hu
    rw [Metric.mem_closedBall,dist_zero_right] at hu
    have a := hb (y := u) (by rw [dist_zero_right]; exact lt_of_le_of_lt hu (max_lt hq hr))
    exact ⟨a.1,a.2.trans (mul_le_mul_of_nonneg_left hu (by positivity))⟩
  have e := (convex_closedBall (0:Spinor) m).norm_image_sub_le_of_norm_fderiv_le
    (fun u hu => (b u hu).1) (fun u hu => (b u hu).2)
    (x := z • r) (y := q)
    (by rw [Metric.mem_closedBall,dist_zero_right,norm_phase r hz]; exact le_max_right _ _)
    (by rw [Metric.mem_closedBall,dist_zero_right]; exact le_max_left _ _)
  rw [h.phase r z hz,mul_assoc] at e
  exact e.trans ((mul_le_mul_of_nonneg_left he (half_pos hc).le).trans_eq (by ring))

theorem Remainder.strict {R : Spinor → Triple} (h : Remainder R) :
    HasStrictFDerivAt (R ∘ rep) (0 : Triple →L[ℝ] Triple) 0 := by
  rw [hasStrictFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨δ,hδ,hb⟩ := h.estimate hc
  apply Metric.eventually_nhds_iff.mpr
  refine ⟨δ^2 / 2,by positivity,?_⟩
  rintro ⟨x,y⟩ hxy
  change dist (x,y) (0 : Triple × Triple) < _ at hxy
  rw [dist_zero_right,Prod.norm_def,max_lt_iff] at hxy
  have e := hb _ _ (rep_small hδ hxy.1) (rep_small hδ hxy.2)
  simpa [hopf_rep] using e

/-! ## Regularity away from the origin -/

def model (A : Triple ≃L[ℝ] Triple) (R : Spinor → Triple) (q : Spinor) : Triple :=
  A (hopf q) + R q

def descend (A : Triple ≃L[ℝ] Triple) (R : Spinor → Triple) (x : Triple) : Triple :=
  A x + R (rep x)

theorem Remainder.descent {R : Spinor → Triple} (h : Remainder R)
    (A : Triple ≃L[ℝ] Triple) (q : Spinor) :
    descend A R (hopf q) = model A R q := by
  rw [descend,model,h.respects]

theorem Remainder.descend_deriv {R : Spinor → Triple} (h : Remainder R)
    (A : Triple ≃L[ℝ] Triple) :
    HasStrictFDerivAt (descend A R) (A : Triple →L[ℝ] Triple) 0 := by
  have e := A.hasStrictFDerivAt.add h.strict
  rw [add_zero] at e
  exact e

theorem size_lift (q : Spinor) (x : Triple) :
    size (lift q x) = size q * lenSq x := by
  simp [lift, size, lenSq, normSq_apply]
  ring

theorem norm_lift (q : Spinor) (x : Triple) :
    ‖lift q x‖ ≤ 2 * ‖q‖ * ‖x‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  refine (bounds_spin _).1.trans ?_
  rw [size_lift]
  have hx := (bounds_three x).2
  exact (mul_le_mul (bounds_spin q).2 hx
    ((sq_nonneg _).trans (bounds_three x).1) (by positivity)).trans_eq (by ring)

def liftMap (q : Spinor) : Triple →ₗ[ℝ] Spinor := by
  refine { toFun := lift q, map_add' := ?_, map_smul' := ?_ }
  · intro x y
    apply Prod.ext <;> simp [lift] <;> ring
  intro c x
  apply Prod.ext <;> simp [lift,real_smul] <;> ring

theorem Remainder.model_deriv {R : Spinor → Triple} (A : Triple ≃L[ℝ] Triple)
    {q : Spinor} (hd : DifferentiableAt ℝ R q) (x : Triple) :
    fderiv ℝ (model A R) q (liftMap q x) =
      (2 * size q) • A x + fderiv ℝ R q (lift q x) := by
  have e := (A.hasFDerivAt.comp q ((smooth_hopf.differentiable (by simp)) q).hasFDerivAt).add hd.hasFDerivAt
  change fderiv ℝ ((A ∘ hopf) + R) q (lift q x) = _
  rw [e.fderiv,add_apply,ContinuousLinearMap.comp_apply,dhopf,lin_lift,map_smul]
  rfl

theorem Remainder.tiny {R : Spinor → Triple} (h : Remainder R)
    (C : ℝ) (hc : 0 ≤ C) : ∀ᶠ q in 𝓝 0, q ≠ 0 → C * ‖fderiv ℝ R q‖ < ‖q‖ := by
  filter_upwards [h.small_derivative (show 0 < (C+1)⁻¹ by positivity)] with q hq
  intro hn
  have b : C * (C + 1)⁻¹ < 1 := by
    rw [← div_eq_mul_inv,div_lt_one (by positivity)]
    linarith
  refine (mul_le_mul_of_nonneg_left hq hc).trans_lt ?_
  rw [← mul_assoc]
  exact mul_lt_of_lt_one_left (norm_pos_iff.mpr hn) b

theorem model_regular (A : Triple ≃L[ℝ] Triple) {R : Spinor → Triple} {q : Spinor}
    (hd : DifferentiableAt ℝ R q) (hs : ‖A.symm.toContinuousLinearMap‖ * ‖fderiv ℝ R q‖ < ‖q‖) :
    Function.Surjective (fderiv ℝ (model A R) q) := by
  let L := (fderiv ℝ (model A R) q).toLinearMap.comp (liftMap q)
  suffices Function.Surjective L by
    intro x
    obtain ⟨y,hy⟩ := this x
    exact ⟨liftMap q y,hy⟩
  apply LinearMap.surjective_of_injective
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  change fderiv ℝ (model A R) q (liftMap q x) = 0 at hx
  rw [Remainder.model_deriv A hd] at hx
  by_contra hn
  have hq := lt_of_le_of_lt (by positivity : 0 ≤ ‖A.symm.toContinuousLinearMap‖ * ‖fderiv ℝ R q‖) hs
  have e := congrArg A.symm (eq_neg_of_add_eq_zero_left hx)
  rw [map_smul,A.symm_apply_apply,map_neg] at e
  have d := congrArg norm e
  rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (by norm_num) (size_nonneg q)),norm_neg] at d
  let B := A.symm.toContinuousLinearMap
  have b := (B.le_opNorm (fderiv ℝ R q (lift q x))).trans
    (mul_le_mul_of_nonneg_left ((fderiv ℝ R q).le_opNorm _ |>.trans
      (mul_le_mul_of_nonneg_left (norm_lift q x) (norm_nonneg _))) (norm_nonneg _))
  have v : 2 * size q * ‖x‖ ≤ ‖B‖ * (‖fderiv ℝ R q‖ * (2 * ‖q‖ * ‖x‖)) := d.le.trans b
  have w : ‖B‖ * ‖fderiv ℝ R q‖ * (2 * ‖q‖ * ‖x‖) < ‖q‖ * (2 * ‖q‖ * ‖x‖) := mul_lt_mul_of_pos_right hs (by positivity)
  have u := mul_le_mul_of_nonneg_right (bounds_spin q).1 (norm_nonneg x)
  linarith

theorem Remainder.regular_near {R : Spinor → Triple} (h : Remainder R)
    (A : Triple ≃L[ℝ] Triple) :
    ∀ᶠ q in 𝓝 0, q ≠ 0 → Function.Surjective (fderiv ℝ (model A R) q) := by
  filter_upwards [h.diff,h.tiny _ (norm_nonneg A.symm.toContinuousLinearMap)] with q hd hq
  exact fun hn => model_regular A hd (hq hn)

theorem hopf_small {δ : ℝ} (hδ : 0 < δ) {q : Spinor} (hy : ‖hopf q‖ < δ^2 / 2) :
    ‖q‖ < δ := by
  obtain ⟨z,hz,e⟩ := (hopf_orbit q _).mp (hopf_rep _).symm
  have b := rep_small hδ hy
  rwa [e, norm_phase q hz] at b

/-! ## Local inversion on the quotient -/

theorem Remainder.local_inverse {R : Spinor → Triple} (h : Remainder R)
    (A : Triple ≃L[ℝ] Triple) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ρ > 0, ρ ≤ δ ∧ Set.InjOn (descend A R) (Metric.ball 0 ρ) ∧
      descend A R '' Metric.ball 0 ρ ∈ 𝓝 0 := by
  have a := h.descend_deriv A
  obtain ⟨u,hu,hi⟩ := Metric.eventually_nhds_iff_ball.mp a.eventually_left_inverse
  let ρ := min δ u
  have hp : 0 < ρ := lt_min hδ hu
  refine ⟨ρ,hp,min_le_left _ _,?_,?_⟩
  · have b : Metric.ball (0 : Triple) ρ ⊆ Metric.ball 0 u := Metric.ball_subset_ball (min_le_right _ _)
    intro x hx y hy e
    exact (hi x (b hx)).symm.trans ((congrArg (a.localInverse _ _ _) e).trans (hi y (b hy)))
  have hm := image_mem_map (m := descend A R) (Metric.ball_mem_nhds (0 : Triple) hp)
  rw [a.map_nhds_eq_of_equiv, show descend A R 0 = 0 by rw [descend,rep_zero,h.zero,map_zero,add_zero]] at hm
  exact hm

/-- Inside the invariant neighborhood with Hopf radius ρ, a nonzero target has
one full orbit of solutions and all its points are regular. -/
def RegularOrbit (F : Spinor → Triple) (ρ : ℝ) (y : Triple) : Prop :=
  ∃ q : Spinor, q ≠ 0 ∧ ‖hopf q‖ < ρ ∧
    (∀ r : Spinor, ‖hopf r‖ < ρ → (F r = y ↔ SamePhase q r)) ∧
    ∀ r : Spinor, SamePhase q r → Function.Surjective (fderiv ℝ F r)

theorem Remainder.local_orbit {R : Spinor → Triple} (h : Remainder R)
    (A : Triple ≃L[ℝ] Triple) {U : Set Spinor} (hU : U ∈ 𝓝 0) :
    ∃ ρ > 0, {q : Spinor | ‖hopf q‖ < ρ} ⊆ U ∧
      (∀ q : Spinor, ‖hopf q‖ < ρ → (model A R q = 0 ↔ q = 0)) ∧
      ∀ᶠ y in 𝓝 0, y ≠ 0 → RegularOrbit (model A R) ρ y := by
  obtain ⟨δ,hδ,hb⟩ := Metric.eventually_nhds_iff.mp ((h.regular_near A).and (eventually_mem_set.mpr hU))
  obtain ⟨ρ,hρ,hρδ,hi,hm⟩ := h.local_inverse A (show 0 < δ^2/2 by positivity)
  have b (q : Spinor) (e : ‖hopf q‖ < ρ) := hb (y := q) (by rw [dist_zero_right]; exact hopf_small hδ (e.trans_le hρδ))
  have H (q : Spinor) (e : ‖hopf q‖ < ρ) : hopf q ∈ Metric.ball (0:Triple) ρ := by rwa [Metric.mem_ball,dist_zero_right]
  have z : descend A R 0 = 0 := by rw [descend,rep_zero,h.zero,map_zero,add_zero]
  refine ⟨ρ,hρ,fun q e => (b q e).2,?_,?_⟩
  · intro q hq
    rw [← h.descent A,← hopf_zero]
    exact ⟨fun e => hi (H q hq) (Metric.mem_ball_self hρ) (e.trans z.symm),fun e => by rw [e,z]⟩
  filter_upwards [hm] with y hy
  intro hn
  obtain ⟨x,hx,rfl⟩ := hy
  have xn : x ≠ 0 := fun e => hn (by rw [e,z])
  refine ⟨rep x,fun e => xn (by rw [← hopf_rep x,(hopf_zero _).mpr e]), ?_,?_,?_⟩
  · rwa [hopf_rep,← dist_zero_right,← Metric.mem_ball]
  · intro r hr
    rw [← h.descent A,← hopf_orbit,hopf_rep]
    exact ⟨fun e => (hi (H r hr) hx e).symm,fun e => by rw [e]⟩
  intro r hr
  have e : hopf r = x := ((hopf_orbit _ _).mpr hr).symm.trans (hopf_rep x)
  have m : ‖hopf r‖ < ρ := by rwa [e,← dist_zero_right,← Metric.mem_ball]
  exact (b r m).1 (fun r0 => xn (e.symm.trans ((hopf_zero _).mpr r0)))

/-- An isolated zero and regular nearby fibres in arbitrarily small neighborhoods. -/
def LocalModel (F : Spinor → Triple) : Prop :=
  ∀ U ∈ 𝓝 (0:Spinor), ∃ ρ > 0, {q : Spinor | ‖hopf q‖ < ρ} ⊆ U ∧
    (∀ q : Spinor, ‖hopf q‖ < ρ → (F q = 0 ↔ q = 0)) ∧
    ∀ᶠ y in 𝓝 0, y ≠ 0 → RegularOrbit F ρ y

theorem Pin.local_perturb {Q : QuadraticMap ℝ Spinor Triple} (hp : Pin Q)
    {R : Spinor → Triple} (h : Remainder R) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t ∈ Set.Ioo 0 δ, LocalModel (fun q => Q q + R q + t • hopf q) := by
  obtain ⟨t,ht,F,hF⟩ := hp.perturb hδ
  have e : (fun q => Q q + R q + t • hopf q) = model F.toContinuousLinearEquiv R := by
    funext q
    rw [add_right_comm,hF]
    rfl
  refine ⟨t,ht,?_⟩
  rw [e]
  exact fun _ hU => h.local_orbit F.toContinuousLinearEquiv hU

/-! ## Deriving the quadratic term from the C² germ -/

abbrev Hessian := Spinor →L[ℝ] (Spinor →L[ℝ] Triple)

def Hess (F : Spinor → Triple) : Hessian := fderiv ℝ (fderiv ℝ F) 0

def leading (F : Spinor → Triple) : QuadraticMap ℝ Spinor Triple :=
  (2:ℝ)⁻¹ • LinearMap.BilinMap.toQuadraticMap (Hess F).toLinearMap₁₂

theorem leading_apply (F : Spinor → Triple) (v : Spinor) :
    leading F v = (2:ℝ)⁻¹ • Hess F v v := rfl

/-- The symmetry identities are required only near the fixed spinor. -/
structure Germ (F : Spinor → Triple) : Prop where
  smooth : ContDiffAt ℝ 2 F 0
  phase : ∀ᶠ q in 𝓝 (0:Spinor), ∀ z : ℂ, normSq z = 1 → F (z • q) = F q
  anti : ∀ᶠ q in 𝓝 (0:Spinor), F (J q) = -F q

def ray (v : Spinor) (t : ℝ) : Spinor := t • v

theorem ray_zero (v : Spinor) : ray v 0 = 0 := by
  simp [ray]

theorem ray_tends (v : Spinor) : Tendsto (ray v) (𝓝 0) (𝓝 0) := by
  have h : Continuous (ray v) := by unfold ray; fun_prop
  simpa [ray_zero] using h.tendsto 0

theorem ray_deriv (v : Spinor) (t : ℝ) : HasDerivAt (ray v) v t := by
  unfold ray
  simpa using (hasDerivAt_id' t).smul_const v

theorem along {F : Spinor → Triple} {v : Spinor} {t : ℝ}
    (h : DifferentiableAt ℝ F (ray v t)) :
    deriv (F ∘ ray v) t = fderiv ℝ F (ray v t) v := by
  exact (h.hasFDerivAt.comp_hasDerivAt t (ray_deriv v t)).deriv

theorem Germ.has_hess {F : Spinor → Triple} (h : Germ F) :
    HasFDerivAt (fderiv ℝ F) (Hess F) 0 := by
  exact ((h.smooth.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt

theorem Germ.near {F : Spinor → Triple} (h : Germ F) :
    ∀ᶠ q in 𝓝 0, DifferentiableAt ℝ F q := by
  filter_upwards [h.smooth.eventually (by norm_num)] with q hq
  exact hq.differentiableAt (by norm_num)

theorem Germ.ray_hess {F : Spinor → Triple} (h : Germ F) (v : Spinor) :
    deriv (deriv (F ∘ ray v)) 0 = Hess F v v := by
  have e : deriv (F ∘ ray v) =ᶠ[𝓝 0] fun t => fderiv ℝ F (ray v t) v := by
    filter_upwards [(ray_tends v).eventually h.near] with t ht
    exact along ht
  rw [e.deriv_eq]
  have a : HasFDerivAt (fderiv ℝ F) (Hess F) (ray v 0) := by rw [ray_zero]; exact h.has_hess
  have b := (a.clm_apply (hasFDerivAt_const (𝕜 := ℝ) v (ray v 0))).comp_hasDerivAt 0 (ray_deriv v 0)
  simpa [Function.comp_def] using b.deriv

theorem Germ.zero {F : Spinor → Triple} (h : Germ F) : F 0 = 0 := by
  have e := h.anti.self_of_nhds
  rw [show J 0 = 0 by simp [J]] at e
  exact neg_eq_self.mp e.symm

theorem Germ.ray_phase {F : Spinor → Triple} (h : Germ F) (v : Spinor)
    {z : ℂ} (hz : normSq z = 1) : F ∘ ray (z • v) =ᶠ[𝓝 0] F ∘ ray v := by
  filter_upwards [(ray_tends v).eventually h.phase] with t ht
  change F (t • z • v) = F (t • v)
  rw [smul_comm]
  exact ht z hz

theorem Germ.first {F : Spinor → Triple} (h : Germ F) :
    fderiv ℝ F 0 = 0 := by
  have b (v : Spinor) : deriv (F ∘ ray v) 0 = fderiv ℝ F 0 v := by
    have H : DifferentiableAt ℝ F (ray v 0) := by rw [ray_zero]; exact h.near.self_of_nhds
    rw [along H,ray_zero]
  apply ContinuousLinearMap.ext
  intro v
  have e := (h.ray_phase v (z := -1) (by simp)).deriv_eq
  rw [b,b,neg_one_smul ℂ, map_neg] at e
  exact neg_eq_self.mp e

theorem J_real (v : Spinor) (t : ℝ) : J (t • v) = t • J v := by
  apply Prod.ext <;> simp [J,real_smul]

theorem Germ.ray_J {F : Spinor → Triple} (h : Germ F) (v : Spinor) :
    F ∘ ray (J v) =ᶠ[𝓝 0] -(F ∘ ray v) := by
  filter_upwards [(ray_tends v).eventually h.anti] with t ht
  change F (t • J v) = -F (t • v)
  rw [← J_real]
  exact ht

theorem Germ.pin {F : Spinor → Triple} (h : Germ F) : Pin (leading F) := by
  constructor
  · intro v
    rw [leading_apply,leading_apply,← h.ray_hess,← h.ray_hess, (h.ray_phase v normSq_I).deriv.deriv_eq]
  intro v
  have e : deriv (-(F ∘ ray v)) = -deriv (F ∘ ray v) := funext fun _ => deriv.neg
  rw [leading_apply,leading_apply,← h.ray_hess,← h.ray_hess,(h.ray_J v).deriv.deriv_eq,e,deriv.neg,smul_neg]

theorem Germ.symm {F : Spinor → Triple} (h : Germ F) : (Hess F).flip = Hess F := by
  have a := h.smooth.isSymmSndFDerivAt (by simp)
  exact ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => a w v

theorem Germ.leading_deriv {F : Spinor → Triple} (h : Germ F) (q : Spinor) :
    HasFDerivAt (fun x => leading F x) (Hess F q) q := by
  have e := ((Hess F).hasFDerivAt (x := q)).clm_apply (hasFDerivAt_id (𝕜 := ℝ) q)
  have a := e.fun_const_smul (2:ℝ)⁻¹
  rw [h.symm,ContinuousLinearMap.comp_id,id_eq,← two_smul ℝ,inv_smul_smul₀ two_ne_zero] at a
  exact a

theorem Germ.error_deriv {F : Spinor → Triple} (h : Germ F) {q : Spinor}
    (hq : DifferentiableAt ℝ F q) :
    HasFDerivAt (fun x => F x - leading F x) (fderiv ℝ F q - Hess F q) q := by
  exact hq.hasFDerivAt.sub (h.leading_deriv q)

theorem Germ.error_second {F : Spinor → Triple} (h : Germ F) :
    HasFDerivAt (fderiv ℝ (fun x => F x - leading F x)) (0 : Hessian) 0 := by
  have e : fderiv ℝ (fun x => F x - leading F x) =ᶠ[𝓝 0] (fderiv ℝ F - ⇑(Hess F)) := by
    filter_upwards [h.near] with q hq
    exact (h.error_deriv hq).fderiv
  have a := h.has_hess.sub (Hess F).hasFDerivAt
  rw [sub_self] at a
  exact a.congr_of_eventuallyEq e

theorem Germ.cutoff {F : Spinor → Triple} (h : Germ F) :
    ∃ R : Spinor → Triple, Remainder R ∧ F =ᶠ[𝓝 0] fun q => leading F q + R q := by
  obtain ⟨δ,hδ,ha⟩ := Metric.eventually_nhds_iff.mp h.phase
  let R := (Metric.ball (0:Spinor) δ).indicator (fun q => F q - leading F q)
  have e : R =ᶠ[𝓝 0] fun x => F x - leading F x := by
    filter_upwards [Metric.ball_mem_nhds (0:Spinor) hδ] with q hq
    exact Set.indicator_of_mem hq _
  refine ⟨R,⟨?_,?_,?_,?_,?_⟩,?_⟩
  · intro q z hz
    have eq : z • q ∈ Metric.ball (0:Spinor) δ ↔ q ∈ Metric.ball (0:Spinor) δ := by
      rw [Metric.mem_ball,Metric.mem_ball,dist_zero_right,dist_zero_right,norm_phase q hz]
    by_cases hq : q ∈ Metric.ball (0:Spinor) δ
    · unfold R
      rw [Set.indicator_of_mem (eq.mpr hq),Set.indicator_of_mem hq,ha hq z hz]
      rw [h.pin.factor,h.pin.factor,hopf_phase q hz]
    unfold R
    rw [Set.indicator_of_notMem (mt eq.mp hq),Set.indicator_of_notMem hq]
  · simpa [h.zero] using e.self_of_nhds
  · filter_upwards [h.near,e.eventuallyEq_nhds] with q hq he
    exact (h.error_deriv hq).differentiableAt.congr_of_eventuallyEq he
  · have a := h.error_deriv h.near.self_of_nhds
    rw [h.first,map_zero,sub_zero] at a
    exact a.congr_of_eventuallyEq e
  · exact h.error_second.congr_of_eventuallyEq e.fderiv
  filter_upwards [e] with q hq
  rw [hq]; abel

theorem LocalModel.congr {F G : Spinor → Triple} (hf : LocalModel F)
    (h : F =ᶠ[𝓝 0] G) : LocalModel G := by
  intro U hU
  obtain ⟨ρ,hρ,hb,hz,hy⟩ := hf (U ∩ {q | F q = G q ∧ fderiv ℝ F q = fderiv ℝ G q}) (inter_mem hU (h.and h.fderiv))
  refine ⟨ρ,hρ,fun q hq => (hb hq).1,?_,?_⟩
  · intro q hq
    rw [← (hb hq).2.1]
    exact hz q hq
  filter_upwards [hy] with y htarget
  intro hn
  obtain ⟨q,hq,hm,hfibre,hregular⟩ := htarget hn
  refine ⟨q,hq,hm,?_,?_⟩
  · intro r hr
    rw [← (hb hr).2.1]
    exact hfibre r hr
  intro r hr
  have m : ‖hopf r‖ < ρ := by rwa [← (hopf_orbit _ _).mpr hr]
  rw [← (hb m).2.2]
  exact hregular r hr

/-- The finite-dimensional local model. The only hypotheses are C² regularity
at zero and the two symmetry laws near zero. -/
theorem Germ.local_perturb {F : Spinor → Triple} (h : Germ F) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t ∈ Set.Ioo 0 δ, LocalModel (fun q => F q + t • hopf q) := by
  obtain ⟨R,hR,e⟩ := h.cutoff
  obtain ⟨t,ht,hf⟩ := h.pin.local_perturb hR hδ
  refine ⟨t,ht,hf.congr ?_⟩
  filter_upwards [e] with q hq
  rw [hq]

end PinModel
end

open Complex Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace PinModel
namespace Reduction

/-! ## Solving the transverse equation on Banach spaces -/

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]

theorem near_diff {f : E → D} (h : ContDiffAt ℝ 2 f 0) :
    ∀ᶠ x in 𝓝 0, DifferentiableAt ℝ f x := by
  filter_upwards [h.eventually (by norm_num)] with x hx
  exact hx.differentiableAt (by norm_num)

theorem tendsto_zero {f : E → D} (h : ContDiffAt ℝ 2 f 0) (hz : f 0 = 0) :
    Tendsto f (𝓝 0) (𝓝 0) := by
  simpa only [hz] using h.continuousAt.tendsto

theorem onto_near {f : E → D} {b : D → E}
    (hf : ContDiffAt ℝ 2 f 0) (hz : f 0 = 0) (hb : ContDiffAt ℝ 2 b 0)
    (hl : b ∘ f =ᶠ[𝓝 0] id) (hr : f ∘ b =ᶠ[𝓝 0] id) :
    ∀ᶠ x in 𝓝 0, Function.Surjective (fderiv ℝ f x) := by
  have e := (tendsto_zero hf hz).eventually ((near_diff hb).and hr.eventuallyEq_nhds)
  filter_upwards [e,hl,near_diff hf] with x h hx hd
  change b (f x) = x at hx
  have a : DifferentiableAt ℝ f (b (f x)) := by rwa [hx]
  have v := h.2.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp (f x) a h.1,hx,fderiv_id] at v
  intro y
  exact ⟨fderiv ℝ b (f x) y,congrArg (fun L : D →L[ℝ] D => L y) v⟩

theorem invert [CompleteSpace E] {f : E → D} {L : E ≃L[ℝ] D}
    (hf : ContDiffAt ℝ 2 f 0) (hz : f 0 = 0) (hd : HasFDerivAt f (L : E →L[ℝ] D) 0) :
    ∃ b : D → E, ContDiffAt ℝ 2 b 0 ∧ b 0 = 0 ∧
      b ∘ f =ᶠ[𝓝 0] id ∧ f ∘ b =ᶠ[𝓝 0] id := by
  have hn : (2 : WithTop ℕ∞) ≠ 0 := by norm_num
  have a := hf.hasStrictFDerivAt' hd hn
  refine ⟨hf.localInverse hd hn,?_,?_,a.eventually_left_inverse,?_⟩
  · simpa only [hz] using hf.to_localInverse hd hn
  · simpa only [hz] using hf.localInverse_apply_image hd hn
  have e := a.eventually_right_inverse
  rw [hz] at e
  exact e

def chart (P : Spinor × E → D) (x : Spinor × E) : Spinor × D := (x.1,P x)

def graph (g : Spinor → E) (q : Spinor) : Spinor × E := (q,g q)

/-- The auxiliary equation is regular in the transverse variables. -/
structure Transverse (P : Spinor × E → D) : Prop where
  zero : P 0 = 0
  smooth : ContDiffAt ℝ 2 P 0
  iso : ∃ L : (Spinor × E) ≃L[ℝ] (Spinor × D),
    HasFDerivAt (chart P) (L : (Spinor × E) →L[ℝ] (Spinor × D)) 0

structure Solves (P : Spinor × E → D) (g : Spinor → E) : Prop where
  zero : g 0 = 0
  smooth : ContDiffAt ℝ 2 g 0
  valid : ∀ᶠ q in 𝓝 0, P (graph g q) = 0
  unique : ∀ᶠ x in 𝓝 0, P x = 0 → x.2 = g x.1
  regular : ∀ᶠ x in 𝓝 0, Function.Surjective (fderiv ℝ P x)

theorem Transverse.graph_exists [CompleteSpace E] {P : Spinor × E → D} (h : Transverse P) :
    ∃ g : Spinor → E, Solves P g := by
  obtain ⟨L,hL⟩ := h.iso
  have a : ContDiffAt ℝ 2 (chart P) 0 := contDiffAt_fst.prodMk h.smooth
  have z : chart P 0 = 0 := Prod.ext rfl h.zero
  obtain ⟨b,hb,h0,hl,hr⟩ := invert a z hL
  let g := fun q : Spinor => (b (q,0)).2
  have s : ContDiffAt ℝ 2 (fun q : Spinor => (q,(0:D))) 0 := by fun_prop
  have u : Tendsto (fun q : Spinor => (q,(0:D))) (𝓝 0) (𝓝 0) := tendsto_zero s rfl
  refine ⟨g,⟨?_,?_,?_,?_,?_⟩⟩
  · change (b 0).2 = 0
    rw [h0]; rfl
  · exact (hb.comp (f := fun q : Spinor => (q,(0:D))) 0 s).snd
  · filter_upwards [u.eventually hr] with q hq
    change chart P (b (q,0)) = (q,0) at hq
    have v : graph g q = b (q,0) := Prod.ext (congrArg Prod.fst hq).symm rfl
    rw [v]
    exact congrArg Prod.snd hq
  · filter_upwards [hl] with x hx
    intro hP
    change b (x.1,P x) = x at hx
    rw [hP] at hx
    exact congrArg Prod.snd hx.symm
  filter_upwards [onto_near a z hb hl hr,near_diff h.smooth] with x hx hP
  intro y
  obtain ⟨w,hw⟩ := hx (0,y)
  have e := ((hasFDerivAt_fst (𝕜 := ℝ) (p := x)).prodMk hP.hasFDerivAt).fderiv
  change fderiv ℝ (chart P) x = _ at e
  rw [e] at hw
  exact ⟨w,congrArg Prod.snd hw⟩

theorem Solves.graph_zero {P : Spinor × E → D} {g : Spinor → E} (h : Solves P g) :
    graph g 0 = 0 := by
  exact Prod.ext rfl h.zero

theorem Solves.graph_smooth {P : Spinor × E → D} {g : Spinor → E} (h : Solves P g) :
    ContDiffAt ℝ 2 (graph g) 0 := by
  exact contDiffAt_id.prodMk h.smooth

theorem Solves.graph_tends {P : Spinor × E → D} {g : Spinor → E} (h : Solves P g) :
    Tendsto (graph g) (𝓝 0) (𝓝 0) := by
  exact tendsto_zero h.graph_smooth h.graph_zero

end

/-! ## Circle and quaternionic symmetry on the auxiliary space -/

section
variable {E : Type*} [NormedAddCommGroup E]

/-- A norm-preserving action. Linearity on the auxiliary space is not needed. -/
structure Action (E : Type*) [NormedAddCommGroup E] where
  act : ℂ → E → E
  twist : E → E
  one : ∀ x, act 1 x = x
  mul : ∀ z w, normSq z = 1 → normSq w = 1 → ∀ x, act (z*w) x = act z (act w x)
  sq : ∀ x, twist (twist x) = act (-1) x
  conjugate : ∀ z, normSq z = 1 → ∀ x, twist (act z x) = act (conj z) (twist x)
  isometry : ∀ z, normSq z = 1 → ∀ x, ‖act z x‖ = ‖x‖
  twist_norm : ∀ x, ‖twist x‖ = ‖x‖

def turn (A : Action E) (z : ℂ) (x : Spinor × E) : Spinor × E :=
  (z • x.1,A.act z x.2)

def flipJ (A : Action E) (x : Spinor × E) : Spinor × E := (J x.1,A.twist x.2)

def Related (A : Action E) (x y : Spinor × E) : Prop := ∃ z, normSq z = 1 ∧ y = turn A z x

theorem norm_J (q : Spinor) : ‖J q‖ = ‖q‖ := by
  simp [J,Prod.norm_def,max_comm]

theorem norm_turn (A : Action E) {z : ℂ} (hz : normSq z = 1) (x : Spinor × E) :
    ‖turn A z x‖ = ‖x‖ := by
  rw [Prod.norm_def,Prod.norm_def x]
  exact congrArg₂ max (norm_phase _ hz) (A.isometry z hz _)

theorem norm_flipJ (A : Action E) (x : Spinor × E) : ‖flipJ A x‖ = ‖x‖ := by
  rw [Prod.norm_def,Prod.norm_def x]
  exact congrArg₂ max (norm_J _) (A.twist_norm _)

theorem Related.equivalence (A : Action E) : Equivalence (Related A) := by
  constructor
  · intro x
    exact ⟨1,by simp,by simp [turn,A.one]⟩
  · rintro x _ ⟨z,hz,rfl⟩
    have hc : normSq (conj z) = 1 := by rwa [normSq_conj]
    refine ⟨conj z,hc,?_⟩
    have hm : conj z * z = 1 := by rw [mul_comm,Complex.mul_conj,hz,ofReal_one]
    simp [turn,← A.mul _ _ hc hz,smul_smul,hm,A.one]
  rintro x _ _ ⟨z,hz,rfl⟩ ⟨w,hw,rfl⟩
  exact ⟨w*z,by simp [hw,hz],by simp [turn,A.mul _ _ hw hz,smul_smul]⟩

theorem flipJ_sq (A : Action E) (x : Spinor × E) :
    flipJ A (flipJ A x) = turn A (-1) x := by
  simp [flipJ,turn,J_sq,A.sq]

theorem flipJ_turn (A : Action E) {z : ℂ} (hz : normSq z = 1) (x : Spinor × E) :
    flipJ A (turn A z x) = turn A (conj z) (flipJ A x) := by
  simp [flipJ,turn,J,A.conjugate z hz]

theorem flipJ_free (A : Action E) {x : Spinor × E} (hx : x.1 ≠ 0) :
    ¬ Related A x (flipJ A x) := by
  rintro ⟨z,hz,e⟩
  exact J_free hx ⟨z,hz,congrArg Prod.fst e⟩

end

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]

/-- Only zeros of the auxiliary equation have to respect the symmetry. -/
structure Compatible (P : Spinor × E → D) (B : Spinor × E → Triple) (A : Action E) : Prop where
  smooth : ContDiffAt ℝ 2 B 0
  phase : ∀ᶠ x in 𝓝 0, P x = 0 → ∀ z : ℂ, normSq z = 1 →
    P (turn A z x) = 0 ∧ B (turn A z x) = B x
  anti : ∀ᶠ x in 𝓝 0, P x = 0 → P (flipJ A x) = 0 ∧ B (flipJ A x) = -B x

end

/-! ## The reduced C² map and transfer of surjectivity -/

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
variable {P : Spinor × E → D} {g : Spinor → E}
variable {B : Spinor × E → Triple} {A : Action E}

theorem Solves.same_norm (h : Solves P g) :
    ∀ᶠ q in 𝓝 0, ∀ x : Spinor × E, ‖x‖ = ‖graph g q‖ → P x = 0 → graph g x.1 = x := by
  obtain ⟨δ,hδ,ha⟩ := Metric.eventually_nhds_iff.mp h.unique
  filter_upwards [h.graph_tends.eventually (eventually_mem_set.mpr (Metric.ball_mem_nhds _ hδ))] with q hq
  intro x he hx
  have w : dist x 0 < δ := by rw [dist_zero_right,he,← dist_zero_right]; exact hq
  exact Prod.ext rfl (ha w hx).symm

theorem Compatible.phase_graph (c : Compatible P B A) (h : Solves P g) :
    ∀ᶠ q in 𝓝 0, ∀ z : ℂ, normSq z = 1 →
      graph g (z • q) = turn A z (graph g q) ∧ B (graph g (z • q)) = B (graph g q) := by
  filter_upwards [h.valid,h.same_norm,h.graph_tends.eventually c.phase] with q hv hn hp
  intro z hz
  obtain ⟨hP,hB⟩ := hp hv z hz
  have a : graph g (z • q) = turn A z (graph g q) := hn _ (norm_turn A hz _) hP
  exact ⟨a,(congrArg B a).trans hB⟩

theorem Compatible.anti_graph (c : Compatible P B A) (h : Solves P g) :
    ∀ᶠ q in 𝓝 0, graph g (J q) = flipJ A (graph g q) ∧ B (graph g (J q)) = -B (graph g q) := by
  filter_upwards [h.valid,h.same_norm,h.graph_tends.eventually c.anti] with q hv hn hp
  obtain ⟨hP,hB⟩ := hp hv
  have a : graph g (J q) = flipJ A (graph g q) := hn _ (norm_flipJ A _) hP
  exact ⟨a,(congrArg B a).trans hB⟩

theorem Compatible.reduced (c : Compatible P B A) (h : Solves P g) :
    Germ (B ∘ graph g) := by
  constructor
  · exact (show ContDiffAt ℝ 2 B (graph g 0) by rw [h.graph_zero]; exact c.smooth).comp 0 h.graph_smooth
  · filter_upwards [c.phase_graph h] with q hq
    exact fun z hz => (hq z hz).2
  filter_upwards [c.anti_graph h] with q hq
  exact hq.2

theorem Compatible.phase_iff (c : Compatible P B A) (h : Solves P g) :
    ∀ᶠ q in 𝓝 0, ∀ r, SamePhase q r ↔ Related A (graph g q) (graph g r) := by
  filter_upwards [c.phase_graph h] with q hq
  intro r
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨z,hz,(hq z hz).1⟩
  rintro ⟨z,hz,e⟩
  exact ⟨z,hz,congrArg Prod.fst e⟩

theorem Solves.regular_lift (h : Solves P g) (hP : ContDiffAt ℝ 2 P 0)
    (hB : ContDiffAt ℝ 2 B 0) :
    ∀ᶠ q in 𝓝 0, Function.Surjective (fderiv ℝ (B ∘ graph g) q) →
      Function.Surjective (fderiv ℝ (fun x => (P x, B x)) (graph g q)) := by
  have v : P ∘ graph g =ᶠ[𝓝 0] fun _ => 0 := h.valid
  have a := h.graph_tends.eventually ((near_diff hP).and ((near_diff hB).and h.regular))
  filter_upwards [v.eventuallyEq_nhds,a,near_diff h.graph_smooth] with q hz hw dg
  obtain ⟨dp,db,hreg⟩ := hw
  intro onto
  rintro ⟨u,y⟩
  obtain ⟨w,hw⟩ := hreg u
  obtain ⟨s,hs⟩ := onto (y - fderiv ℝ B (graph g q) w)
  rw [fderiv_comp q db dg,ContinuousLinearMap.comp_apply] at hs
  have eq := (hz.hasFDerivAt_iff (𝕜 := ℝ) (f' := (0:Spinor →L[ℝ] D))).mpr (hasFDerivAt_const _ _)
  have zero := eq.fderiv
  rw [fderiv_comp q dp dg] at zero
  have hp : fderiv ℝ P (graph g q) (fderiv ℝ (graph g) q s) = 0 := congrArg (fun L : Spinor →L[ℝ] D => L s) zero
  refine ⟨w + fderiv ℝ (graph g) q s,?_⟩
  rw [(dp.hasFDerivAt.prodMk db.hasFDerivAt).fderiv]
  apply Prod.ext
  · change fderiv ℝ P (graph g q) (w + fderiv ℝ (graph g) q s) = u
    rw [map_add,hw,hp,add_zero]
  change fderiv ℝ B (graph g q) (w + fderiv ℝ (graph g) q s) = y
  rw [map_add,hs]
  abel

def perturb (B : Spinor × E → Triple) (t : ℝ) (x : Spinor × E) : Triple :=
  B x + t • hopf x.1

omit [NormedSpace ℝ D] in
theorem Compatible.perturb (c : Compatible P B A) (t : ℝ) :
    Compatible P (perturb B t) A := by
  constructor
  · have h := c.smooth
    have k := smooth_hopf.of_le (show (2 : WithTop ℕ∞) ≤ ⊤ by simp)
    unfold PinModel.Reduction.perturb
    fun_prop
  · filter_upwards [c.phase] with x hx
    intro hp z hz
    obtain ⟨a,b⟩ := hx hp z hz
    exact ⟨a,by rw [Reduction.perturb,Reduction.perturb,b]; simp [turn,hopf_phase _ hz]⟩
  filter_upwards [c.anti] with x hx
  intro hp
  obtain ⟨a,b⟩ := hx hp
  refine ⟨a,?_⟩
  rw [Reduction.perturb,Reduction.perturb,b,show (flipJ A x).1 = J x.1 from rfl,
    hopf_J,smul_neg,neg_add]

end

/-! ## Recovering the full local fibre -/

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
variable {P : Spinor × E → D} {g : Spinor → E}
variable {B : Spinor × E → Triple} {A : Action E}

/-- An invariant open neighborhood. This description works also in an
infinite-dimensional ambient space. -/
def Region (E : Type*) [NormedAddCommGroup E] (ρ δ : ℝ) : Set (Spinor × E) :=
  {x | ‖hopf x.1‖ < ρ ∧ ‖x‖ < δ}

def Invariant (A : Action E) (W : Set (Spinor × E)) : Prop :=
  ∀ x ∈ W, flipJ A x ∈ W ∧ ∀ z, normSq z = 1 → turn A z x ∈ W

def RegularFibre (P : Spinor × E → D) (B : Spinor × E → Triple)
    (A : Action E) (W : Set (Spinor × E)) (y : Triple) : Prop :=
  ∃ x ∈ W, x.1 ≠ 0 ∧
    (∀ w ∈ W, (P w = 0 ∧ B w = y) ↔ Related A x w) ∧
    (∀ w, Related A x w →
      Function.Surjective (fderiv ℝ (fun u => (P u,B u)) w))

def LocalFibre (P : Spinor × E → D) (B : Spinor × E → Triple) (A : Action E) : Prop :=
  ∀ U ∈ 𝓝 (0:Spinor × E), ∃ W ∈ 𝓝 (0:Spinor × E), W ⊆ U ∧ IsOpen W ∧ Invariant A W ∧
    (∀ w ∈ W, (P w = 0 ∧ B w = 0) ↔ w = 0) ∧
    ∀ᶠ y in 𝓝 0, y ≠ 0 → RegularFibre P B A W y

omit [NormedSpace ℝ E] in
theorem region_open (ρ δ : ℝ) : IsOpen (Region E ρ δ) := by
  have a : Continuous (fun x : Spinor × E => ‖hopf x.1‖) := (smooth_hopf.continuous.comp continuous_fst).norm
  exact (isOpen_lt a continuous_const).inter (isOpen_lt continuous_norm continuous_const)

omit [NormedSpace ℝ E] in
theorem region_invariant (A : Action E) (ρ δ : ℝ) : Invariant A (Region E ρ δ) := by
  rintro x ⟨hx,hu⟩
  constructor
  · refine ⟨?_,by rwa [norm_flipJ]⟩
    change ‖hopf (J x.1)‖ < ρ
    rwa [hopf_J,norm_neg]
  intro z hz
  refine ⟨?_,by rwa [norm_turn A hz]⟩
  change ‖hopf (z • x.1)‖ < ρ
  rwa [hopf_phase _ hz]

omit [NormedSpace ℝ E] in
theorem region_mem {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) :
    Region E ρ δ ∈ 𝓝 (0:Spinor × E) := by
  apply (region_open ρ δ).mem_nhds
  change ‖hopf 0‖ < ρ ∧ ‖(0:Spinor × E)‖ < δ
  simpa only [(hopf_zero _).mpr rfl,norm_zero] using And.intro hρ hδ

theorem Solves.choose_region (h : Solves P g) (hP : ContDiffAt ℝ 2 P 0)
    (c : Compatible P B A) (localB : LocalModel (B ∘ graph g))
    {U : Set (Spinor × E)} (hu : U ∈ 𝓝 0) :
    ∃ ρ > 0, ∃ δ > 0, Region E ρ δ ⊆ U ∧
      (∀ x ∈ Region E ρ δ, P x = 0 → graph g x.1 = x) ∧
      (∀ q, ‖hopf q‖ < ρ → graph g q ∈ Region E ρ δ ∧ P (graph g q) = 0 ∧
        (∀ z : ℂ, normSq z = 1 → graph g (z • q) = turn A z (graph g q) ∧
          B (graph g (z • q)) = B (graph g q)) ∧
        (Function.Surjective (fderiv ℝ (B ∘ graph g) q) →
          Function.Surjective (fderiv ℝ (fun x => (P x,B x)) (graph g q)))) ∧
      (∀ q, ‖hopf q‖ < ρ → (B (graph g q) = 0 ↔ q = 0)) ∧
      ∀ᶠ y in 𝓝 0, y ≠ 0 → RegularOrbit (B ∘ graph g) ρ y := by
  obtain ⟨δ,hδ,hb⟩ := Metric.eventually_nhds_iff.mp ((eventually_mem_set.mpr hu).and h.unique)
  have e := h.graph_tends.eventually (eventually_mem_set.mpr (Metric.ball_mem_nhds _ hδ))
  have v := e.and (h.valid.and ((c.phase_graph h).and (h.regular_lift hP c.smooth)))
  obtain ⟨ρ,hρ,hk,hz,hy⟩ := localB _ (eventually_mem_set.mp v)
  have a (x : Spinor × E) (hx : x ∈ Region E ρ δ) := hb (y := x) (by rw [dist_zero_right]; exact hx.2)
  refine ⟨ρ,hρ,δ,hδ,fun x hx => (a x hx).1,?_,?_,hz,hy⟩
  · intro x hx hp
    exact Prod.ext rfl ((a x hx).2 hp).symm
  intro q hq
  have b := hk (show q ∈ {x : Spinor | ‖hopf x‖ < ρ} from hq)
  exact ⟨⟨hq,by rw [← dist_zero_right]; exact b.1⟩,b.2⟩

theorem Solves.lift_fibre (h : Solves P g) (hP : ContDiffAt ℝ 2 P 0)
    (c : Compatible P B A) (localB : LocalModel (B ∘ graph g)) : LocalFibre P B A := by
  intro U hU
  obtain ⟨ρ,hρ,δ,hδ,su,unique,side,zero,targets⟩ := h.choose_region hP c localB hU
  refine ⟨Region E ρ δ,region_mem hρ hδ,su,region_open _ _,region_invariant _ _ _,?_,?_⟩
  · intro w hw
    constructor
    · rintro ⟨hp,hb⟩
      have e := unique w hw hp
      have z := (zero w.1 hw.1).mp ((congrArg B e).trans hb)
      exact e.symm.trans ((congrArg (graph g) z).trans h.graph_zero)
    rintro rfl
    refine ⟨?_,?_⟩
    · exact (congrArg P h.graph_zero.symm).trans h.valid.self_of_nhds
    exact (congrArg B h.graph_zero.symm).trans (c.reduced h).zero
  filter_upwards [targets] with y hy
  intro hn
  obtain ⟨q,hq,hb,hf,hreg⟩ := hy hn
  obtain ⟨hqW,_,phase,_⟩ := side q hb
  refine ⟨graph g q,hqW,hq,?_,?_⟩
  · intro w hw
    constructor
    · rintro ⟨hp,hb'⟩
      have e := unique w hw hp
      obtain ⟨z,hz,he⟩ := (hf w.1 hw.1).mp ((congrArg B e).trans hb')
      exact ⟨z,hz,e.symm.trans ((congrArg (graph g) he).trans (phase z hz).1)⟩
    rintro ⟨z,hz,rfl⟩
    rw [← (phase z hz).1]
    have m : ‖hopf (z • q)‖ < ρ := by rwa [hopf_phase _ hz]
    exact ⟨(side _ m).2.1,(hf _ m).mpr ⟨z,hz,rfl⟩⟩
  rintro w ⟨z,hz,rfl⟩
  rw [← (phase z hz).1]
  have m : ‖hopf (z • q)‖ < ρ := by rwa [hopf_phase _ hz]
  exact (side _ m).2.2.2 (hreg _ ⟨z,hz,rfl⟩)

/-- Eliminate the transverse variables, then transfer regularity back to the
whole Banach-space equation. -/
theorem Transverse.local_perturb [CompleteSpace E] (h : Transverse P) (c : Compatible P B A)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ t ∈ Set.Ioo 0 δ, LocalFibre P (perturb B t) A := by
  obtain ⟨g,hg⟩ := h.graph_exists
  obtain ⟨t,ht,hf⟩ := (c.reduced hg).local_perturb hδ
  exact ⟨t,ht,hg.lift_fibre h.smooth (c.perturb t) hf⟩

end

/-! ## A split kernel and cokernel -/

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
variable {C : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C]

def dilation (C : Type*) [NormedAddCommGroup C] [NormedSpace ℝ C]
    (s : ℝ) (hs : s ≠ 0) : C ≃L[ℝ] C where
  toFun x := s • x
  invFun x := s⁻¹ • x
  map_add' x y := smul_add _ _ _
  map_smul' r x := smul_comm s r x
  left_inv x := inv_smul_smul₀ hs x
  right_inv x := smul_inv_smul₀ hs x
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def shifted (P : Spinor × (C × E) → C × D) (s : ℝ) (x : Spinor × (C × E)) : C × D :=
  P x + (s • x.2.1,0)

def residual (L : E ≃L[ℝ] D) (P : Spinor × (C × E) → C × D)
    (x : Spinor × (C × E)) : C × D := P x - (0,L x.2.2)

theorem chart_shifted {P : Spinor × (C × E) → C × D} {L : E ≃L[ℝ] D}
    (h : HasFDerivAt (residual L P) (0 : Spinor × (C × E) →L[ℝ] (C × D)) 0)
    {s : ℝ} (hs : s ≠ 0) :
    HasFDerivAt (chart (shifted P s))
      (((ContinuousLinearEquiv.refl ℝ Spinor).prodCongr ((dilation C s hs).prodCongr L)) :
        Spinor × (C × E) →L[ℝ] Spinor × (C × D)) 0 := by
  let W := (ContinuousLinearEquiv.refl ℝ Spinor).prodCongr ((dilation C s hs).prodCongr L)
  have a := (hasFDerivAt_const (𝕜 := ℝ) (0:Spinor) (0:Spinor × (C × E))).prodMk h
  have z : ContinuousLinearMap.prod (0 : Spinor × (C × E) →L[ℝ] Spinor) (0 : Spinor × (C × E) →L[ℝ] C × D) = 0 := rfl
  rw [z] at a
  have e := W.hasFDerivAt.fun_add a
  rw [add_zero] at e
  have b : chart (shifted P s) = fun x => W x + ((0:Spinor),residual L P x) := by
    funext x
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · exact (add_zero _).symm
    · change (P x).1 + s • x.2.1 = s • x.2.1 + ((P x).1 - 0)
      rw [sub_zero,add_comm]
    change (P x).2 + 0 = L x.2.2 + ((P x).2 - L x.2.2)
    abel
  rw [b]
  exact e

theorem shift_transverse {P : Spinor × (C × E) → C × D} {L : E ≃L[ℝ] D}
    (hz : P 0 = 0) (hd : ContDiffAt ℝ 2 P 0)
    (h : HasFDerivAt (residual L P) (0 : Spinor × (C × E) →L[ℝ] (C × D)) 0)
    {s : ℝ} (hs : s ≠ 0) : Transverse (shifted P s) := by
  constructor
  · simp [shifted,hz]
  · unfold shifted
    fun_prop
  exact ⟨_,chart_shifted h hs⟩

end

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
variable {C : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C]
variable {L : E ≃L[ℝ] D} {P : Spinor × (C × E) → C × D}
variable {B : Spinor × (C × E) → Triple} {A : Action (C × E)} {Y : Action (C × D)}

/-- In split coordinates the linearization of the auxiliary equation maps
(q,c,e) to (0,L e). The C summand of the kernel is identified equivariantly
with the cokernel. -/
structure Split (P : Spinor × (C × E) → C × D) (B : Spinor × (C × E) → Triple)
    (L : E ≃L[ℝ] D) (A : Action (C × E)) (Y : Action (C × D)) : Prop where
  zero : P 0 = 0
  smoothP : ContDiffAt ℝ 2 P 0
  smoothB : ContDiffAt ℝ 2 B 0
  linearization : HasFDerivAt (residual L P) (0 : Spinor × (C × E) →L[ℝ] C × D) 0
  phase : ∀ᶠ x in 𝓝 0, ∀ z, normSq z = 1 →
    P (turn A z x) = Y.act z (P x) ∧ B (turn A z x) = B x
  anti : ∀ᶠ x in 𝓝 0, P (flipJ A x) = Y.twist (P x) ∧ B (flipJ A x) = - B x
  phase_block : ∀ z, normSq z = 1 → ∀ (s : ℝ) (u : C × E),
    Y.act z (s • u.1,0) = (s • (A.act z u).1,0)
  anti_block : ∀ (s : ℝ) (u : C × E), Y.twist (s • u.1,0) = (s • (A.twist u).1,0)

theorem Split.compatible (h : Split P B L A Y) (s : ℝ) :
    Compatible (shifted P s) B A := by
  have e (x : Spinor × (C × E)) : shifted P s x = 0 ↔ P x = ((-s) • x.2.1,0) := by
    rw [shifted,add_eq_zero_iff_eq_neg]
    simp
  refine ⟨h.smoothB,?_,?_⟩
  · filter_upwards [h.phase] with x hx
    intro hp z hz
    obtain ⟨a,b⟩ := hx z hz
    refine ⟨(e _).mpr ?_,b⟩
    rw [a,(e x).mp hp,h.phase_block z hz]
    rfl
  filter_upwards [h.anti] with x hx
  intro hp
  refine ⟨(e _).mpr ?_,hx.2⟩
  rw [hx.1,(e x).mp hp,h.anti_block]
  rfl

/-- The first parameter removes the extra kernel and cokernel. After fixing
any such nonzero parameter one can independently choose the second as small
as desired. The complete equation has one regular orbit over each small
nonzero obstruction value. -/
theorem Split.local_perturb [CompleteSpace C] [CompleteSpace E]
    (h : Split P B L A Y) {s : ℝ} (hs : s ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t ∈ Set.Ioo 0 δ, LocalFibre (shifted P s) (perturb B t) A := by
  have a := shift_transverse h.zero h.smoothP h.linearization hs
  exact a.local_perturb (h.compatible s) hδ

end

/-! ## Circle classes of full solutions -/

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
variable {P : Spinor × E → D} {g : Spinor → E}
variable {B : Spinor × E → Triple} {A : Action E}

def Solutions (P : Spinor × E → D) (B : Spinor × E → Triple)
    (W : Set (Spinor × E)) (y : Triple) :=
  {x : Spinor × E // x ∈ W ∧ P x = 0 ∧ B x = y}

def orbitRelation (P : Spinor × E → D) (B : Spinor × E → Triple) (A : Action E)
    (W : Set (Spinor × E)) (y : Triple) : Setoid (Solutions P B W y) :=
  Setoid.comap (fun x : Solutions P B W y => x.val)
    (Setoid.mk (Related A) (Related.equivalence A))

abbrev Orbits (P : Spinor × E → D) (B : Spinor × E → Triple) (A : Action E)
    (W : Set (Spinor × E)) (y : Triple) := Quotient (orbitRelation P B A W y)

theorem RegularFibre.unique {W : Set (Spinor × E)} {y : Triple}
    (h : RegularFibre P B A W y) : Nonempty (Unique (Orbits P B A W y)) := by
  obtain ⟨x,hx,_,hs,_⟩ := h
  have e := (hs x hx).mpr ((Related.equivalence A).refl x)
  let a : Solutions P B W y := ⟨x,hx,e⟩
  refine ⟨⟨⟨Quotient.mk _ a⟩,?_⟩⟩
  intro b
  refine Quotient.inductionOn b ?_
  intro v
  apply Eq.symm
  apply Quotient.sound
  exact (hs v.val v.property.1).mp v.property.2

theorem RegularFibre.card {W : Set (Spinor × E)} {y : Triple}
    (h : RegularFibre P B A W y) : Nat.card (Orbits P B A W y) = 1 := by
  let u := h.unique.some
  exact Nat.card_unique

theorem RegularFibre.all_regular {W : Set (Spinor × E)} {y : Triple}
    (h : RegularFibre P B A W y) (w : Solutions P B W y) :
    w.val.1 ≠ 0 ∧ Function.Surjective (fderiv ℝ (fun x => (P x,B x)) w.val) := by
  obtain ⟨x,_,hx,hs,hr⟩ := h
  have e := (hs w.val w.property.1).mp w.property.2
  refine ⟨?_,hr w.val e⟩
  obtain ⟨z,hz,hzv⟩ := e
  rw [hzv]
  change z • x.1 ≠ 0
  apply smul_ne_zero _ hx
  exact fun e => by simp [e] at hz

theorem LocalFibre.arbitrarily_small (h : LocalFibre P B A)
    {U : Set (Spinor × E)} (hu : U ∈ 𝓝 0) {V : Set Triple} (hv : V ∈ 𝓝 0) :
    ∃ W ∈ 𝓝 (0:Spinor × E), W ⊆ U ∧ IsOpen W ∧ Invariant A W ∧
      (∀ w ∈ W, (P w = 0 ∧ B w = 0) ↔ w = 0) ∧
      ∃ y ∈ V, y ≠ 0 ∧ RegularFibre P B A W y ∧ Nat.card (Orbits P B A W y) = 1 := by
  obtain ⟨W,hw,hs,ho,hi,hz,hy⟩ := h U hu
  have e : ∀ᶠ y in 𝓝[≠] (0:Triple), y ∈ V ∧ (y ≠ 0 → RegularFibre P B A W y) :=
    ((eventually_mem_set.mpr hv).and hy).filter_mono nhdsWithin_le_nhds
  obtain ⟨y,⟨v,b⟩,n⟩ := (e.and self_mem_nhdsWithin).exists
  exact ⟨W,hw,hs,ho,hi,hz,y,v,n,b n,(b n).card⟩

end

end Reduction
end PinModel
end

open Set Filter Topology
noncomputable section
namespace OrientedArcs
variable {X : Type*} [TopologicalSpace X]

/-! ## Oriented arcs and the two boundary sets -/

/-- A closed coordinate arc. Only the unit interval is used. A map on
[0,1] can be extended to ℝ by holding the endpoint values fixed. -/
structure Arc (X : Type*) [TopologicalSpace X] where
  path : ℝ → X
  cont : Continuous path
  inj : InjOn path (Icc 0 1)
  opened : ∀ a b, 0 ≤ a → a < b → b ≤ 1 → IsOpen (path '' Ioo a b)

def Initial (A : Set (Arc X)) (x : X) : Prop :=
  ∀ c ∈ A, ∀ t ∈ Icc (0:ℝ) 1, c.path t = x → t = 0

def Final (A : Set (Arc X)) (x : X) : Prop :=
  ∀ c ∈ A, ∀ t ∈ Icc (0:ℝ) 1, c.path t = x → t = 1

/-- Retain an endpoint of a chart exactly when there is no continuation
through that endpoint in any of the other charts. -/
def core (A : Set (Arc X)) (c : Arc X) : Set X :=
  {x | ∃ t ∈ Icc (0:ℝ) 1, c.path t = x ∧ (t = 0 → Initial A x) ∧ (t = 1 → Final A x)}

/-- At a common point, the forward germs meet, as do the backward germs.
No parametrization or transition speed is prescribed. -/
structure Oriented (A : Set (Arc X)) : Prop where
  cover : ∀ x : X, ∃ c ∈ A, x ∈ interior (core A c)
  forward : ∀ c ∈ A, ∀ d ∈ A, ∀ a b s t : ℝ, 0 ≤ a → a < b → b ≤ 1 →
    0 ≤ s → s < t → t ≤ 1 → c.path a = d.path s →
    ((c.path '' Ioo a b) ∩ (d.path '' Ioo s t)).Nonempty
  backward : ∀ c ∈ A, ∀ d ∈ A, ∀ a b s t : ℝ, 0 ≤ a → a < b → b ≤ 1 →
    0 ≤ s → s < t → t ≤ 1 → c.path b = d.path t →
    ((c.path '' Ioo a b) ∩ (d.path '' Ioo s t)).Nonempty

/-- A segment between consecutive cuts. -/
structure Edge (A : Set (Arc X)) (V : Set X) where
  c : Arc X
  chart : c ∈ A
  a : ℝ
  b : ℝ
  left : 0 ≤ a
  lt : a < b
  right : b ≤ 1
  start : c.path a ∈ V
  stop : c.path b ∈ V
  clear : ∀ t ∈ Ioo a b, c.path t ∉ V

variable {A : Set (Arc X)} {V : Set X}

def Edge.src (e : Edge A V) : X := e.c.path e.a
def Edge.dst (e : Edge A V) : X := e.c.path e.b
def Edge.openPart (e : Edge A V) : Set X := e.c.path '' Ioo e.a e.b
def Edge.trace (e : Edge A V) : Set X := e.c.path '' Icc e.a e.b

theorem Edge.left_mem (e : Edge A V) : e.a ∈ Icc (0:ℝ) 1 := by
  exact ⟨e.left,e.lt.le.trans e.right⟩

theorem Edge.right_mem (e : Edge A V) : e.b ∈ Icc (0:ℝ) 1 := by
  exact ⟨e.left.trans e.lt.le,e.right⟩

theorem Edge.ne (e : Edge A V) : e.src ≠ e.dst := by
  exact fun h => e.lt.ne (e.c.inj e.left_mem e.right_mem h)

theorem Edge.unmarked (e : Edge A V) {x : X} (hx : x ∈ e.openPart) : x ∉ V := by
  obtain ⟨t,ht,rfl⟩ := hx
  exact e.clear t ht

theorem Edge.endpoints (e : Edge A V) {x : X} (hx : x ∈ e.trace) :
    x = e.src ∨ x = e.dst ∨ x ∈ e.openPart := by
  obtain ⟨t,⟨a,b⟩,rfl⟩ := hx
  rcases a.eq_or_lt with rfl|ha
  · exact Or.inl rfl
  rcases b.eq_or_lt with rfl|hb
  · exact Or.inr (Or.inl rfl)
  exact Or.inr (Or.inr ⟨t,⟨ha,hb⟩,rfl⟩)

theorem Edge.adhere (e : Edge A V) : e.trace ⊆ closure e.openPart := by
  unfold trace openPart
  rw [← closure_Ioo e.lt.ne]
  exact image_closure_subset_closure_image e.c.cont

theorem Edge.compact (e : Edge A V) : IsCompact e.trace := by
  exact isCompact_Icc.image e.c.cont

theorem Edge.subset [T2Space X] {e f : Edge A V}
    (h : (e.openPart ∩ f.openPart).Nonempty) : e.trace ⊆ f.trace := by
  have pre : IsPreconnected e.openPart := isPreconnected_Ioo.image _ e.c.cont.continuousOn
  have sep : Disjoint f.openPart (f.trace)ᶜ := disjoint_compl_right.mono_left (image_mono Ioo_subset_Icc_self)
  have cover : e.openPart ⊆ f.openPart ∪ (f.trace)ᶜ := by
    intro x hx
    by_cases a : x ∈ f.trace
    · rcases f.endpoints a with rfl|rfl|hm
      · exact (e.unmarked hx f.start).elim
      · exact (e.unmarked hx f.stop).elim
      exact Or.inl hm
    exact Or.inr a
  have i := pre.subset_left_of_subset_union (f.c.opened _ _ f.left f.lt f.right)
    f.compact.isClosed.isOpen_compl sep cover h
  exact e.adhere.trans (closure_minimal (i.trans (image_mono Ioo_subset_Icc_self)) f.compact.isClosed)

theorem Edge.same_src [T2Space X] (o : Oriented A) {e f : Edge A V}
    (h : e.src = f.src) : e.dst = f.dst := by
  have k := o.forward _ e.chart _ f.chart _ _ _ _ e.left e.lt e.right f.left f.lt f.right h
  have w : e.dst ∈ f.trace := Edge.subset (e := e) (f := f) k ⟨_,right_mem_Icc.mpr e.lt.le,rfl⟩
  rcases f.endpoints w with u|u|u
  · exact (e.ne (h.trans u.symm)).elim
  · exact u
  exact (f.unmarked u e.stop).elim

theorem Edge.same_dst [T2Space X] (o : Oriented A) {e f : Edge A V}
    (h : e.dst = f.dst) : e.src = f.src := by
  have k := o.backward _ e.chart _ f.chart _ _ _ _ e.left e.lt e.right f.left f.lt f.right h
  have w : e.src ∈ f.trace := Edge.subset (e := e) (f := f) k ⟨_,left_mem_Icc.mpr e.lt.le,rfl⟩
  rcases f.endpoints w with u|u|u
  · exact u
  · exact (e.ne (u.trans h.symm)).elim
  exact (f.unmarked u e.start).elim

/-! ## A finite cut and its incidence bijection -/

structure Cuts (A : Set (Arc X)) (V : Set X) : Prop where
  finite : V.Finite
  cover : ∀ x, ∃ c ∈ A, c.path 0 ∈ V ∧ c.path 1 ∈ V ∧ x ∈ core A c

theorem Oriented.cuts [CompactSpace X] (o : Oriented A) :
    ∃ V : Set X, Cuts A V := by
  let U := fun c : Arc X => interior (core A c)
  have b : (univ : Set X) ⊆ ⋃ c ∈ A, U c := by
    intro x _
    obtain ⟨c,hc,hx⟩ := o.cover x
    exact mem_iUnion₂.mpr ⟨c,hc,hx⟩
  obtain ⟨S,hS,hf,hv⟩ := isCompact_univ.elim_finite_subcover_image (b := A) (c := U) (fun _ _ => isOpen_interior) b
  refine ⟨(fun c => Arc.path c 0) '' S ∪ (fun c => Arc.path c 1) '' S,⟨(hf.image _).union (hf.image _),?_⟩⟩
  intro x
  obtain ⟨c,hc,hx⟩ := mem_iUnion₂.mp (hv (mem_univ x))
  exact ⟨c,hS hc,Or.inl ⟨c,hc,rfl⟩,Or.inr ⟨c,hc,rfl⟩,interior_subset hx⟩

theorem Cuts.initial (h : Cuts A V) : {x | Initial A x} ⊆ V := by
  intro x hx
  obtain ⟨c,hc,h0,_,t,ht,e,_⟩ := h.cover x
  have a := hx c hc t ht e
  rwa [← e,a]

theorem Cuts.final (h : Cuts A V) : {x | Final A x} ⊆ V := by
  intro x hx
  obtain ⟨c,hc,_,h1,t,ht,e,_⟩ := h.cover x
  have a := hx c hc t ht e
  rwa [← e,a]

theorem Cuts.outgoing (h : Cuts A V) {x : X} (hx : x ∈ V \ {u | Final A u}) :
    ∃ e : Edge A V, e.src = x := by
  obtain ⟨c,hc,_,h1,a,ha,e,_,u⟩ := h.cover x
  have hlt := lt_of_le_of_ne ha.2 (fun b => hx.2 (u b))
  let T : Set ℝ := {t | t ∈ Ioc a 1 ∧ c.path t ∈ V}
  have hf : T.Finite := by
    apply Set.Finite.of_finite_image (f := c.path)
    · exact h.finite.subset (image_subset_iff.mpr fun _ ht => ht.2)
    apply c.inj.mono
    exact fun _ ht => ⟨ha.1.trans ht.1.1.le,ht.1.2⟩
  obtain ⟨b,hb⟩ := hf.exists_minimal ⟨1,⟨hlt,le_rfl⟩,h1⟩
  have hm : b ∈ T := hb.prop
  refine ⟨⟨c,hc,a,b,ha.1,hm.1.1,hm.1.2,e.symm ▸ hx.1,hm.2,?_⟩,e⟩
  intro t ht hv
  exact hb.not_lt (y := t) ⟨⟨ht.1,ht.2.le.trans hm.1.2⟩,hv⟩ ht.2

theorem Cuts.incoming (h : Cuts A V) {x : X} (hx : x ∈ V \ {u | Initial A u}) :
    ∃ e : Edge A V, e.dst = x := by
  obtain ⟨c,hc,h0,_,b,hb,e,u,_⟩ := h.cover x
  have hlt := lt_of_le_of_ne hb.1 (fun a => hx.2 (u a.symm))
  let T : Set ℝ := {t | t ∈ Ico 0 b ∧ c.path t ∈ V}
  have hf : T.Finite := by
    apply Set.Finite.of_finite_image (f := c.path)
    · exact h.finite.subset (image_subset_iff.mpr fun _ ht => ht.2)
    apply c.inj.mono
    exact fun _ ht => ⟨ht.1.1,ht.1.2.le.trans hb.2⟩
  obtain ⟨a,ha⟩ := hf.exists_maximal ⟨0,⟨le_rfl,hlt⟩,h0⟩
  have hm : a ∈ T := ha.prop
  refine ⟨⟨c,hc,a,b,hm.1.1,hm.1.2,hb.2,hm.2,e.symm ▸ hx.1,?_⟩,e⟩
  intro t ht hv
  exact ha.not_gt (y := t) ⟨⟨hm.1.1.trans ht.1.le,ht.2⟩,hv⟩ ht.1

theorem Edge.from_mem (e : Edge A V) : e.src ∈ V \ {x | Final A x} := by
  refine ⟨e.start,?_⟩
  intro hf
  have b := hf e.c e.chart e.a e.left_mem rfl
  exact (e.lt.trans_le e.right).ne b

theorem Edge.to_mem (e : Edge A V) : e.dst ∈ V \ {x | Initial A x} := by
  refine ⟨e.stop,?_⟩
  intro hi
  have b := hi e.c e.chart e.b e.right_mem rfl
  exact (e.left.trans_lt e.lt).ne b.symm

theorem Cuts.segment_balance [T2Space X] (h : Cuts A V) (o : Oriented A) :
    (V \ {u | Final A u}).ncard = (V \ {u | Initial A u}).ncard := by
  choose next hn using fun (x : X) (hx : x ∈ V \ {u | Final A u}) => h.outgoing hx
  refine ncard_congr (fun x hx => (next x hx).dst) (fun x hx => (next x hx).to_mem) ?_ ?_
  · intro x y hx hy e
    exact (hn x hx).symm.trans ((Edge.same_dst o e).trans (hn y hy))
  intro y hy
  obtain ⟨e,he⟩ := h.incoming hy
  exact ⟨e.src,e.from_mem,(Edge.same_src o (hn _ e.from_mem)).trans he⟩

/-- Compactness and local oriented arcs alone give equality of the two
boundary counts. No global classification of one-manifolds is used. -/
theorem Oriented.balance [T2Space X] [CompactSpace X] (o : Oriented A) :
    {u | Initial A u}.Finite ∧ {u | Final A u}.Finite ∧
      {u | Initial A u}.ncard = {u | Final A u}.ncard := by
  obtain ⟨V,h⟩ := o.cuts
  refine ⟨h.finite.subset h.initial,h.finite.subset h.final,?_⟩
  have i := ncard_sdiff_add_ncard_of_subset h.initial h.finite
  have f := ncard_sdiff_add_ncard_of_subset h.final h.finite
  rw [h.segment_balance o] at f
  exact Nat.add_left_cancel (i.trans f.symm)

/-! ## Signed endpoints and continuation -/

/-- Index all the oriented endpoints once, with initial sign -1 and final sign +1. -/
structure Boundary {Z : Type*} (A : Set (Arc X)) (e : Z → X) (s : Z → ℤ) : Prop where
  injective : Function.Injective e
  sign : ∀ z, s z = 1 ∨ s z = -1
  first : e '' {z | s z = -1} = {x | Initial A x}
  last : e '' {z | s z = 1} = {x | Final A x}

theorem Boundary.sum_zero [T2Space X] [CompactSpace X] {Z : Type*} [Fintype Z]
    {e : Z → X} {s : Z → ℤ} (h : Boundary A e s) (o : Oriented A) :
    ∑ z, s z = 0 := by
  have b := o.balance.2.2
  rw [← h.first,← h.last,ncard_image_of_injective _ h.injective,ncard_image_of_injective _ h.injective] at b
  have n (z : Z) : s z ≠ 1 ↔ s z = -1 := by have := h.sign z; omega
  rw [show {z | s z = -1} = {z | ¬ s z = 1} from Set.ext fun z => (n z).symm,
    ← Nat.card_coe_set_eq,← Nat.card_coe_set_eq] at b
  change Nat.card {z : Z // ¬ s z = 1} = Nat.card {z : Z // s z = 1} at b
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at b
  have a : (∑ z : {z : Z // s z = 1}, s z) = ∑ _z : {z : Z // s z = 1}, (1:ℤ) :=
    Finset.sum_congr rfl fun z _ => z.property
  have d : (∑ z : {z : Z // ¬ s z = 1}, s z) = ∑ _z : {z : Z // ¬ s z = 1}, (-1:ℤ) :=
    Finset.sum_congr rfl fun z _ => (n z).mp z.property
  rw [← Fintype.sum_subtype_add_sum_subtype (fun z => s z = 1) s,a,d]
  simp [b]

def ends {Y Z : Type*} (s : Y → ℤ) (t : Z → ℤ) : Y ⊕ Z → ℤ :=
  Sum.elim (-s) t

theorem continuation [T2Space X] [CompactSpace X] {Y Z : Type*} [Fintype Y] [Fintype Z]
    {e : Y ⊕ Z → X} {s : Y → ℤ} {t : Z → ℤ} (o : Oriented A)
    (h : Boundary A e (ends s t)) : (∑ i, s i) = ∑ j, t j := by
  have b := h.sum_zero o
  rw [Fintype.sum_sum_type] at b
  simp only [ends,Sum.elim_inl,Sum.elim_inr,Pi.neg_apply,Finset.sum_neg_distrib] at b
  exact (neg_add_eq_zero.mp b)

theorem Boundary.source_sign {Y Z : Type*} {e : Y ⊕ Z → X}
    {s : Y → ℤ} {t : Z → ℤ} (h : Boundary A e (ends s t)) (i : Y) :
    s i = 1 ∨ s i = -1 := by
  have b := h.sign (Sum.inl i)
  change -s i = 1 ∨ -s i = -1 at b
  omega

theorem Boundary.target_sign {Y Z : Type*} {e : Y ⊕ Z → X}
    {s : Y → ℤ} {t : Z → ℤ} (h : Boundary A e (ends s t)) (j : Z) :
    t j = 1 ∨ t j = -1 := by
  exact h.sign (Sum.inr j)

/-- A comparison with negative orientation multiplier forces the signed
count to vanish, provided the two ends are joined by oriented arcs. -/
theorem reversal [T2Space X] [CompactSpace X] {Y Z : Type*} [Fintype Y] [Fintype Z]
    {e : Y ⊕ Z → X} {s : Y → ℤ} {t : Z → ℤ} (o : Oriented A)
    (h : Boundary A e (ends s t)) (π : Y ≃ Z)
    {d : ℝ} (hd : d ≤ 0) (transport : ∀ i, 0 < d * (s i : ℝ) * (t (π i) : ℝ)) :
    ∑ i, s i = 0 := by
  have b := continuation o h
  have a (i : Y) : t (π i) = -s i := by
    have v := transport i
    rcases h.source_sign i with l|l <;> rcases h.target_sign (π i) with r|r <;>
      rw [l,r] at v ⊢ <;> norm_num at v ⊢ <;> linarith
  rw [← Equiv.sum_comp π t] at b
  simp only [a,Finset.sum_neg_distrib] at b
  exact neg_eq_self.mp b.symm

end OrientedArcs
end

open Complex Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace PinModel
namespace Count

/-! ## Pairing irreducibles and summing the two contributions -/

/-- Choose representatives only to inspect their spinors. A gauge change is
allowed to give a different unit complex scalar at each base point. -/
structure Pairing (Z M : Type*) where
  j : Z → Z
  involutive : Function.Involutive j
  field : Z → M → Spinor
  irreducible : ∀ x, ∃ p, field x p ≠ 0
  compatible : ∀ x p, SamePhase (J (field x p)) (field (j x) p)

def Signed {Z : Type*} (s : Z → ℤ) : Prop := ∀ x, s x = 1 ∨ s x = -1

def total {Z : Type*} [Fintype Z] (s : Z → ℤ) : ℤ := ∑ x, s x

theorem Pairing.free {Z M : Type*} (P : Pairing Z M) (x : Z) : P.j x ≠ x := by
  intro e
  obtain ⟨p,hp⟩ := P.irreducible x
  have b := P.compatible x p
  rw [e] at b
  exact J_free hp ((hopf_orbit _ _).mp ((hopf_orbit _ _).mpr b).symm)

theorem even_card {Z : Type*} [Fintype Z] (j : Z → Z) (hj : Function.Involutive j)
    (free : ∀ x, j x ≠ x) : Even (Fintype.card Z) := by
  let i := Fintype.equivFin Z
  let a := fun x => if i x < i (j x) then (1:ℕ) else 0
  have one (x : Z) : a x + a (j x) = 1 := by
    have h : i (j x) ≠ i x := fun e => free _ (i.injective e)
    unfold a
    rw [hj x]
    rcases lt_or_gt_of_ne h with u|u
    · simp [u,u.not_gt]
    simp [u,u.not_gt]
  have e : (∑ x, a (j x)) = ∑ x, a x := Equiv.sum_comp (hj.toPerm j) a
  have b : (∑ x : Z, (a x + a (j x))) = ∑ _x : Z, 1 := Finset.sum_congr rfl (fun x _ => one x)
  rw [Finset.sum_add_distrib,e] at b
  refine ⟨∑ x, a x,?_⟩
  simpa using b.symm

theorem signed_parity {Z : Type*} [Fintype Z] {s : Z → ℤ} (h : Signed s) :
    ∃ k : ℤ, total s = Fintype.card Z + 2*k := by
  let n := fun x => if s x = -1 then (-1:ℤ) else 0
  have a (x : Z) : s x = 1 + 2 * n x := by
    rcases h x with v|v <;> simp [n,v]
  refine ⟨∑ x, n x,?_⟩
  have e : (∑ x, s x) = ∑ x, (1 + 2*n x) := Finset.sum_congr rfl (fun x _ => a x)
  rw [total,e,Finset.sum_add_distrib,← Finset.mul_sum]
  simp

theorem Pairing.even_total {Z M : Type*} [Fintype Z] (P : Pairing Z M)
    {s : Z → ℤ} (h : Signed s) : Even (total s) := by
  obtain ⟨k,e⟩ := signed_parity h
  obtain ⟨m,b⟩ := even_card P.j P.involutive P.free
  exact ⟨(m:ℤ)+k,by omega⟩

theorem odd_total {Z M A : Type*} [Fintype Z] [Fintype A] [Unique A] (P : Pairing Z M)
    {s : Z ⊕ A → ℤ} (h : Signed s) : Odd (total s) := by
  obtain ⟨m,hm⟩ := P.even_total (s := fun z => s (Sum.inl z)) (fun z => h _)
  unfold total at *
  change (∑ z : Z, s (Sum.inl z)) = m + m at hm
  rw [Fintype.sum_sum_type,Fintype.sum_unique (fun a : A => s (Sum.inr a)),hm]
  rcases h (Sum.inr default) with q|q
  · exact ⟨m,by omega⟩
  exact ⟨m-1,by omega⟩

open Reduction OrientedArcs
variable {E D : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup D] [NormedSpace ℝ D]
variable {P : Spinor × E → D} {B : Spinor × E → Triple}
variable {G : Action E} {W : Set (Spinor × E)} {y : Triple}

/-! ## Sign of a pointwise orientation multiplier -/

theorem positive_multiplier {Z M I : Type*} [Fintype Z] [Fintype I] (pair : Pairing Z M)
    (reg : RegularFibre P B G W y)
    {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X] {A : Set (Arc X)}
    (o : Oriented A) {e : (Z ⊕ Orbits P B G W y) ⊕ I → X}
    {s : Z ⊕ Orbits P B G W y → ℤ} {t : I → ℤ}
    (h : Boundary A e (ends s t)) (π : (Z ⊕ Orbits P B G W y) ≃ I)
    {d : ℝ} (transport : ∀ i, 0 < d * (s i : ℝ) * (t (π i) : ℝ)) :
    0 < d := by
  let u := reg.unique.some
  let f : Fintype (Orbits P B G W y) := Fintype.ofSubsingleton default
  have a := odd_total pair (s := s) h.source_sign
  by_contra! hd
  have b := reversal o h π hd transport
  change total s = 0 at b
  obtain ⟨k,hk⟩ := a
  omega

/-- Global data outside the local computation. The initial end consists of
the irreducible pairs and the local orbit set L. The parameter space X is
compact with oriented arcs. The sign transport is imposed pointwise on
the two ends, before taking a sum. -/
def Continuation (L : Type*) (d : ℝ) : Prop :=
  ∃ (Z M I : Type) (_ : Fintype Z) (_ : Fintype I) (_ : Pairing Z M)
    (X : Type) (_ : TopologicalSpace X) (_ : T2Space X) (_ : CompactSpace X)
    (A : Set (Arc X)) (e : (Z ⊕ L) ⊕ I → X)
    (s : Z ⊕ L → ℤ) (t : I → ℤ) (π : (Z ⊕ L) ≃ I),
    Oriented A ∧ Boundary A e (ends s t) ∧
      ∀ i, 0 < d * (s i : ℝ) * (t (π i) : ℝ)

/-- Compatibility with sufficiently small global perturbations. This is an
input to the argument, not a construction of a gauge-theoretic moduli space. -/
def Glues (P : Spinor × E → D) (B : Spinor × E → Triple) (G : Action E) (d : ℝ) : Prop :=
  ∃ U ∈ 𝓝 (0:Spinor × E), ∀ W ∈ 𝓝 (0:Spinor × E), W ⊆ U → IsOpen W → Invariant G W →
    (∀ w ∈ W, (P w = 0 ∧ B w = 0) ↔ w = 0) →
      ∀ᶠ y in 𝓝 0, y ≠ 0 → RegularFibre P B G W y → Continuation (Orbits P B G W y) d

theorem Continuation.positive {d : ℝ} (a : Continuation (Orbits P B G W y) d)
    (reg : RegularFibre P B G W y) : 0 < d := by
  obtain ⟨Z,M,I,fZ,fI,pair,X,tX,hX,cX,A,e,s,t,π,o,h,k⟩ := a
  exact positive_multiplier pair reg o h π k

theorem Glues.positive {d : ℝ} (a : Glues P B G d)
    (loc : LocalFibre P B G) : 0 < d := by
  obtain ⟨U,hu,ha⟩ := a
  obtain ⟨W,hw,i,o,b,z,r⟩ := loc U hu
  have e := r.and (ha W hw i o b z)
  obtain ⟨y,⟨reg,join⟩,hy⟩ :=
    ((e.filter_mono (show 𝓝[≠] (0:Triple) ≤ 𝓝 0 from nhdsWithin_le_nhds)).and self_mem_nhdsWithin).exists
  exact (join hy (reg hy)).positive (reg hy)

theorem orientation {C : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C]
    [CompleteSpace C] [CompleteSpace E] {L : E ≃L[ℝ] D}
    {P : Spinor × (C × E) → C × D} {B : Spinor × (C × E) → Triple}
    {A : Action (C × E)} {Y : Action (C × D)} {d : ℝ}
    (h : Split P B L A Y)
    (glue : ∀ᶠ s in 𝓝 (0:ℝ), s ≠ 0 →
      ∀ᶠ t in 𝓝 (0:ℝ), t ≠ 0 → Glues (shifted P s) (perturb B t) A d) :
    0 < d := by
  obtain ⟨s,hs,hn⟩ :=
    ((glue.filter_mono (show 𝓝[≠] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)).and self_mem_nhdsWithin).exists
  obtain ⟨δ,hδ,ht⟩ := Metric.eventually_nhds_iff.mp (hs hn)
  obtain ⟨t,hpos,hf⟩ := h.local_perturb hn hδ
  have b : dist t 0 < δ := by rw [Real.dist_eq,sub_zero,abs_of_pos hpos.1]; exact hpos.2
  exact (ht b hpos.1.ne').positive hf

end Count
end PinModel
end
