module

public import Math.Library.Analysis.SpinEnergy
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

@[expose] public section

/-!
# Integrating a divergence in a measurable orthonormal frame

The partition and its derivative are given on a measure space. The chart
assumptions describe volume by pushforward and derivatives by component
formulas. Connection terms cancel by symmetry. Integration by parts in
each chart and the partition give the divergence formula, used in turn
for the spinor energy identity.

This proves sufficiency of chart-level hypotheses. It does not construct
charts, fields, or global analytic operators on an arbitrary manifold.
The application to the approximation problem is in Math.Support.
Chen Yanxi (@yxchen-leo) and OpenAI Codex (gpt-6.3-astra).
-/

open Set Filter Topology Module MeasureTheory
noncomputable section
namespace RelativeSphere
namespace Energy
namespace Charts

/-! ## Tensor contractions in two frames -/

/-- Coframe F and frame E with the volume factor kept separate.
The index of differentiation comes first throughout. -/
def pair (a b : Four) : ℝ := ∑ i, a i * b i

def localized (r : ℝ) (h J : Four) (D : DJ) : DJ :=
  fun i j => r * D i j + h i * J j

def toCoord (E F : DJ) (D : DJ) : DJ :=
  fun a b => ∑ i, ∑ j, E b j * F i a * D i j

abbrev Symbols := Fin 4 → Fin 4 → Four

/-- The two connection terms for a contravariant vector density. -/
def correction (G : Symbols) (g : Four) : DJ :=
  fun a b => ∑ c, (G a c c * g b - G a c b * g c)

theorem local_trace (r : ℝ) (h J : Four) (D : DJ) :
    div4 (localized r h J D) = r * div4 D + pair h J := by
  simp only [div4,localized,pair,Finset.sum_add_distrib,Finset.mul_sum]

theorem correction_trace {G : Symbols} (t : ∀ a b, G a b = G b a) (g : Four) :
    div4 (correction G g) = 0 := by
  simp only [div4,correction,Finset.sum_sub_distrib]
  rw [sub_eq_zero,Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [t i j]

theorem coordinate_trace {E F : DJ}
    (inv : ∀ i j, ∑ a, E a j * F i a = if i = j then 1 else 0) (D : DJ) :
    div4 (toCoord E F D) = div4 D := by
  unfold div4 toCoord
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  simp [← Finset.sum_mul,inv]

/-! ## An integral over the full coordinate space -/

section
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X]
  {μ : Measure X} [μ.IsAddHaarMeasure]

omit [FiniteDimensional ℝ X] in
theorem directional_L1 {f : X → ℝ} (hf : ContDiff ℝ 1 f)
    (hc : HasCompactSupport f) (v : X) :
    Integrable (fun x => fderiv ℝ f x v) μ := by
  apply Continuous.integrable_of_hasCompactSupport
  · exact (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  exact (hc.fderiv ℝ).comp_left (g := fun t => t v) rfl

theorem directional_zero {f : X → ℝ} (hf : ContDiff ℝ 1 f)
    (hc : HasCompactSupport f) (v : X) :
    ∫ x, fderiv ℝ f x v ∂μ = 0 := by
  have e := directional_L1 (μ := μ) hf hc v
  have b := hf.continuous.integrable_of_hasCompactSupport (μ := μ) hc
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := μ) (v := v)
      (f := Function.const X (1:ℝ)) (g := f)
      (by simp) (by simpa using e) (by simpa using b)
      (fun _ _ => differentiableAt_const _) (fun x _ => hf.differentiable one_ne_zero x)
  simpa using h

end

/-! ## Differentiating a vector density -/

def basis4 (i : Fin 4) : Four := Pi.single i 1

def dCoord (g : Four → Four) (z : Four) : DJ :=
  fun a b => fderiv ℝ (fun y => g y b) z (basis4 a)

theorem coordinate_zero {g : Four → Four}
    (reg : ∀ b, ContDiff ℝ 1 (fun z => g z b))
    (supp : ∀ b, HasCompactSupport (fun z => g z b)) :
    ∫ z, div4 (dCoord g z) = 0 := by
  have h (b : Fin 4) (_ : b ∈ Finset.univ) : Integrable (fun z => dCoord g z b b) :=
    directional_L1 (reg b) (supp b) (basis4 b)
  unfold div4
  rw [integral_finsetSum _ h]
  exact Finset.sum_eq_zero fun b _ => directional_zero (reg b) (supp b) (basis4 b)

def components (E : DJ) (J : Four) : Four := fun b => ∑ j, E b j * J j

def pullback (F : DJ) (h : Four) : Four := fun a => ∑ i, F i a * h i

def scalarD (b : Four → ℝ) (z : Four) : Four := fun a => fderiv ℝ b z (basis4 a)

def densityD (G : Symbols) (r : ℝ) : Four := fun a => r * ∑ c, G a c c

def conn (G : Symbols) (q : Four) : DJ := fun a b => ∑ c, G a c b * q c

def densityFlux (r b : Four → ℝ) (q : Four → Four) (z : Four) : Four :=
  fun a => r z * b z * q z a

theorem pair_change {E F : DJ}
    (inv : ∀ i j, ∑ a, E a j * F i a = if i = j then 1 else 0) (h J : Four) :
    pair (pullback F h) (components E J) = pair h J := by
  have u : toCoord E F (fun i j => h i * J j) =
      fun a b => pullback F h a * components E J b := by
    funext a b
    simp only [toCoord,pullback,components,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have e := coordinate_trace inv (fun i j => h i * J j)
  rw [u] at e
  exact e

theorem density_rule {r b : Four → ℝ} {q : Four → Four} {z : Four}
    (hr : DifferentiableAt ℝ r z) (hb : DifferentiableAt ℝ b z)
    (hq : ∀ j, DifferentiableAt ℝ (fun y => q y j) z) (i j : Fin 4) :
    dCoord (densityFlux r b q) z i j =
      r z * b z * dCoord q z i j +
        (r z * scalarD b z i + b z * scalarD r z i) * q z j := by
  simp [densityFlux,dCoord,scalarD,fderiv_fun_mul (hr.fun_mul hb) (hq j),
    fderiv_fun_mul hr hb]
  ring

theorem density_point {r b : Four → ℝ} {q : Four → Four} {z : Four}
    {G : Symbols} {E F D : DJ}
    (hr : DifferentiableAt ℝ r z) (hb : DifferentiableAt ℝ b z)
    (hq : ∀ j, DifferentiableAt ℝ (fun y => q y j) z)
    (dr : scalarD r z = densityD G (r z))
    (dq : dCoord q z = toCoord E F D - conn G (q z)) (i j : Fin 4) :
    dCoord (densityFlux r b q) z i j =
      r z * b z * toCoord E F D i j + r z * (scalarD b z i * q z j) +
      r z * b z * correction G (q z) i j := by
  rw [density_rule hr hb hq,dr,dq]
  simp only [Pi.sub_apply,densityD,conn,correction,Finset.sum_sub_distrib,← Finset.sum_mul]
  ring

theorem density_trace {r b : Four → ℝ} {q : Four → Four} {z : Four}
    {G : Symbols} {E F D : DJ} {h J : Four}
    (hr : DifferentiableAt ℝ r z) (hb : DifferentiableAt ℝ b z)
    (hq : ∀ j, DifferentiableAt ℝ (fun y => q y j) z)
    (inv : ∀ i j, ∑ a, E a j * F i a = if i = j then 1 else 0)
    (torsion : ∀ i j, G i j = G j i)
    (dr : scalarD r z = densityD G (r z)) (db : scalarD b z = pullback F h)
    (qz : q z = components E J) (dq : dCoord q z = toCoord E F D - conn G (q z)) :
    div4 (dCoord (densityFlux r b q) z) = r z * div4 (localized (b z) h J D) := by
  have w : div4 (dCoord (densityFlux r b q) z) =
      r z * b z * div4 (toCoord E F D) + r z * pair (scalarD b z) (q z) +
      r z * b z * div4 (correction G (q z)) := by
    simp only [div4,pair,density_point hr hb hq dr dq,Finset.sum_add_distrib,Finset.mul_sum]
  rw [w,coordinate_trace inv,correction_trace torsion,db,qz,pair_change inv,local_trace]
  ring

/-! ## Changing variables and summing the partition -/

section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- One coordinate patch, parametrized on all of ℝ⁴. The global
orthonormal frame need only be measurable. E and F express it and its
inverse in the chart. Only the coordinate components need to be C¹. -/
structure Patch (μ : Measure Ω) where
  carrier : Set Ω
  φ : Four → Ω
  measurable : Measurable φ
  ρ : Four → NNReal
  md : Measurable ρ
  volume_map : Measure.map φ (volume.withDensity (fun z => ρ z)) = μ.restrict carrier
  E : Four → DJ
  F : Four → DJ
  G : Four → Symbols
  inv : ∀ z i j, ∑ a, E z a j * F z i a = if i = j then 1 else 0
  torsion : ∀ z i j, G z i j = G z j i
  smoothVolume : ContDiff ℝ 1 (fun z => (ρ z : ℝ))
  dr : ∀ z, scalarD (fun z => (ρ z : ℝ)) z = densityD (G z) (ρ z)
  cutoff : Ω → ℝ
  slope : Ω → Four
  zero : ∀ x ∉ carrier, cutoff x = 0 ∧ slope x = 0
  small : HasCompactSupport (cutoff ∘ φ)
  regular : ContDiff ℝ 1 (cutoff ∘ φ)
  db : ∀ᵐ z ∂volume, scalarD (cutoff ∘ φ) z = pullback (F z) (slope (φ z))

theorem Patch.change (c : Patch μ) {f : Ω → ℝ} (i : Integrable f μ)
    (o : ∀ x ∉ c.carrier, f x = 0) :
    ∫ x, f x ∂μ = ∫ z, (c.ρ z : ℝ) * f (c.φ z) := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero o,← c.volume_map]
  rw [integral_map c.measurable.aemeasurable,integral_withDensity_eq_integral_smul c.md]
  · rfl
  rw [c.volume_map]
  exact i.restrict.aestronglyMeasurable

theorem Patch.integrable (c : Patch μ) {f : Ω → ℝ} (m : AEStronglyMeasurable f μ)
    (o : ∀ x ∉ c.carrier, f x = 0)
    (i : Integrable (fun z => (c.ρ z : ℝ) * f (c.φ z))) : Integrable f μ := by
  have h : Function.support f ⊆ c.carrier := fun x hx => by_contra fun r => hx (o x r)
  rw [← integrableOn_iff_integrable_of_support_subset h,IntegrableOn,← c.volume_map]
  rw [integrable_map_measure _ c.measurable.aemeasurable,integrable_withDensity_iff_integrable_smul c.md]
  · exact i
  rw [c.volume_map]
  exact m.restrict

def Patch.localDiv (c : Patch μ) (J : Ω → Four) (D : Ω → DJ) (x : Ω) : ℝ :=
  div4 (localized (c.cutoff x) (c.slope x) (J x) (D x))

def Patch.Regular (c : Patch μ) (J : Ω → Four) (D : Ω → DJ) : Prop :=
  AEStronglyMeasurable (c.localDiv J D) μ ∧
  ∃ q : Four → Four, (∀ j, ContDiff ℝ 1 (fun z => q z j)) ∧
    ∀ᵐ z ∂volume, q z = components (c.E z) (J (c.φ z)) ∧
      dCoord q z = toCoord (c.E z) (c.F z) (D (c.φ z)) - conn (c.G z) (q z)

theorem Patch.outside (c : Patch μ) (J : Ω → Four) (D : Ω → DJ) :
    ∀ x ∉ c.carrier, c.localDiv J D x = 0 := by
  intro x hx
  obtain ⟨a,b⟩ := c.zero x hx
  simp [localDiv,local_trace,a,b,pair]

theorem Patch.integral (c : Patch μ) {J : Ω → Four} {D : Ω → DJ}
    (h : c.Regular J D) :
    Integrable (c.localDiv J D) μ ∧ ∫ x, c.localDiv J D x ∂μ = 0 := by
  obtain ⟨m,q,reg,ae⟩ := h
  let g := densityFlux (fun z => (c.ρ z : ℝ)) (c.cutoff ∘ c.φ) q
  have rg (j : Fin 4) : ContDiff ℝ 1 (fun z => g z j) :=
    (c.smoothVolume.mul c.regular).mul (reg j)
  have sm (j : Fin 4) : HasCompactSupport (fun z => g z j) :=
    (c.small.mul_left (f := fun z => (c.ρ z : ℝ))).mul_right (f' := fun z => q z j)
  have e : (fun z => div4 (dCoord g z)) =ᵐ[volume]
      (fun z => (c.ρ z : ℝ) * c.localDiv J D (c.φ z)) := by
    filter_upwards [ae,c.db] with z a b
    exact density_trace (c.smoothVolume.differentiable one_ne_zero z)
      (c.regular.differentiable one_ne_zero z)
      (fun j => (reg j).differentiable one_ne_zero z) (c.inv z) (c.torsion z)
      (c.dr z) b a.1 a.2
  have r : Integrable (c.localDiv J D) μ := by
    apply c.integrable m (c.outside J D)
    refine Integrable.congr ?_ e
    unfold div4
    exact integrable_finsetSum _ fun j _ => directional_L1 (rg j) (sm j) (basis4 j)
  exact ⟨r,(c.change r (c.outside J D)).trans ((integral_congr_ae e.symm).trans
    (coordinate_zero rg sm))⟩

/-- Finite family with a partition and its differentiated sum. -/
structure Cover (μ : Measure Ω) where
  n : ℕ
  patch : Fin n → Patch μ
  unity : ∀ᵐ x ∂μ, ∑ i, (patch i).cutoff x = 1
  flat : ∀ᵐ x ∂μ, ∑ i, (patch i).slope x = 0

def Cover.Regular (C : Cover μ) (J : Ω → Four) (D : Ω → DJ) : Prop :=
  ∀ i, (C.patch i).Regular J D

theorem Cover.sum (C : Cover μ) (J : Ω → Four) (D : Ω → DJ) :
    (fun x => ∑ i, (C.patch i).localDiv J D x) =ᵐ[μ] fun x => div4 (D x) := by
  filter_upwards [C.unity,C.flat] with x u h
  simp only [Patch.localDiv,local_trace,Finset.sum_add_distrib,← Finset.sum_mul,u,one_mul,
    add_eq_left,pair]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j _
  have b : ∑ i, (C.patch i).slope x j = 0 := by
    simpa only [Finset.sum_apply,Pi.zero_apply] using congrFun h j
  rw [← Finset.sum_mul,b,zero_mul]

theorem Cover.stokes (C : Cover μ) (J : Ω → Four) (D : Ω → DJ)
    (h : C.Regular J D) : ∫ x, div4 (D x) ∂μ = 0 := by
  rw [← integral_congr_ae (C.sum J D)]
  rw [integral_finsetSum _ (fun i _ => ((C.patch i).integral (h i)).1)]
  exact Finset.sum_eq_zero fun i _ => ((C.patch i).integral (h i)).2

end

end Charts
end Energy
end RelativeSphere
end
