module

public import Math.Library.Analysis.RadialTransport
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Tactic.Module

@[expose] public section

/-!
# Construction of all transport coefficients in normal coordinates

The symbol identity on rank-one tensors is polarized and extended to
all first derivatives. In a radial frame, only the value of the cross
term on constants is needed in addition to the principal symbol. A
cutoff is allowed to vary in the parameter directions on the diagonal.
These hypotheses yield an actual sequence of smooth coefficients,
initial values, a diagonal recursion and uniform bounds on the error.

NormalChart describes geometric data in one local trivialization. No
claim is made that a global manifold supplies this trivialization.

Chen Yanxi (@yxchen-leo) and OpenAI Codex (gpt-6.3-astra).
-/

open Set Filter Topology MeasureTheory
open scoped ContDiff
noncomputable section
namespace TraceBalance

/-! ## First jets and polarization -/

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]

def FirstOrder.glyph (D : FirstOrder E F G) (x : E) (ξ : E →L[ℝ] ℝ) : F →L[ℝ] G :=
  (D.B x).comp (ContinuousLinearMap.smulRightL ℝ E F ξ)

theorem FirstOrder.glyph_eq (D : FirstOrder E F G) (x : E) (ξ : E →L[ℝ] ℝ) (v : F) :
    D.glyph x ξ v = D.B x (ξ.smulRight v) :=
  rfl

theorem FirstOrder.glyph_smooth (D : FirstOrder E F G) {σ : E → ℝ} (h : ContDiff ℝ ∞ σ) :
    ContDiff ℝ ∞ (fun x => D.glyph x (fderiv ℝ σ x)) := by
  let L : (E →L[ℝ] ℝ) →L[ℝ] F →L[ℝ] E →L[ℝ] F := ContinuousLinearMap.smulRightL ℝ E F
  have k : ContDiff ℝ ∞ (fun z : E →L[ℝ] ℝ => L z) :=
    @ContinuousLinearMap.contDiff ℝ (E →L[ℝ] ℝ) (F →L[ℝ] E →L[ℝ] F) _ _ _ _ _ ∞ L
  have d := k.comp (contDiff_infty_iff_fderiv.mp h).2
  exact D.upper.clm_comp d

theorem FirstOrder.symbol_deriv (D : FirstOrder E F G) {σ : E → ℝ} (h : ContDiff ℝ ∞ σ)
    {f : E → F} (hf : ContDiff ℝ ∞ f) (x : E) :
    fderiv ℝ (D.symbol σ f) x =
      (D.glyph x (fderiv ℝ σ x)).comp (fderiv ℝ f x) +
      (fderiv ℝ (fun y => D.glyph y (fderiv ℝ σ y)) x).flip (f x) :=
  fderiv_clm_apply ((contDiff_infty_iff_fderiv.mp (D.glyph_smooth h)).1 x)
    ((contDiff_infty_iff_fderiv.mp hf).1 x)

def PairOp.principal (D : PairOp E F G) (x : E) (ξ : E →L[ℝ] ℝ) (L : E →L[ℝ] F) :=
  D.left.B x ((D.right.glyph x ξ).comp L) + D.left.glyph x ξ (D.right.B x L)

theorem FirstOrder.symbol_eq (D : FirstOrder E F G) (σ : E → ℝ) (f : E → F) (x : E) :
    D.symbol σ f x = D.glyph x (fderiv ℝ σ x) (f x) := rfl

theorem FirstOrder.glyph_add (D : FirstOrder E F G) (x : E)
    (ξ η : E →L[ℝ] ℝ) (u : F) :
    D.glyph x (ξ + η) u = D.glyph x ξ u + D.glyph x η u := by
  have h : (ξ + η).smulRight u = ξ.smulRight u + η.smulRight u := by
    ext
    simp [add_smul]
  simp only [glyph_eq,h,map_add]

theorem PairOp.cross_jet (D : PairOp E F G) {σ : E → ℝ} (h : ContDiff ℝ ∞ σ)
    {f : E → F} (hf : ContDiff ℝ ∞ f) (x : E) :
    D.cross σ f x = D.cross σ (fun _ => f x) x +
      D.principal x (fderiv ℝ σ x) (fderiv ℝ f x) := by
  simp only [cross, Pi.add_apply, FirstOrder.act]
  rw [D.right.symbol_deriv h hf, D.right.symbol_deriv h contDiff_const]
  simp only [FirstOrder.symbol_eq, FirstOrder.act, principal, fderiv_fun_const, Pi.zero_apply,
    ContinuousLinearMap.comp_zero, zero_add, map_add, map_zero, add_zero]
  abel

theorem PairOp.polar (D : PairOp E F G) (x : E) (ξ η : E →L[ℝ] ℝ) (u : F) :
    D.left.glyph x (ξ + η) (D.right.glyph x (ξ + η) u) =
      D.left.glyph x ξ (D.right.glyph x ξ u) +
      D.left.glyph x η (D.right.glyph x η u) +
      D.principal x ξ (η.smulRight u) := by
  have k : (D.right.glyph x ξ).comp (η.smulRight u) = η.smulRight (D.right.glyph x ξ u) := by
    ext v
    simp
  rw [principal, k]
  rw [FirstOrder.glyph_add, FirstOrder.glyph_add]
  simp only [map_add, FirstOrder.glyph_eq]
  abel

theorem PairOp.principal_sum (D : PairOp E F G) (x : E) (ξ : E →L[ℝ] ℝ)
    {ι : Type} (I : Finset ι) (L : ι → E →L[ℝ] F) :
    D.principal x ξ (∑ i ∈ I, L i) = ∑ i ∈ I, D.principal x ξ (L i) := by
  have h : (D.right.glyph x ξ).comp (∑ i ∈ I, L i) =
      ∑ i ∈ I, (D.right.glyph x ξ).comp (L i) := by
    ext v
    simp
  simp only [principal, h, map_sum, Finset.sum_add_distrib]

theorem PairOp.principal_span [FiniteDimensional ℝ E] (D : PairOp E F G)
    (x : E) (ξ : E →L[ℝ] ℝ) (v : E)
    (h : ∀ (η : E →L[ℝ] ℝ) (u : F), D.principal x ξ (η.smulRight u) = -(η v) • u)
    (L : E →L[ℝ] F) : D.principal x ξ L = -(L v) := by
  let b := Module.finBasis ℝ E
  let cov := fun i => (b.coord i).toContinuousLinearMap
  have k : L = ∑ i, (cov i).smulRight (L (b i)) := by
    ext y
    simpa [cov, -Module.Basis.sum_repr] using (congrArg L (b.sum_repr y)).symm
  rw [k, D.principal_sum]
  simp [h, Finset.sum_neg_distrib]

end

/-! ## The eikonal and radial identities -/

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]

structure NormalSymbol (D : PairOp E F G) (σ : E → ℝ)
    (R : Radial E) (x : E) where
  q : (E →L[ℝ] ℝ) → ℝ
  cliff : ∀ (ξ : E →L[ℝ] ℝ) (u : F),
    D.left.glyph x ξ (D.right.glyph x ξ u) = -q ξ • u
  eikonal : q (fderiv ℝ σ x) = σ x
  radial : ∀ η, q (fderiv ℝ σ x + η) =
    q (fderiv ℝ σ x) + q η + η (R.v x)

theorem NormalSymbol.principal [FiniteDimensional ℝ E] {D : PairOp E F G}
    {σ : E → ℝ} {R : Radial E} {x : E} (h : NormalSymbol D σ R x)
    (L : E →L[ℝ] F) : D.principal x (fderiv ℝ σ x) L = -L (R.v x) := by
  apply D.principal_span
  intro η u
  have e := D.polar x (fderiv ℝ σ x) η u
  rw [h.cliff, h.cliff, h.cliff, h.radial] at e
  apply add_left_cancel (a := -h.q (fderiv ℝ σ x) • u + -h.q η • u)
  rw [← e]
  module

theorem NormalSymbol.transport [FiniteDimensional ℝ E] {D : PairOp E F G}
    {σ : E → ℝ} {R : Radial E} {x : E} (h : NormalSymbol D σ R x)
    (hs : ContDiff ℝ ∞ σ) {f : E → F} (hf : ContDiff ℝ ∞ f)
    (j m : ℕ) (d : ℝ)
    (lo : ∀ u : F, D.cross σ (fun _ => u) x = -((m : ℝ) + d) • u) :
    D.transport σ f j m x = R.euler j f x + d • f x := by
  rw [PairOp.transport, Pi.sub_apply, Pi.smul_apply, D.cross_jet hs hf,
    lo, h.principal, Radial.euler]
  module

end

/-! ## Cutoffs constant in the active directions -/

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]

def FirstOrder.Passive (D : FirstOrder E F G) (c : E → ℝ) (x : E) : Prop :=
  ∀ u : F, D.glyph x (fderiv ℝ c x) u = 0

theorem FirstOrder.Passive.act {D : FirstOrder E F G} {c : E → ℝ} {x : E}
    (h : D.Passive c x) (hc : ContDiff ℝ ∞ c) {f : E → F} (hf : ContDiff ℝ ∞ f) :
    D.act (c • f) x = c x • D.act f x := by
  have g : D.B x ((fderiv ℝ c x).smulRight (f x)) = 0 := h (f x)
  simp only [FirstOrder.act, Pi.smul_apply', fderiv_smul (hc.differentiable (by simp) x)
    (hf.differentiable (by simp) x), map_smul, map_add, g, add_zero, smul_add]

theorem FirstOrder.symbol_scale (D : FirstOrder E F G) (σ c : E → ℝ) (f : E → F) :
    D.symbol σ (c • f) = c • D.symbol σ f := by
  funext x
  simp only [symbol_eq, Pi.smul_apply', map_smul]

theorem FirstOrder.locality (D : FirstOrder E F G) {f g : E → F} {x : E}
    (h : f =ᶠ[𝓝 x] g) : D.act f =ᶠ[𝓝 x] D.act g := by
  filter_upwards [h, h.fderiv (𝕜 := ℝ)] with y he hd
  rw [act, act, he, hd]

def PairOp.Passive (D : PairOp E F G) (c : E → ℝ) (x : E) : Prop :=
  D.left.Passive c x ∧ D.right.Passive c x

theorem PairOp.Passive.lap {D : PairOp E F G} {c : E → ℝ} {x : E}
    (h : ∀ᶠ y in 𝓝 x, D.Passive c y) (hc : ContDiff ℝ ∞ c) {f : E → F}
    (hf : ContDiff ℝ ∞ f) : D.lap (c • f) =ᶠ[𝓝 x] c • D.lap f := by
  have a : D.right.act (c • f) =ᶠ[𝓝 x] c • D.right.act f := by
    filter_upwards [h] with y hy
    exact hy.2.act hc hf
  refine (D.left.locality a).trans ?_
  filter_upwards [h] with y hy
  exact hy.1.act hc (D.right.regular hf)

theorem PairOp.Passive.cross {D : PairOp E F G} {c σ : E → ℝ} {x : E}
    (h : D.Passive c x) (hc : ContDiff ℝ ∞ c) (hs : ContDiff ℝ ∞ σ)
    {f : E → F} (hf : ContDiff ℝ ∞ f) :
    D.cross σ (c • f) x = c x • D.cross σ f x := by
  simp only [PairOp.cross, Pi.add_apply, D.right.symbol_scale, smul_add]
  rw [h.1.act hc (D.right.regular_symbol hs hf), D.left.symbol_eq, h.2.act hc hf,
    map_smul, D.left.symbol_eq]

theorem PairOp.Passive.transport {D : PairOp E F G} {c σ : E → ℝ} {x : E}
    (h : D.Passive c x) (hc : ContDiff ℝ ∞ c) (hs : ContDiff ℝ ∞ σ)
    {f : E → F} (hf : ContDiff ℝ ∞ f) (j m : ℕ) :
    D.transport σ (c • f) j m x = c x • D.transport σ f j m x := by
  simp only [PairOp.transport, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply',
    h.cross hc hs hf, smul_sub, smul_comm (c x)]

theorem PairOp.Passive.error {D : PairOp E F G} {c σ : E → ℝ} {x : E}
    (h : ∀ᶠ y in 𝓝 x, D.Passive c y) (hc : ContDiff ℝ ∞ c) (hs : ContDiff ℝ ∞ σ)
    {a : ℕ → E → F} (ha : ∀ j, ContDiff ℝ ∞ (a j)) (j m : ℕ) :
    D.error σ (fun i => c • a i) m j =ᶠ[𝓝 x] c • D.error σ a m j := by
  cases j with
  | zero =>
    filter_upwards [h] with y hy
    exact hy.transport hc hs (ha 0) 0 m
  | succ j =>
    filter_upwards [h, PairOp.Passive.lap h hc (ha j)] with y hy hl
    simp only [PairOp.error, Pi.add_apply, hy.transport hc hs (ha (j+1)), hl, Pi.smul_apply', smul_add]

end

/-! ## The local recursion and remainder -/

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {D : PairOp E F G} {m : ℕ}

structure NormalChart (D : PairOp E F G) (m : ℕ) where
  R : Radial E
  σ : E → ℝ
  phase : ContDiff ℝ ∞ σ
  c : E → ℝ
  cutoff : ContDiff ℝ ∞ c
  compact : HasCompactSupport c
  d : E → ℝ
  drift : ContDiff ℝ ∞ d
  U : Set E
  opens : IsOpen U
  inside : tsupport c ⊆ U
  sign : ∀ x ∈ U, 0 ≤ σ x
  symbol : ∀ x ∈ U, NormalSymbol D σ R x
  low : ∀ x ∈ U, ∀ u : F, D.cross σ (fun _ => u) x = -((m : ℝ) + d x) • u
  centre : ∀ x ∈ U, d (R.ray x 0) = 0
  zeros : ∀ x ∈ U, σ x = 0 → R.v x = 0
  pass : ∀ x ∈ tsupport c, σ x = 0 → ∀ᶠ y in 𝓝 x, D.Passive c y

def NormalChart.coeff (C : NormalChart D m) (b : E → F) : ℕ → E → F
  | 0 => C.R.dress C.d (C.R.extend b)
  | j+1 => C.R.inverse C.d j (-D.lap (C.coeff b j))

theorem NormalChart.smooth [FiniteDimensional ℝ E] [CompleteSpace F] (C : NormalChart D m)
    {b : E → F} (h : ContDiff ℝ ∞ b) (j : ℕ) : ContDiff ℝ ∞ (C.coeff b j) := by
  induction j with
  | zero => exact C.R.dress_smooth C.drift (C.R.extend_smooth h)
  | succ j ih => exact C.R.inverse_smooth C.drift j (D.regular ih).neg

theorem NormalChart.coeff_zero (C : NormalChart D m) (b : E → F)
    {x : E} (hx : x ∈ C.U) (h : C.σ x = 0) : C.coeff b 0 x = b x := by
  have hv := C.zeros x hx h
  rw [coeff, C.R.dress_center _ _ x hv]
  simp [Radial.extend, Radial.ray, hv]

theorem NormalChart.raw_eq [FiniteDimensional ℝ E] [CompleteSpace F] (C : NormalChart D m)
    {b : E → F} (h : ContDiff ℝ ∞ b) {x : E} (hx : x ∈ C.U) (j : ℕ) :
    D.error C.σ (C.coeff b) m j x = 0 := by
  cases j with
  | zero =>
    rw [PairOp.error, (C.symbol x hx).transport C.phase (C.smooth h 0) _ _ _ (C.low x hx),
      coeff, C.R.euler_dress C.drift (C.R.extend_smooth h) _ x (C.centre x hx),
      Radial.dress, C.R.euler_extend h, smul_zero]
  | succ j =>
    rw [PairOp.error, Pi.add_apply,
      (C.symbol x hx).transport C.phase (C.smooth h (j+1)) _ _ _ (C.low x hx),
      coeff, C.R.inverse_eq (f := -D.lap (C.coeff b j)) C.drift j
        (D.regular (C.smooth h j)).neg x (C.centre x hx),
      Pi.neg_apply, add_neg_cancel]

theorem NormalChart.eikonal (C : NormalChart D m) : D.Eikonal C.σ (tsupport C.c) := by
  intro x hx u
  have k := C.symbol x (C.inside hx)
  have e := k.cliff (fderiv ℝ C.σ x) u
  rw [k.eikonal] at e
  exact e

theorem NormalChart.local_eq [FiniteDimensional ℝ E] [CompleteSpace F] (C : NormalChart D m)
    {b : E → F} (h : ContDiff ℝ ∞ b) {x : E} (hx : x ∈ tsupport C.c) (hz : C.σ x = 0)
    (j : ℕ) :
    ∀ᶠ y in 𝓝 x, D.error C.σ (fun i => C.c • C.coeff b i) m j y = 0 := by
  have e := PairOp.Passive.error (C.pass x hx hz) C.cutoff C.phase (C.smooth h) j m
  filter_upwards [e, C.opens.mem_nhds (C.inside hx)] with y hy hy'
  rw [hy, Pi.smul_apply', C.raw_eq h hy', smul_zero]

def NormalChart.build [FiniteDimensional ℝ E] [CompleteSpace F] (C : NormalChart D m)
    (N : ℕ) {b : E → F} (h : ContDiff ℝ ∞ b) : LocalHeat D N m where
  S := tsupport C.c
  compact := C.compact
  σ := C.σ
  phase := C.phase
  sign := fun x hx => C.sign x (C.inside hx)
  eikonal := C.eikonal
  a := fun i => C.c • C.coeff b i
  regular := fun j => C.cutoff.smul (C.smooth h j)
  box := fun j => tsupport_smul_subset_left C.c (C.coeff b j)
  transport := fun _ hx hz j _ => C.local_eq h hx hz j

theorem NormalChart.leading [FiniteDimensional ℝ E] [CompleteSpace F] (C : NormalChart D m)
    (N : ℕ) {b : E → F} (h : ContDiff ℝ ∞ b) {x : E} (hx : x ∈ C.U) (hz : C.σ x = 0) :
    (C.build N h).a 0 x = C.c x • b x := by
  change C.c x • C.coeff b 0 x = _
  rw [C.coeff_zero b hx hz]

theorem NormalChart.next [FiniteDimensional ℝ E] [CompleteSpace F] (C : NormalChart D m)
    (N : ℕ) {b : E → F} (h : ContDiff ℝ ∞ b) {x : E} (hx : x ∈ tsupport C.c)
    (hz : C.σ x = 0) (j : ℕ) :
    D.lap ((C.build N h).a j) x + ((j+1 : ℕ) : ℝ) • (C.build N h).a (j+1) x = 0 := by
  let A := C.build N h
  have e : D.error C.σ A.a m (j+1) x = 0 := (C.local_eq h hx hz (j+1)).self_of_nhds
  have hU := C.inside hx
  have v := C.zeros x hU hz
  have k := C.centre x hU
  simp only [Radial.ray, v, smul_zero, add_zero] at k
  rw [PairOp.error, Pi.add_apply, (C.symbol x hU).transport C.phase (A.regular (j+1))
    _ _ _ (C.low x hU), Radial.euler, v, map_zero, k, zero_smul, zero_add, add_zero] at e
  exact e

theorem NormalChart.uniform [FiniteDimensional ℝ E] [CompleteSpace F] (C : NormalChart D m)
    {b : E → F} (h : ContDiff ℝ ∞ b) {d N : ℕ} (cut : m+d ≤ N) (L : F →L[ℝ] ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Ioc (0:ℝ) 1, ∀ x,
      ‖iteratedFDeriv ℝ d (L ∘ D.remainder N m C.σ
        (fun j => C.c • C.coeff b j) t) x‖ ≤ B :=
  (C.build N h).remainder_bound L cut

end

end TraceBalance
end
