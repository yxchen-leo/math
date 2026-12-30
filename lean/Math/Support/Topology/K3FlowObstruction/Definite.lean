module

public import Math.Support.Topology.K3FlowObstruction
public import Math.Library.LinearAlgebra.PositiveFrames
public import Math.Library.Analysis.SpinModel

@[expose] public section

/-!
# From circle motions to two four-dimensional obstructions

The gauge argument compares a real positive frame with an integral
marking. The definite argument proves a sharp metric obstruction for
E₈. It applies to the circle product and needs no smooth return action.

No unconditional counterexample to MathOverflow 239470 is formalized
here. In particular, neither the existence of the indicated smooth total
spaces nor the global inputs from four-dimensional geometry are proved.
The precise inputs occur as hypotheses, including GaugeInput in the K3
route and Diagonalization or Detection in the definite route.

The odd definite example is due here to @bravehon8690's earlier note
on Left to Solve. See the companion discussion for the literature.
Chen Yanxi (@yxchen-leo) and OpenAI Codex (gpt-6.3-astra).
-/

open Set Filter Topology
open scoped Manifold ContDiff
noncomputable section
namespace PhaseObstruction.Cubical
namespace Gauge
universe u
variable {X : Type u} [TopologicalSpace X]

/-! ## Integral marking and real comparison -/

theorem cast_root (x y : Root) :
    PositiveFrames.rootForm (PositiveFrames.scalar x) (PositiveFrames.scalar y) =
      (rootForm x y : ℝ) := by
  simp [PositiveFrames.rootForm,PositiveFrames.oriented,PositiveFrames.scalar,rootForm,oriented]

theorem cast_lattice {p : ℕ} (x y : Lat p) :
    PositiveFrames.form (PositiveFrames.embed x) (PositiveFrames.embed y) =
      (lattice x y : ℝ) := by
  unfold PositiveFrames.form PositiveFrames.embed
  simp only [Prod.map_fst,Prod.map_snd,cast_root]
  simp [lattice,dot,PositiveFrames.scalar]

theorem cast_action {p : ℕ} (x : Lat p) :
    PositiveFrames.embed (switch x) = PositiveFrames.switch (PositiveFrames.embed x) := by
  have a (v : Fin p → ℤ) : PositiveFrames.scalar (-v) = -PositiveFrames.scalar v := by
    funext i
    simp [PositiveFrames.scalar]
  simp [PositiveFrames.embed,switch,PositiveFrames.switch,a]

abbrev H := PositiveFrames.RealLat 3
abbrev V := PositiveFrames.Coord 3
abbrev Mark (X : Type*) [TopologicalSpace X] := H2 X ≃ₗ[ℤ] Lat 3

def atReal (m : Mark X) (a : H2 X) : H := PositiveFrames.embed (m a)

theorem form_eq {m : Mark X} {c : Cycle X}
    (mark : ∀ a b, intersect c a b = lattice (m a) (m b))
    {Q : H →ₗ[ℝ] H →ₗ[ℝ] ℝ}
    (agreement : ∀ a b, Q (atReal m a) (atReal m b) = (intersect c a b : ℝ)) :
    Q = PositiveFrames.pairing 3 := by
  apply PositiveFrames.pairing_unique
  intro x y
  obtain ⟨a,rfl⟩ := m.surjective x
  obtain ⟨b,rfl⟩ := m.surjective y
  rw [cast_lattice,← mark]
  exact agreement a b

theorem action_eq {m : Mark X} {r : C(X,X)}
    (mark : ∀ a, m (pull r a) = switch (m a)) {S : H →ₗ[ℝ] H}
    (agreement : ∀ a, S (atReal m a) = atReal m (pull r a)) :
    S = PositiveFrames.action := by
  apply PositiveFrames.action_unique
  intro x
  obtain ⟨a,rfl⟩ := m.surjective x
  rw [← cast_action,← mark]
  exact agreement a

/-! ## Local equations and global comparison data -/

open PinModel PinModel.Reduction

/-- The local and global inputs for the count, with a specified pointwise
orientation multiplier. No value of a signed count is given. -/
def CountData (d : ℝ) : Prop :=
  ∃ (C E D : Type) (_ : NormedAddCommGroup C) (_ : NormedSpace ℝ C)
    (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E)
    (_ : NormedAddCommGroup D) (_ : NormedSpace ℝ D)
    (_ : CompleteSpace C) (_ : CompleteSpace E) (L : E ≃L[ℝ] D)
    (P : Spinor × (C × E) → C × D) (B : Spinor × (C × E) → Triple)
    (A : Action (C × E)) (Y : Action (C × D)),
    Split P B L A Y ∧ ∀ᶠ s in 𝓝 (0:ℝ), s ≠ 0 →
      ∀ᶠ t in 𝓝 (0:ℝ), t ≠ 0 → PinModel.Count.Glues (shifted P s) (perturb B t) A d

theorem CountData.positive {d : ℝ} (h : CountData d) : 0 < d := by
  obtain ⟨C,E,D,hC,rC,hE,rE,hD,rD,cC,cE,L,P,B,A,Y,sp,glue⟩ := h
  exact PinModel.Count.orientation sp glue

/-- Comparison with the cohomology used for the index and the
determinant line, a path of frames, and the two ends of a count. -/
def Comparison (r : C(X,X)) (c : Cycle X) (m : Mark X) : Prop :=
  ∃ (Q : H →ₗ[ℝ] H →ₗ[ℝ] ℝ) (S : H →ₗ[ℝ] H) (F : ℝ → V →ₗ[ℝ] H) (T : V →ₗ[ℝ] V),
    (∀ a b, Q (atReal m a) (atReal m b) = (intersect c a b : ℝ)) ∧
    (∀ a, S (atReal m a) = atReal m (pull r a)) ∧
    (∀ t ∈ Icc (0:ℝ) 1, ∀ v : V, v ≠ 0 → 0 < Q (F t v) (F t v)) ∧
    (∀ v i, Continuous (fun t => PositiveFrames.project 3 _ (F t v) i)) ∧
    (∀ v, S (F 0 v) = F 1 (T v)) ∧ CountData (LinearMap.det T)

theorem impossible {r : C(X,X)} {m : Mark X} {c : Cycle X}
    (mark : ∀ a b, intersect c a b = lattice (m a) (m b))
    (act : ∀ a, m (pull r a) = switch (m a)) (comp : Comparison r c m) : False := by
  obtain ⟨Q,S,F,T,hQ,hS,hp,hc,hT,count⟩ := comp
  rw [form_eq mark hQ] at hp
  rw [action_eq act hS] at hT
  have h : PositiveFrames.Moving PositiveFrames.cost F := by
    refine ⟨?_,hc⟩
    intro t ht v hv
    rw [← PositiveFrames.form_square]
    exact hp t ht v hv
  exact (PositiveFrames.determinant h hT).not_gt count.positive

/-- Unproved geometric input for closed simply connected C¹ four-manifolds
carrying the indicated marked form and a self-map preserving this form. -/
def GaugeInput : Prop :=
  ∀ (F : Type u) [TopologicalSpace F] [T2Space F] [CompactSpace F]
    [SecondCountableTopology F] [SimplyConnectedSpace F]
    (s : F ≃ₜ F), COneReturn 4 s → ∀ (c : Cycle F) (m : Mark F),
      (∀ a b, intersect c a b = lattice (m a) (m b)) →
      (∀ a b, intersect c (pull (s : C(F,F)) a) (pull (s : C(F,F)) b) = intersect c a b) →
        Comparison (s : C(F,F)) c m

theorem no_return_by_counts [SimplyConnectedSpace X] (g : GaugeInput.{u})
    (J : Involution X) (mark : Carries ⟨J.flip,J.cont⟩ (@lattice 3) switch) :
    NoCOneReturn 4 J.flip := by
  intro Y tY hY cY iY s reg h
  obtain ⟨e,_⟩ := of_related (r := (⟨J.flip,J.cont⟩ : C(X,X))) (s := (s : C(Y,Y))) h
  let _ : SimplyConnectedSpace Y := e.symm.simplyConnectedSpace
  obtain ⟨c,m,b,t⟩ := mark.transfer (s := (s : C(Y,Y))) h
  apply impossible b t
  apply g Y s reg c m b
  intro a v
  rw [b,b,t,t,lattice_isometry]

theorem refutation_by_counts (construct : Realization.{u}) (g : GaugeInput.{u}) :
    ¬ (∀ (n : ℕ) (M : Type u) [MetricSpace M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (Φ : Flow ℝ M) (ε : ℝ), 0 < ε →
    ∃ Ψ : Flow ℝ M,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) 1
        (fun p : ℝ × M => Ψ p.1 p.2) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x : M, dist (Φ t x) (Ψ t x) < ε) := by
  obtain ⟨X,T,K,H,B,S,J,mark,A,M⟩ := construct
  exact J.refutation_direct (d := 4) (no_return_by_counts g J mark)

end Gauge
end PhaseObstruction.Cubical
end

open Set Filter Topology
open scoped Manifold ContDiff
noncomputable section
namespace PhaseObstruction.Cubical
namespace Definite
universe u
variable {X : Type u} [TopologicalSpace X]

/-! ## The sharp squared stretch factor for the integral E₈ lattice -/

/-- Inverse of the integral E₈ Cartan matrix in the indicated ordering. -/
def dual (y : Root) : Root :=
  ![4*y 0 + 5*y 1 + 7*y 2 + 10*y 3 + 8*y 4 + 6*y 5 + 4*y 6 + 2*y 7,
    5*y 0 + 8*y 1 + 10*y 2 + 15*y 3 + 12*y 4 + 9*y 5 + 6*y 6 + 3*y 7,
    7*y 0 + 10*y 1 + 14*y 2 + 20*y 3 + 16*y 4 + 12*y 5 + 8*y 6 + 4*y 7,
    10*y 0 + 15*y 1 + 20*y 2 + 30*y 3 + 24*y 4 + 18*y 5 + 12*y 6 + 6*y 7,
    8*y 0 + 12*y 1 + 16*y 2 + 24*y 3 + 20*y 4 + 15*y 5 + 10*y 6 + 5*y 7,
    6*y 0 + 9*y 1 + 12*y 2 + 18*y 3 + 15*y 4 + 12*y 5 + 8*y 6 + 4*y 7,
    4*y 0 + 6*y 1 + 8*y 2 + 12*y 3 + 10*y 4 + 8*y 5 + 6*y 6 + 3*y 7,
    2*y 0 + 3*y 1 + 4*y 2 + 6*y 3 + 5*y 4 + 4*y 5 + 3*y 6 + 2*y 7]

theorem dual_dot (x y : Root) : rootForm x (dual y) = dot x y := by
  simp [rootForm,oriented,dual,dot,Fin.sum_univ_eight]
  ring

theorem coordinates (x : Root) : x = ∑ i, x i • (Pi.single i 1 : Root) := by
  funext j
  simp [Finset.sum_apply,Pi.single_apply]

theorem represent (f : Root →ₗ[ℤ] ℤ) :
    ∃ y : Root, ∀ x, rootForm x y = f x := by
  refine ⟨dual (fun i => f (Pi.single i 1)), fun x => ?_⟩
  rw [dual_dot]
  conv_rhs => rw [coordinates x]
  simp only [dot,map_sum,map_smul,smul_eq_mul]

/-- Every nonzero integral functional has squared norm at least two. -/
theorem gap (f : Root →ₗ[ℤ] ℤ) (hf : f ≠ 0) :
    ∃ x : Root, x ≠ 0 ∧ 2 * rootForm x x ≤ f x ^ 2 := by
  obtain ⟨x,h⟩ := represent f
  have hx : x ≠ 0 := by
    rintro rfl
    apply hf
    refine LinearMap.ext fun y => ?_
    rw [← h]
    simp [rootForm,oriented]
  refine ⟨x,hx,?_⟩
  rw [← h]
  have a : 2 ≤ rootForm x x := by
    have z := root_pos hx
    unfold rootForm at *
    omega
  nlinarith only [a]

theorem no_test (f : Root →ₗ[ℤ] ℤ)
    (h : ∀ x, x ≠ 0 → f x ^ 2 < 2 * rootForm x x) : f = 0 := by
  by_contra hf
  obtain ⟨x,hx,b⟩ := gap f hf
  exact b.not_gt (h x hx)

theorem no_contraction {n : ℕ} (f : Root →ₗ[ℤ] Fin n → ℤ)
    (h : ∀ x, x ≠ 0 → dot (f x) (f x) < 2 * rootForm x x) : f = 0 := by
  refine LinearMap.ext fun x => funext fun i => ?_
  let g : Root →ₗ[ℤ] ℤ := (LinearMap.proj i).comp f
  have b : g = 0 := by
    apply no_test
    intro z hz
    change f z i ^ 2 < _
    rw [sq]
    apply lt_of_le_of_lt _ (h z hz)
    exact Finset.single_le_sum (f := fun j => f z j * f z j)
      (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)
  exact DFunLike.congr_fun b x

/-- Pairwise sums and differences of the half-integral coordinates.
This map attains the endpoint excluded in the preceding theorem. -/
def stretch : Root →ₗ[ℤ] Root := by
  refine {
    toFun := fun x =>
      ![2*x 1-x 3,x 0-2*x 2+x 3,-x 0+x 3-x 5,x 3-2*x 4+x 5,
        -x 0+x 5-x 7,x 5-2*x 6+x 7,x 7,-x 0+x 7],
    map_add' := ?_, map_smul' := ?_ }
  · intro x y
    funext i
    fin_cases i <;> simp <;> ring
  intro c y
  funext i
  fin_cases i <;> simp <;> ring

theorem stretch_dot (x y : Root) : dot (stretch x) (stretch y) = 2 * rootForm x y := by
  simp [dot,stretch,rootForm,oriented,Fin.sum_univ_eight]
  ring

theorem stretch_injective : Function.Injective stretch := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  by_contra h
  have a := root_pos h
  have b := stretch_dot x x
  rw [hx] at b
  simp [dot] at b
  omega

/-! ## Detection by integral functionals -/

/-- Positive and primitive in the sense needed for a closed
simply connected four-manifold. Primitivity fixes the scale of the cycle. -/
def Basic {A : Type*} [Zero A] (Q : A → A → ℤ) : Prop :=
  (∀ x, x ≠ 0 → 0 < Q x x) ∧ ∃ x y, Q x y = 1

/-- Nonzero classes can be detected by integral linear functionals
with squared norm strictly less than two. -/
def Detected {A : Type*} [AddCommGroup A] [Module ℤ A] (Q : A → A → ℤ) : Prop :=
  ∀ x, x ≠ 0 → ∃ f : A →ₗ[ℤ] ℤ, f x ≠ 0 ∧ ∀ y, y ≠ 0 → f y ^ 2 < 2 * Q y y

theorem detected_of_embedding {A : Type*} [AddCommGroup A] [Module ℤ A]
    {Q : A → A → ℤ} (q : Basic Q) {n : ℕ} (f : A →ₗ[ℤ] Fin n → ℤ)
    (h : ∀ x, dot (f x) (f x) = Q x x) : Detected Q := by
  intro x hx
  have a : f x ≠ 0 := by
    intro b
    have e := h x
    rw [b] at e
    have z : dot (0 : Fin n → ℤ) 0 = 0 := by simp [dot]
    exact (q.1 x hx).ne (z.symm.trans e)
  obtain ⟨i,hi⟩ := Function.ne_iff.mp a
  refine ⟨(LinearMap.proj i).comp f,hi,fun y hy => ?_⟩
  change f y i ^ 2 < _
  rw [sq]
  have le : f y i * f y i ≤ dot (f y) (f y) :=
    Finset.single_le_sum (f := fun j => f y j * f y j) (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)
  rw [h] at le
  linarith only [q.1 y hy,le]

theorem root_excluded {A : Type*} [AddCommGroup A] [Module ℤ A]
    {Q : A → A → ℤ} (d : Detected Q) (e : Root →ₗ[ℤ] A)
    (inj : Function.Injective e) (eq : ∀ x, Q (e x) (e x) = rootForm x x) : False := by
  let x : Root := fun _ => 1
  have hx : x ≠ 0 := fun h => (by decide : (1:ℤ) ≠ 0) (congrFun h 0)
  obtain ⟨f,hf,b⟩ := d (e x) ((map_ne_zero_iff e inj).mpr hx)
  have z : f.comp e = 0 := by
    apply no_test
    intro y hy
    rw [← eq]
    exact b (e y) ((map_ne_zero_iff e inj).mpr hy)
  exact hf (DFunLike.congr_fun z x)

section
variable {A : Type*} [AddCommGroup A] [Module ℤ A]

def sumForm (B : A → A → ℤ) (x y : Root × A) : ℤ := rootForm x.1 y.1 + B x.2 y.2

def Pos (B : A → A → ℤ) : Prop := B 0 0 = 0 ∧ ∀ y, y ≠ 0 → 0 < B y y

omit [Module ℤ A] in
theorem basic {B : A → A → ℤ} (p : Pos B) : Basic (sumForm B) := by
  constructor
  · rintro ⟨x,y⟩ h
    change 0 < rootForm x x + B y y
    by_cases hy : y = 0
    · have hx : x ≠ 0 := fun a => h (by simp [hy,a])
      rw [hy,p.1,add_zero]
      exact root_pos hx
    exact add_pos_of_nonneg_of_pos (root_nonneg x) (p.2 y hy)
  refine ⟨(fun _ => 1,0),(dual (Pi.single 0 1),0),?_⟩
  simp [sumForm,dual_dot,p.1,dot,Pi.single_apply]

theorem undetected {B : A → A → ℤ} (p : Pos B) : ¬ Detected (sumForm B) := by
  intro d
  refine root_excluded d (LinearMap.inl ℤ Root A) ?_ ?_
  · exact fun _ _ h => congrArg Prod.fst h
  intro x
  simp [sumForm,p.1]

theorem basic_pull {B : A → A → ℤ} (q : Basic B) {c : Cycle X} (m : H2 X ≃ₗ[ℤ] A)
    (mark : ∀ a b, intersect c a b = B (m a) (m b)) : Basic (intersect c) := by
  refine ⟨?_,?_⟩
  · intro x hx
    rw [mark]
    exact q.1 _ ((map_ne_zero_iff m m.injective).mpr hx)
  obtain ⟨x,y,h⟩ := q.2
  exact ⟨m.symm x,m.symm y,by rw [mark,m.apply_symm_apply,m.apply_symm_apply,h]⟩

theorem detected_push {B : A → A → ℤ} {c : Cycle X} (m : H2 X ≃ₗ[ℤ] A)
    (mark : ∀ a b, intersect c a b = B (m a) (m b))
    (h : Detected (intersect c)) : Detected B := by
  intro x hx
  obtain ⟨f,hf,b⟩ := h _ ((map_ne_zero_iff m.symm m.symm.injective).mpr hx)
  refine ⟨f.comp m.symm.toLinearMap,hf,fun y hy => ?_⟩
  have e := b _ ((map_ne_zero_iff m.symm m.symm.injective).mpr hy)
  rw [mark,m.apply_symm_apply] at e
  exact e

end

/-! ## A weakened definite four-manifold input -/

/-- A weak geometric consequence of diagonalization. No trivialization,
choice of signs, or identification of a basis is required. -/
def Detection : Prop :=
  ∀ (F : Type u) [TopologicalSpace F] [T2Space F] [CompactSpace F]
    [SecondCountableTopology F] [SimplyConnectedSpace F]
    [ChartedSpace (Coord 4) F] [IsManifold (𝓡 4) 1 F]
    (c : Cycle F), Basic (intersect c) → Detected (intersect c)

/-- The definite diagonalization theorem in cubical conventions, with
the C¹ smoothing step included. This is an external input. -/
def Diagonalization : Prop :=
  ∀ (F : Type u) [TopologicalSpace F] [T2Space F] [CompactSpace F]
    [SecondCountableTopology F] [SimplyConnectedSpace F]
    [ChartedSpace (Coord 4) F] [IsManifold (𝓡 4) 1 F]
    (c : Cycle F), Basic (intersect c) →
      ∃ (n : ℕ) (m : H2 F ≃ₗ[ℤ] Fin n → ℤ), ∀ x y, dot (m x) (m y) = intersect c x y

theorem Diagonalization.detection (h : Diagonalization.{u}) : Detection.{u} := by
  intro F t k g s r a i c b
  obtain ⟨n,m,hq⟩ := h F c b
  exact detected_of_embedding b m.toLinearMap (fun x => hq x x)

section
variable {A : Type*} [AddCommGroup A] [Module ℤ A]

theorem no_return [SimplyConnectedSpace X] (d : Detection.{u}) {B : A → A → ℤ}
    (p : Pos B) (c : Cycle X) (m : H2 X ≃ₗ[ℤ] Root × A)
    (mark : ∀ a b, intersect c a b = sumForm B (m a) (m b))
    (r : C(X,X)) : NoCOneReturn 4 r := by
  intro Y tY hY cY iY s reg h
  obtain ⟨e,_⟩ := of_related (r := r) (s := (s : C(Y,Y))) h
  let _ : SimplyConnectedSpace Y := e.symm.simplyConnectedSpace
  obtain ⟨chart,man,_⟩ := reg
  let a := (pullEquiv e).trans m
  have b (u v : H2 Y) : intersect (c.push e.toFun) u v = sumForm B (a u) (a v) := by
    rw [intersect_push]
    exact mark _ _
  exact undetected p (detected_push a b (d Y _ (basic_pull (basic p) a b)))

end

/-! ## A general circle motion and arbitrary continuous comparison maps -/

section
variable {M : Type u} [MetricSpace M] [CompactSpace M] {d : ℕ}
  [ChartedSpace (Coord (d+1)) M] [IsManifold (𝓡 (d+1)) ∞ M]

theorem forced (P : CircleMotion M) (o : NoCOneReturn d P.monodromy) (Ψ : Flow ℝ M)
    (hΨ : ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓡 (d+1))) (𝓡 (d+1)) 1 (fun z : ℝ × M => Ψ z.1 z.2))
    (T : ℝ) : ∃ x, P.phase (Ψ T x) = P.phase x := by
  by_contra! H
  obtain ⟨B,⟨V,hV,h0,h1⟩,hB⟩ := motion_of_time_map P.cont Ψ hΨ T H
  let _ : IsManifold (𝓡 (d+1)) 1 M := IsManifold.of_le (n := ∞) (by simp)
  have cls : IsClosed {x | B.phase x = 0} := isClosed_eq B.cont continuous_const
  let _ : CompactSpace B.Fiber := isCompact_iff_compactSpace.mp cls.isCompact
  obtain ⟨l⟩ := CircleMotion.change_of_homotopy P B V hV h0 h1
  exact o B.Fiber B.returnHomeomorph hB.return_map l.related

/-- Uniform separation from every time map, even if the comparison
map f has no given isotopy or flow, provided f moves the entire phase. -/
theorem separation (P : CircleMotion M) (o : NoCOneReturn d P.monodromy)
    (f : C(M,M)) (h : ∀ x, P.phase (f x) ≠ P.phase x) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ Ψ : Flow ℝ M,
      ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓡 (d+1))) (𝓡 (d+1)) 1 (fun p : ℝ × M => Ψ p.1 p.2) →
        ∀ T : ℝ, ∃ x, ε ≤ dist (f x) (Ψ T x) := by
  let _ : Fact (0 < (200:ℝ)) := period_pos
  have dc := (P.cont.comp f.continuous).dist P.cont
  obtain ⟨δ,hδ,H⟩ := isCompact_univ.exists_forall_le' dc.continuousOn
    (a := (0:ℝ)) (fun x _ => dist_pos.mpr (h x))
  obtain ⟨ε,hε,Q⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous P.cont) δ hδ
  refine ⟨ε,hε,fun Ψ hΨ T => ?_⟩
  obtain ⟨x,hx⟩ := forced P o Ψ hΨ T
  refine ⟨x,le_of_not_gt fun z => ?_⟩
  have E := Q z
  rw [hx] at E
  exact E.not_ge (H x (mem_univ x))

theorem refutation (P : CircleMotion M) (o : NoCOneReturn d P.monodromy) :
    ¬ (∀ (n : ℕ) (M : Type u) [MetricSpace M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (Φ : Flow ℝ M) (ε : ℝ), 0 < ε →
    ∃ Ψ : Flow ℝ M,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) 1
        (fun p : ℝ × M => Ψ p.1 p.2) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x : M, dist (Φ t x) (Ψ t x) < ε) := by
  let f : C(M,M) := ⟨P.act 100,P.act.continuous continuous_const continuous_id⟩
  have mv (x : M) : P.phase (f x) ≠ P.phase x := by
    change P.phase (P.act 100 x) ≠ _
    rw [P.move]
    exact fun h => Involution.half_nonzero (add_right_cancel (h.trans (zero_add _).symm))
  obtain ⟨ε,hε,E⟩ := separation P o f mv
  let Φ : Flow ℝ M := ⟨fun t x => P.act (100*t) x,
    P.act.continuous ((continuous_const (y := (100:ℝ))).mul continuous_fst) continuous_snd,
    fun t s x => by rw [mul_add,P.act.map_add],fun x => by simp [P.act.map_zero]⟩
  intro h
  obtain ⟨Ψ,hΨ,H⟩ := h (d+1) M Φ ε hε
  obtain ⟨x,hx⟩ := E Ψ hΨ 1
  have w := H 1 (right_mem_Icc.mpr zero_le_one) x
  change dist (P.act (100*1) x) (Ψ 1 x) < ε at w
  rw [mul_one] at w
  exact hx.not_gt w

end

/-! ## The product flow with no smooth structure assumed on the section -/

def rotation (X : Type u) [TopologicalSpace X] : CircleMotion (X × Circle200) := by
  refine ⟨Prod.snd,continuous_snd,⟨fun t x => (x.1,(t : Circle200) + x.2),?_,?_,?_⟩,fun _ _ => rfl⟩
  · exact (continuous_fst.comp continuous_snd).prodMk
      ((AddCircle.continuous_mk' 200 |>.comp continuous_fst).add (continuous_snd.comp continuous_snd))
  · intro t s x
    rw [AddCircle.coe_add,add_assoc]
  intro x
  simp

def sectionEquiv : X ≃ₜ (rotation X).Fiber := by
  refine ⟨⟨fun x => ⟨(x,0),rfl⟩,fun x => x.val.1,fun _ => rfl,?_⟩,?_,?_⟩
  · intro x
    exact Subtype.ext (Prod.ext rfl x.property.symm)
  · exact (continuous_id.prodMk continuous_const).subtype_mk _
  exact continuous_fst.comp continuous_subtype_val

theorem section_id (x : X) :
    (rotation X).monodromy (sectionEquiv x) = sectionEquiv x := by
  apply Subtype.ext
  change (x,((200:ℝ) : Circle200) + 0) = (x,0)
  rw [AddCircle.coe_period,zero_add]

section
variable {A : Type*} [AddCommGroup A] [Module ℤ A]

/-- The total space admits a smooth atlas. None is required on X. -/
def ProductRealization (B : A → A → ℤ) : Prop :=
  ∃ (X : Type u) (_ : TopologicalSpace X) (_ : CompactSpace X) (_ : T2Space X)
    (_ : SecondCountableTopology X) (_ : SimplyConnectedSpace X)
    (c : Cycle X) (m : H2 X ≃ₗ[ℤ] Root × A),
    (∀ a b, intersect c a b = sumForm B (m a) (m b)) ∧
      ∃ (_ : ChartedSpace (Coord 5) (X × Circle200)), IsManifold (𝓡 5) ∞ (X × Circle200)

theorem product_refutation {B : A → A → ℤ} (p : Pos B)
    (realize : ProductRealization.{u} B) (d : Detection.{u}) :
    ¬ (∀ (n : ℕ) (M : Type u) [MetricSpace M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (Φ : Flow ℝ M) (ε : ℝ), 0 < ε →
    ∃ Ψ : Flow ℝ M,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) 1
        (fun p : ℝ × M => Ψ p.1 p.2) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x : M, dist (Φ t x) (Ψ t x) < ε) := by
  obtain ⟨X,t,k,g,i,s,c,m,b,atlas,man⟩ := realize
  let _ : Fact (0 < (200:ℝ)) := period_pos
  let _ := @TopologicalSpace.metrizableSpaceMetric (X × Circle200) _
    (TopologicalSpace.metrizableSpace_of_t3_secondCountable _)
  apply refutation (d := 4) (rotation X)
  intro Y tY hY cY iY f hf h
  have o := no_return d p c m b (ContinuousMap.id X)
  exact o Y f hf (h.conjugate sectionEquiv section_id)

end

theorem odd_positive : Pos (fun x y : ℤ => x*y) := by
  refine ⟨zero_mul _,fun x hx => ?_⟩
  exact mul_self_pos.mpr hx

theorem even_positive : Pos rootForm := by
  exact ⟨by simp [rootForm,oriented],fun _ h => root_pos h⟩

/-- The odd definite example E₈ ⊕ ⟨1⟩, from the earlier written solution
by @bravehon8690 on the Left to Solve problem page. -/
theorem odd_refutation
    (realize : ProductRealization.{u} (fun x y : ℤ => x*y)) (d : Diagonalization.{u}) :
    ¬ (∀ (n : ℕ) (M : Type u) [MetricSpace M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (Φ : Flow ℝ M) (ε : ℝ), 0 < ε →
    ∃ Ψ : Flow ℝ M,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) 1
        (fun p : ℝ × M => Ψ p.1 p.2) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x : M, dist (Φ t x) (Ψ t x) < ε) := by
  exact product_refutation odd_positive realize d.detection

/-- The spin definite variant, with E₈ ⊕ E₈. -/
theorem even_refutation
    (realize : ProductRealization.{u} rootForm) (d : Diagonalization.{u}) :
    ¬ (∀ (n : ℕ) (M : Type u) [MetricSpace M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (Φ : Flow ℝ M) (ε : ℝ), 0 < ε →
    ∃ Ψ : Flow ℝ M,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) 1
        (fun p : ℝ × M => Ψ p.1 p.2) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x : M, dist (Φ t x) (Ψ t x) < ε) := by
  exact product_refutation even_positive realize d.detection

end Definite
end PhaseObstruction.Cubical
end
