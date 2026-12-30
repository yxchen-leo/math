module

public import Math.Library.Topology.RelativeSphere
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Topology.MetricSpace.Sequences
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

/-!
# Compact perturbations and a relative zero theorem

If the linear part is Fredholm of positive index on the moving variables
and an isomorphism on the fixed variables, oddness on the fixed summand
and equivariance force zeros on every positive sphere with precompact
remainder. The hypotheses and the proof use no transversality assumption.

There are two finite-dimensional approximation arguments. The first
uses Hilbert projections on the target. The second uses distance weights
and odd symmetrization for arbitrary real normed spaces, with no linear
approximation property. Both have independent finite-dimensional tests
and share the exact closed image argument using a Fredholm parametrix.

The last part applies the normed-space result to a system of coupled
quadratic equations, assuming a bound on only one compactly embedded
component of the first unknown.

Companion to RelativeSphere.lean. No operator on a four-manifold is
constructed here.
Chen Yanxi (@yxchen-leo) and OpenAI Codex (gpt-6.3-astra).
-/

open Set Filter Topology Module
noncomputable section
namespace RelativeSphere
namespace Fredholm

/-! ## Finite-dimensional preimages and index -/

section
variable {V P : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem finite_preimage (f : V →ₗ[ℝ] P) [FiniteDimensional ℝ f.ker]
    (S : Submodule ℝ P) [FiniteDimensional ℝ S] :
    FiniteDimensional ℝ (S.comap f) := by
  obtain ⟨r,hr⟩ := f.ker.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr f.ker.subtype_injective)
  let a : S.comap f →ₗ[ℝ] S := (f.domRestrict _).codRestrict S (fun x => x.property)
  let b := r.domRestrict (S.comap f)
  apply FiniteDimensional.of_injective (a.prod b)
  apply (injective_iff_map_eq_zero _).mpr
  intro x h
  have q : f x.val = 0 := congrArg (fun z : S × f.ker => (z.1 : P)) h
  let y : f.ker := ⟨x.val,q⟩
  have hy : r x.val = y := DFunLike.congr_fun hr y
  have z : r x.val = 0 := congrArg Prod.snd h
  exact Subtype.ext (congrArg (fun a : f.ker => (a : V)) (hy.symm.trans z))

theorem preimage_rank (f : V →ₗ[ℝ] P) [FiniteDimensional ℝ f.ker]
    (S : Submodule ℝ P) [FiniteDimensional ℝ S] :
    finrank ℝ (S.comap f) = finrank ℝ ↥(f.range ⊓ S) + finrank ℝ f.ker := by
  have := finite_preimage f S
  have e := (f.domRestrict (S.comap f)).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,Submodule.map_comap_eq,LinearMap.ker_domRestrict,
    (Submodule.comapSubtypeEquivOfLe (f.ker_le_comap (p := S))).finrank_eq] at e
  exact e.symm

theorem inf_rank (B S : Submodule ℝ P) [FiniteDimensional ℝ S]
    [FiniteDimensional ℝ (P ⧸ B)] :
    finrank ℝ S ≤ finrank ℝ ↥(B ⊓ S) + finrank ℝ (P ⧸ B) := by
  have h := (B.mkQ.domRestrict S).finrank_range_add_finrank_ker
  rw [LinearMap.ker_domRestrict,Submodule.ker_mkQ,← Submodule.finrank_map_subtype_eq,
    Submodule.map_comap_subtype,inf_comm S B] at h
  have a := (B.mkQ.domRestrict S).range.finrank_le
  omega

/-- Arbitrary finite-dimensional test spaces work. They need not
project onto the whole cokernel. -/
theorem index_gap {f : V →L[ℝ] P} (h : f.IsFredholm)
    (idx : finrank ℝ (P ⧸ f.range) < finrank ℝ f.ker)
    (S : Submodule ℝ P) [FiniteDimensional ℝ S] :
    finrank ℝ S < finrank ℝ (S.comap f.toLinearMap) := by
  have : FiniteDimensional ℝ f.ker := h.finite_ker
  have : FiniteDimensional ℝ (P ⧸ f.range) := h.finite_coker
  rw [preimage_rank]
  exact (inf_rank f.range S).trans_lt (Nat.add_lt_add_left idx _)

theorem isom_rank (B : V ≃L[ℝ] P) (S : Submodule ℝ P) [FiniteDimensional ℝ S] :
    finrank ℝ S = finrank ℝ (S.comap B.toLinearEquiv.toLinearMap) := by
  let a : V →ₗ[ℝ] P := B.toLinearEquiv.toLinearMap
  have r : a.range = ⊤ := LinearMap.range_eq_top.mpr B.surjective
  have k : a.ker = ⊥ := LinearMap.ker_eq_bot.mpr B.injective
  have : FiniteDimensional ℝ a.ker := by rw [k]; infer_instance
  rw [preimage_rank a,r,k,top_inf_eq]
  simp

end

/-! ## The nonlinear remainder -/

section
variable {V W P Q : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]

def remainder (F : V × W → P × Q) (A : V →L[ℝ] P) (B : W ≃L[ℝ] Q) (x : V × W) :=
  F x - (A x.1,B x.2)

end

/-! ## Closedness from compact parameters -/

section


/-- A compact set of auxiliary parameters makes the image closed. -/
theorem closed_of_reconstruction {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] [TopologicalSpace Z] {F : X → Y} (c : Continuous F)
    {S : Set X} (s : IsClosed S) {K : Set Z} (k : IsCompact K)
    {G : Y × Z → X} (g : Continuous G) (r : ∀ x ∈ S, ∃ z ∈ K, G (F x,z) = x) :
    IsClosed (F '' S) := by
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp k
  let U : Y × K → X := fun p => G (p.1,p.2.val)
  have u : Continuous U := g.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  let D : Set (Y × K) := U ⁻¹' S ∩ {q | F (U q) = q.1}
  have d : IsClosed D := (s.preimage u).inter (isClosed_eq (c.comp u) continuous_fst)
  have e : F '' S = Prod.fst '' D := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨z,hz,ez⟩ := r x hx
      refine ⟨(F x,⟨z,hz⟩),⟨?_,?_⟩,rfl⟩
      · change G (F x,z) ∈ S
        rwa [ez]
      exact congrArg F ez
    rintro ⟨q,⟨a,b⟩,rfl⟩
    exact ⟨U q,a,b⟩
  rw [e]
  exact isClosedMap_fst_of_compactSpace _ d

end

/-! ## Finite-rank parametrix defect -/

section
variable {V P : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem defect_compact {A : V →L[ℝ] P} (fred : A.IsFredholm) (R : ℝ) :
    ∃ (D : P →L[ℝ] V) (L : Set V), IsCompact L ∧ ∀ v, ‖v‖ ≤ R → D (A v) - v ∈ L := by
  obtain ⟨p⟩ := fred.nonempty_fredholmPackage
  let D := p.quasiInverse
  let H : V →L[ℝ] V := D.comp A - ContinuousLinearMap.id ℝ V
  have a : H.toLinearMap.HasFiniteRange :=
    LinearMap.FiniteRangeSetoid.equiv_iff_hasFiniteRange.mp p.isQuasiInverse.1.equiv
  have : FiniteDimensional ℝ H.range := Module.Finite.of_fg a.fg_range
  let _ := FiniteDimensional.proper_real H.range
  let B := Metric.closedBall (0:H.range) (‖H‖ * R)
  refine ⟨D,Subtype.val '' B,(isCompact_closedBall _ _).image continuous_subtype_val,?_⟩
  intro v hv
  refine ⟨H.rangeRestrict v,?_,rfl⟩
  rw [Metric.mem_closedBall,dist_zero_right]
  exact (H.le_opNorm v).trans (mul_le_mul_of_nonneg_left hv (norm_nonneg _))

end

/-! ## Closedness on closed bounded sets -/

section
variable {V W P Q : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]

/-- Closedness on an arbitrary closed bounded set, without assuming the
ambient spaces are complete. -/
theorem closed_image {A : V →L[ℝ] P} (B : W ≃L[ℝ] Q) (fred : A.IsFredholm)
    {F : V × W → P × Q} (c : Continuous F)
    {S : Set (V × W)} (s : IsClosed S) {R : ℝ} (r : ∀ x ∈ S, ‖x‖ ≤ R)
    {K : Set (P × Q)} (k : IsCompact K) (b : ∀ x ∈ S, remainder F A B x ∈ K) :
    IsClosed (F '' S) := by
  obtain ⟨D,L,h,d⟩ := defect_compact fred R
  let G : (P × Q) × (P × Q) × V → V × W := fun y =>
    (D (y.1.1 - y.2.1.1) - y.2.2,B.symm (y.1.2 - y.2.1.2))
  have g : Continuous G := by unfold G; fun_prop
  apply closed_of_reconstruction c s (k.prod h) g
  intro x hx
  have a : ‖x.1‖ ≤ R := (norm_fst_le x).trans (r x hx)
  refine ⟨(remainder F A B x,D (A x.1) - x.1),⟨b x hx,d _ a⟩,?_⟩
  simp [G,remainder]

end

/-! ## Orthogonal approximation in inner product spaces -/

section
variable {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P]

theorem approximate {K : Set P} (k : IsCompact K) {ε : ℝ} (p : 0 < ε) :
    ∃ (S : Submodule ℝ P) (_ : FiniteDimensional ℝ S),
      ∀ x ∈ K, ‖x - S.starProjection x‖ < ε := by
  obtain ⟨t,ht,e⟩ := Metric.totallyBounded_iff.mp k.totallyBounded ε p
  let S := Submodule.span ℝ t
  have d : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite ℝ ht
  refine ⟨S,d,?_⟩
  intro x hx
  obtain ⟨y,hy,h⟩ := Set.mem_iUnion₂.mp (e hx)
  rw [Submodule.starProjection_minimal]
  refine lt_of_le_of_lt (ciInf_le ?_ (⟨y,Submodule.subset_span hy⟩ : S)) ?_
  · exact ⟨0,by rintro _ ⟨v,rfl⟩; exact norm_nonneg _⟩
  exact (dist_eq_norm x y) ▸ (Metric.mem_ball.mp h)

theorem recover (S : Submodule ℝ P) [FiniteDimensional ℝ S]
    {x y : P} (hx : x ∈ S) (hy : S.orthogonalProjectionOnto y = 0) :
    (y-x) - S.starProjection (y-x) = y := by
  have a : S.starProjection x = x := Submodule.starProjection_eq_self_iff.mpr hx
  have b : S.starProjection y = 0 := by rw [Submodule.starProjection_apply,hy]; rfl
  rw [map_sub,a,b]
  abel

end

/-! ## The projected sphere problem -/

section
variable {V W P Q : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup P] [InnerProductSpace ℝ P]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]

def cut (S : Submodule ℝ P) (T : Submodule ℝ Q)
    [FiniteDimensional ℝ S] [FiniteDimensional ℝ T]
    (y : P × Q) : S × T := (S.orthogonalProjectionOnto y.1,T.orthogonalProjectionOnto y.2)

def includePair {U : Submodule ℝ V} {D : Submodule ℝ W} (x : U × D) : V × W := (x.1.val,x.2.val)

theorem include_norm {U : Submodule ℝ V} {D : Submodule ℝ W} (x : U × D) :
    ‖includePair x‖ = ‖x‖ := by
  rfl

theorem continuous_include {U : Submodule ℝ V} {D : Submodule ℝ W} :
    Continuous (includePair (U := U) (D := D)) := by
  exact (continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)

theorem cut_flip (S : Submodule ℝ P) (T : Submodule ℝ Q)
    [FiniteDimensional ℝ S] [FiniteDimensional ℝ T]
    (y : P × Q) : cut S T (flip y) = flip (cut S T y) := by
  change (S.orthogonalProjectionOnto (-y.1),_) = (-_,_)
  rw [map_neg]
  rfl

theorem cut_neg (S : Submodule ℝ P) (T : Submodule ℝ Q)
    [FiniteDimensional ℝ S] [FiniteDimensional ℝ T]
    (y : P × Q) : cut S T (-y) = -cut S T y := by
  simp [cut]

theorem projected_zero {U : Submodule ℝ V} {D : Submodule ℝ W}
    [FiniteDimensional ℝ U] [FiniteDimensional ℝ D]
    {S : Submodule ℝ P} {T : Submodule ℝ Q} [FiniteDimensional ℝ S] [FiniteDimensional ℝ T]
    (less : finrank ℝ S < finrank ℝ U) (same : finrank ℝ T = finrank ℝ D)
    {R : ℝ} (p : 0 < R) {F : V × W → P × Q} (c : Continuous F)
    (eq : ∀ x, F (flip x) = flip (F x))
    (odd : ∀ w, F (0,-w) = -F (0,w)) :
    ∃ x : U × D, ‖includePair x‖ = R ∧ cut S T (F (includePair x)) = 0 := by
  let f : U × D → S × T := cut S T ∘ F ∘ includePair
  have a : Continuous f := by
    have q : Continuous (cut S T) := by unfold cut; fun_prop
    exact q.comp (c.comp continuous_include)
  have e (x : U × D) (_ : ‖x‖ = R) : f (flip x) = flip (f x) := by
    change cut S T (F (flip (includePair x))) = _
    rw [eq,cut_flip]
    rfl
  have o (w : D) (_ : ‖((0:U),w)‖ = R) : f (0,-w) = -f (0,w) := by
    change cut S T (F (0,-w.val)) = _
    rw [odd,cut_neg]
    rfl
  exact finite_zero less same p a.continuousOn e o

end

/-! ## Arbitrary precision by orthogonal projection -/

section
variable {V W P Q : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup P] [InnerProductSpace ℝ P]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]

theorem small {A : V →L[ℝ] P} (B : W ≃L[ℝ] Q) (fred : A.IsFredholm)
    (idx : finrank ℝ (P ⧸ A.range) < finrank ℝ A.ker) {F : V × W → P × Q}
    (c : Continuous F) (eq : ∀ x, F (flip x) = flip (F x))
    (odd : ∀ w, F (0,-w) = -F (0,w))
    {R : ℝ} (p : 0 < R) {K : Set (P × Q)} (k : IsCompact K)
    (b : ∀ x, ‖x‖ = R → remainder F A B x ∈ K) {ε : ℝ} (e : 0 < ε) :
    ∃ x, ‖x‖ = R ∧ ‖F x‖ < ε := by
  obtain ⟨S,hS,s⟩ := approximate (k.image continuous_fst) e
  obtain ⟨T,hT,t⟩ := approximate (k.image continuous_snd) e
  have : FiniteDimensional ℝ A.ker := fred.finite_ker
  have : FiniteDimensional ℝ B.toLinearEquiv.toLinearMap.ker := by
    rw [LinearMap.ker_eq_bot.mpr B.injective]
    infer_instance
  have := finite_preimage A.toLinearMap S
  have := finite_preimage B.toLinearEquiv.toLinearMap T
  obtain ⟨x,hx,z⟩ := projected_zero (index_gap fred idx S) (isom_rank B T) p c eq odd
  let y := includePair x
  have u := s _ (Set.mem_image_of_mem Prod.fst (b y hx))
  have v := t _ (Set.mem_image_of_mem Prod.snd (b y hx))
  have a : S.orthogonalProjectionOnto (F y).1 = 0 := congrArg Prod.fst z
  have d : T.orthogonalProjectionOnto (F y).2 = 0 := congrArg Prod.snd z
  have ha : A y.1 ∈ S := x.1.property
  have hb : B y.2 ∈ T := x.2.property
  change ‖(F y).1 - A y.1 - S.starProjection ((F y).1 - A y.1)‖ < ε at u
  change ‖(F y).2 - B y.2 - T.starProjection ((F y).2 - B y.2)‖ < ε at v
  rw [recover S ha a] at u
  rw [recover T hb d] at v
  exact ⟨y,hx,max_lt u v⟩

end

/-! ## A zero for inner product space targets -/

section
variable {V W P Q : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup P] [InnerProductSpace ℝ P]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]

/-- A positive-index compact perturbation with the mixed symmetry must
vanish on every positive sphere on which its remainder is precompact. -/
theorem sphere {A : V →L[ℝ] P} (B : W ≃L[ℝ] Q) (fred : A.IsFredholm)
    (idx : finrank ℝ (P ⧸ A.range) < finrank ℝ A.ker) {F : V × W → P × Q}
    (c : Continuous F) (eq : ∀ x, F (flip x) = flip (F x))
    (odd : ∀ w, F (0,-w) = -F (0,w))
    {R : ℝ} (p : 0 < R) {K : Set (P × Q)} (k : IsCompact K)
    (b : ∀ x, ‖x‖ = R → remainder F A B x ∈ K) :
    ∃ x, ‖x‖ = R ∧ F x = 0 := by
  let S := Metric.sphere (0:V × W) R
  have mem (x : V × W) : x ∈ S ↔ ‖x‖ = R := by simp [S]
  have h : IsClosed (F '' S) := closed_image B fred c Metric.isClosed_sphere
    (R := R) (fun x hx => ((mem x).mp hx).le) k (fun x hx => b x ((mem x).mp hx))
  have t : (0:P × Q) ∈ closure (F '' S) := by
    apply Metric.mem_closure_iff.mpr
    intro ε e
    obtain ⟨x,hx,a⟩ := small B fred idx c eq odd p k b e
    exact ⟨F x,⟨x,(mem x).mpr hx,rfl⟩,by rwa [dist_zero_left]⟩
  rw [h.closure_eq] at t
  obtain ⟨x,hx,z⟩ := t
  exact ⟨x,(mem x).mp hx,z⟩

end

/-! ## Nonlinear odd approximation on arbitrary normed spaces -/

section
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

def weight (ρ : ℝ) (x y : P) : ℝ := max (ρ - dist x y) 0

def mass (ρ : ℝ) (s : Finset P) (x : P) : ℝ := ∑ y ∈ s, weight ρ x y

def average (ρ : ℝ) (s : Finset P) (x : P) : P :=
  (max (ρ/2) (mass ρ s x))⁻¹ • ∑ y ∈ s, weight ρ x y • y

theorem continuous_average {ρ : ℝ} (h : 0 < ρ) (s : Finset P) :
    Continuous (average ρ s) := by
  have a : Continuous (mass ρ s) := by unfold mass weight; fun_prop
  have b : ∀ x, max (ρ/2) (mass ρ s x) ≠ 0 := fun _ => (lt_of_lt_of_le (half_pos h) (le_max_left ..)).ne'
  exact ((continuous_const.max a).inv₀ b).smul (by unfold weight; fun_prop)

theorem average_mem (ρ : ℝ) (s : Finset P) (x : P) :
    average ρ s x ∈ Submodule.span ℝ (s : Set P) := by
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun y hy => ?_)
  exact Submodule.smul_mem _ _ (Submodule.subset_span hy)

theorem weight_bound (ρ : ℝ) (x y : P) : ‖weight ρ x y • (x-y)‖ ≤ weight ρ x y * ρ := by
  have n : 0 ≤ weight ρ x y := le_max_right ..
  rw [norm_smul,Real.norm_of_nonneg n,← dist_eq_norm]
  rcases le_total (dist x y) ρ with h|h
  · exact mul_le_mul_of_nonneg_left h n
  simp [weight,max_eq_right (sub_nonpos.mpr h)]

theorem average_close {ρ : ℝ} (h : 0 < ρ) {s : Finset P} {x : P}
    (e : ∃ y ∈ s, dist x y < ρ / 2) : ‖x - average ρ s x‖ ≤ ρ := by
  obtain ⟨y,hy,dy⟩ := e
  have z : ρ / 2 ≤ mass ρ s x := by
    apply le_trans (b := weight ρ x y) _ (Finset.single_le_sum (f := weight ρ x) (fun _ _ => le_max_right ..) hy)
    exact le_trans (by linarith : ρ / 2 ≤ ρ - dist x y) (le_max_left ..)
  have p := (half_pos h).trans_le z
  let u := ∑ a ∈ s, weight ρ x a • (x-a)
  have b : ‖u‖ ≤ mass ρ s x * ρ := by
    rw [mass,Finset.sum_mul]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => weight_bound _ _ _)
  have a : x - average ρ s x = (mass ρ s x)⁻¹ • u := by
    unfold average u
    rw [max_eq_right z]
    simp only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul]
    rw [show (∑ i ∈ s,weight ρ x i) = mass ρ s x from rfl,inv_smul_smul₀ p.ne']
  rw [a,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr p.le)]
  exact (inv_mul_le_iff₀ p).mpr b

def oddPart (f : P → P) (x : P) := (2:ℝ)⁻¹ • (f x - f (-x))

theorem oddPart_neg (f : P → P) (x : P) : oddPart f (-x) = -oddPart f x := by
  simp [oddPart,← smul_neg]

theorem oddPart_bound {f : P → P} {x : P} {ε : ℝ}
    (h : ‖x - f x‖ ≤ ε / 2) (k : ‖-x - f (-x)‖ ≤ ε / 2) (p : 0 < ε) :
    ‖x - oddPart f x‖ < ε := by
  have a : x - oddPart f x = (2:ℝ)⁻¹ • ((x - f x) - (-x - f (-x))) := by
    rw [show (x - f x) - (-x - f (-x)) = (2:ℝ) • x - (f x - f (-x)) by rw [two_smul]; abel]
    rw [smul_sub,inv_smul_smul₀ two_ne_zero]
    rfl
  rw [a,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2⁻¹)]
  have z := norm_sub_le (x - f x) (-x - f (-x))
  linarith

/-- Continuous odd approximation in a finite-dimensional subspace.
No bounded linear approximation property is required. -/
theorem odd_approx {K : Set P} (k : IsCompact K) {ε : ℝ} (p : 0 < ε) :
    ∃ (S : Submodule ℝ P) (_ : FiniteDimensional ℝ S) (f : P → S),
      Continuous f ∧ (∀ x, f (-x) = -f x) ∧ ∀ x ∈ K, ‖x - (f x : P)‖ < ε := by
  classical
  have h := k.union (k.image continuous_neg)
  obtain ⟨t,ht,e⟩ := Metric.totallyBounded_iff.mp h.totallyBounded _ (half_pos (half_pos p))
  let s := ht.toFinset
  let S := Submodule.span ℝ (s : Set P)
  let a := average (ε/2) s
  have mem (x : P) : oddPart a x ∈ S := by
    exact S.smul_mem _ (S.sub_mem (average_mem _ _ _) (average_mem _ _ _))
  have u (x : P) (hx : x ∈ K ∪ Neg.neg '' K) : ‖x - a x‖ ≤ ε / 2 := by
    obtain ⟨y,hy,z⟩ := Set.mem_iUnion₂.mp (e hx)
    exact average_close (half_pos p) ⟨y,by simpa [s] using hy,z⟩
  refine ⟨S,FiniteDimensional.span_of_finite ℝ s.finite_toSet,fun x => ⟨_,mem x⟩,?_,?_,?_⟩
  · have ca : Continuous a := continuous_average (half_pos p) _
    exact (continuous_const.smul (ca.sub (ca.comp continuous_neg))).subtype_mk _
  · exact fun x => Subtype.ext (oddPart_neg _ x)
  intro x hx
  exact oddPart_bound (u x (Or.inl hx)) (u (-x) (Or.inr ⟨x,hx,rfl⟩)) p

end

/-! ## Passing to a zero in general normed spaces -/

section
variable {V W P Q : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]

theorem remainder_flip (A : V →L[ℝ] P) (B : W ≃L[ℝ] Q)
    {F : V × W → P × Q} (eq : ∀ x, F (flip x) = flip (F x)) (x : V × W) :
    remainder F A B (flip x) = flip (remainder F A B x) := by
  unfold remainder
  rw [eq,map_sub]
  change flip _ - (A (-x.1),B x.2) = flip _ - (-A x.1,B x.2)
  rw [map_neg]

theorem remainder_odd (A : V →L[ℝ] P) (B : W ≃L[ℝ] Q)
    {F : V × W → P × Q} (odd : ∀ w, F (0,-w) = -F (0,w)) (w : W) :
    remainder F A B (0,-w) = -remainder F A B (0,w) := by
  unfold remainder
  rw [odd]
  ext <;> simp
  abel

theorem remainder_continuous (A : V →L[ℝ] P) (B : W ≃L[ℝ] Q)
    {F : V × W → P × Q} (c : Continuous F) : Continuous (remainder F A B) := by
  exact c.sub ((A.continuous.comp continuous_fst).prodMk (B.continuous.comp continuous_snd))

theorem finite_approximation {A : V →L[ℝ] P} {B : W ≃L[ℝ] Q}
    {S : Submodule ℝ P} {T : Submodule ℝ Q} [FiniteDimensional ℝ S] [FiniteDimensional ℝ T]
    (less : finrank ℝ S < finrank ℝ (S.comap A.toLinearMap))
    (same : finrank ℝ T = finrank ℝ (T.comap B.toLinearEquiv.toLinearMap))
    [FiniteDimensional ℝ (S.comap A.toLinearMap)]
    [FiniteDimensional ℝ (T.comap B.toLinearEquiv.toLinearMap)]
    {R : ℝ} (p : 0 < R) {H : V × W → P × Q} (c : Continuous H)
    (eq : ∀ x, H (flip x) = flip (H x)) (odd : ∀ w, H (0,-w) = -H (0,w))
    {f : P → S} {g : Q → T} (cf : Continuous f) (cg : Continuous g)
    (of' : ∀ x, f (-x) = -f x) (og : ∀ x, g (-x) = -g x) :
    ∃ x, ‖x‖ = R ∧ A x.1 + (f (H x).1 : P) = 0 ∧ B x.2 + (g (H x).2 : Q) = 0 := by
  let U := S.comap A.toLinearMap
  let D := T.comap B.toLinearEquiv.toLinearMap
  let a : U → S := fun x => ⟨A x.val,x.property⟩
  let b : D → T := fun x => ⟨B x.val,x.property⟩
  let C : U × D → P × Q := H ∘ includePair
  let G : U × D → S × T := fun x => (a x.1 + f (C x).1,b x.2 + g (C x).2)
  have ca : Continuous a := (A.continuous.comp continuous_subtype_val).subtype_mk _
  have cb : Continuous b := (B.continuous.comp continuous_subtype_val).subtype_mk _
  have cc : Continuous C := c.comp continuous_include
  have d : Continuous G := by unfold G; fun_prop
  have e (x : U × D) (_ : ‖x‖ = R) : G (flip x) = flip (G x) := by
    have q : C (flip x) = flip (C x) := eq (includePair x)
    have m (u : U) : a (-u) = -a u := Subtype.ext (map_neg A u.val)
    unfold G
    rw [q]
    change (a (-x.1) + f (-(C x).1),_) = (-(a x.1 + f (C x).1),_)
    rw [of',m,neg_add]
    rfl
  have o (w : D) (_ : ‖((0:U),w)‖ = R) : G (0,-w) = -G (0,w) := by
    have q : C (0,-w) = -C (0,w) := odd w.val
    have m : b (-w) = -b w := Subtype.ext (map_neg B w.val)
    have z : a 0 = 0 := Subtype.ext (map_zero A)
    unfold G
    rw [q]
    simp [m,z,of',og,add_comm]
  obtain ⟨x,hx,y⟩ := finite_zero less same p d.continuousOn e o
  exact ⟨includePair x,hx,congrArg (fun r : S × T => r.1.val) y,congrArg (fun r : S × T => r.2.val) y⟩

theorem small_normed {A : V →L[ℝ] P} (B : W ≃L[ℝ] Q) (fred : A.IsFredholm)
    (idx : finrank ℝ (P ⧸ A.range) < finrank ℝ A.ker) {F : V × W → P × Q}
    (c : Continuous F) (eq : ∀ x, F (flip x) = flip (F x))
    (odd : ∀ w, F (0,-w) = -F (0,w))
    {R : ℝ} (p : 0 < R) {K : Set (P × Q)} (k : IsCompact K)
    (b : ∀ x, ‖x‖ = R → remainder F A B x ∈ K) {ε : ℝ} (e : 0 < ε) :
    ∃ x, ‖x‖ = R ∧ ‖F x‖ < ε := by
  obtain ⟨S,hS,f,cf,of',u⟩ := odd_approx (k.image continuous_fst) e
  obtain ⟨T,hT,g,cg,og,v⟩ := odd_approx (k.image continuous_snd) e
  have : FiniteDimensional ℝ A.ker := fred.finite_ker
  have : FiniteDimensional ℝ B.toLinearEquiv.toLinearMap.ker := by
    rw [LinearMap.ker_eq_bot.mpr B.injective]
    infer_instance
  have := finite_preimage A.toLinearMap S
  have := finite_preimage B.toLinearEquiv.toLinearMap T
  obtain ⟨x,hx,a,d⟩ := finite_approximation (A := A) (B := B) (index_gap fred idx S) (isom_rank B T) p
    (remainder_continuous A B c) (remainder_flip A B eq) (remainder_odd A B odd) cf cg of' og
  have m := u _ (Set.mem_image_of_mem Prod.fst (b x hx))
  have n := v _ (Set.mem_image_of_mem Prod.snd (b x hx))
  have r : (remainder F A B x).1 - (f (remainder F A B x).1 : P) = (F x).1 := by
    change ((F x).1 - A x.1) - (f (remainder F A B x).1 : P) = _
    rw [sub_sub,a,sub_zero]
  have s : (remainder F A B x).2 - (g (remainder F A B x).2 : Q) = (F x).2 := by
    change ((F x).2 - B x.2) - (g (remainder F A B x).2 : Q) = _
    rw [sub_sub,d,sub_zero]
  rw [r] at m
  rw [s] at n
  exact ⟨x,hx,max_lt m n⟩

/-- In normed spaces a positive-index compact perturbation with the mixed symmetry must
vanish on every positive sphere on which its remainder is precompact. -/
theorem sphere_normed {A : V →L[ℝ] P} (B : W ≃L[ℝ] Q) (fred : A.IsFredholm)
    (idx : finrank ℝ (P ⧸ A.range) < finrank ℝ A.ker) {F : V × W → P × Q}
    (c : Continuous F) (eq : ∀ x, F (flip x) = flip (F x))
    (odd : ∀ w, F (0,-w) = -F (0,w))
    {R : ℝ} (p : 0 < R) {K : Set (P × Q)} (k : IsCompact K)
    (b : ∀ x, ‖x‖ = R → remainder F A B x ∈ K) :
    ∃ x, ‖x‖ = R ∧ F x = 0 := by
  let S := Metric.sphere (0:V × W) R
  have mem (x : V × W) : x ∈ S ↔ ‖x‖ = R := by simp [S]
  have h : IsClosed (F '' S) := closed_image B fred c Metric.isClosed_sphere
    (R := R) (fun x hx => ((mem x).mp hx).le) k (fun x hx => b x ((mem x).mp hx))
  have t : (0:P × Q) ∈ closure (F '' S) := by
    apply Metric.mem_closure_iff.mpr
    intro ε e
    obtain ⟨x,hx,a⟩ := small_normed B fred idx c eq odd p k b e
    exact ⟨F x,⟨x,(mem x).mpr hx,rfl⟩,by rwa [dist_zero_left]⟩
  rw [h.closure_eq] at t
  obtain ⟨x,hx,z⟩ := t
  exact ⟨x,(mem x).mp hx,z⟩

theorem rank_bound {A : V →L[ℝ] P} (B : W ≃L[ℝ] Q) (fred : A.IsFredholm)
    {F : V × W → P × Q} (c : Continuous F) (eq : ∀ x, F (flip x) = flip (F x))
    (odd : ∀ w, F (0,-w) = -F (0,w))
    (compact : ∀ R > (0:ℝ), ∃ K, IsCompact K ∧ ∀ x, ‖x‖ = R → remainder F A B x ∈ K)
    (bounded : ∃ D : ℝ, ∀ x, F x = 0 → ‖x‖ ≤ D) :
    finrank ℝ A.ker ≤ finrank ℝ (P ⧸ A.range) := by
  by_contra! h
  obtain ⟨D,d⟩ := bounded
  have r : 0 < max D 0 + 1 := by positivity
  obtain ⟨K,k,e⟩ := compact _ r
  obtain ⟨x,hx,z⟩ := sphere_normed B fred h c eq odd r k e
  exact (d x z).not_gt (by rw [hx]; linarith [le_max_left D 0])

end

/-! ## An estimate using a second observation on the kernel -/

section
variable {V P : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem linear_estimate {A : V →L[ℝ] P} (h : A.IsFredholm)
    {i : V →L[ℝ] X} (joint : ∀ v, A v = 0 → i v = 0 → v = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ v, ‖v‖ ≤ C * max ‖A v‖ ‖i v‖ := by
  let F := A.prod i
  obtain ⟨D,L,k,d⟩ := defect_compact h 1
  let G : (P × X) × V → V := fun y => D y.1.1 - y.2
  have g : Continuous G := by unfold G; fun_prop
  have a : IsClosed (F '' Metric.sphere 0 1) := by
    apply closed_of_reconstruction F.continuous Metric.isClosed_sphere k g
    intro v hv
    rw [Metric.mem_sphere,dist_zero_right] at hv
    refine ⟨_,d v hv.le,?_⟩
    change D (A v) - (D (A v) - v) = v
    abel
  have b : (0:P × X) ∈ (F '' Metric.sphere 0 1)ᶜ := by
    rintro ⟨v,hv,e⟩
    have z := joint v (congrArg Prod.fst e) (congrArg Prod.snd e)
    simp [z] at hv
  obtain ⟨r,hr,u⟩ := Metric.isOpen_iff.mp a.isOpen_compl 0 b
  refine ⟨r⁻¹,by positivity,?_⟩
  intro v
  by_cases z : v = 0
  · simp [z]
  have t : r ≤ ‖F (un v)‖ := by
    by_contra! w
    exact u (Metric.mem_ball.mpr (by rwa [dist_zero_right] : dist (F (un v)) 0 < r))
      ⟨un v,by rw [Metric.mem_sphere,dist_zero_right,un_norm z],rfl⟩
  rw [un,map_smul,norm_smul,Real.norm_of_nonneg (by positivity),le_inv_mul_iff₀ (norm_pos_iff.mpr z),mul_comm] at t
  exact (le_inv_mul_iff₀ hr).mpr t

end

/-! ## A quadratic system with two compact embeddings -/

section
variable {V W P Q : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable (A : V →L[ℝ] P) (B : W ≃L[ℝ] Q) (i : V →L[ℝ] X) (j : W →L[ℝ] Y)
  (C : Y →L[ℝ] X →L[ℝ] P) (q : X →L[ℝ] X →L[ℝ] Q)

/-- A Dirac-type equation coupled to a quadratic equation. -/
def system (x : V × W) : P × Q :=
  (A x.1 + C (j x.2) (i x.1),B x.2 - q (i x.1) (i x.1))

theorem system_cont : Continuous (system A B i j C q) := by
  unfold system
  fun_prop

theorem system_flip (x : V × W) :
    system A B i j C q (flip x) = flip (system A B i j C q x) := by
  change system A B i j C q (-x.1,x.2) = _
  simp [system,flip,add_comm]

theorem system_odd (w : W) :
    system A B i j C q (0,-w) = -system A B i j C q (0,w) := by
  simp [system]

theorem system_compact (ci : IsCompactOperator i.toLinearMap)
    (cj : IsCompactOperator j.toLinearMap) (R : ℝ) :
    ∃ K, IsCompact K ∧ ∀ x, ‖x‖ = R → remainder (system A B i j C q) A B x ∈ K := by
  obtain ⟨L,l,u⟩ := ci.image_closedBall_subset_compact R
  obtain ⟨Z,z,v⟩ := cj.image_closedBall_subset_compact R
  let f : X × Y → P × Q := fun x => (C x.2 x.1,-q x.1 x.1)
  refine ⟨_,(l.prod z).image (show Continuous f by unfold f; fun_prop),?_⟩
  intro x hx
  refine ⟨(i x.1,j x.2),⟨u ?_,v ?_⟩,?_⟩
  · exact ⟨x.1,by rw [Metric.mem_closedBall,dist_zero_right]; exact (norm_fst_le x).trans hx.le,rfl⟩
  · exact ⟨x.2,by rw [Metric.mem_closedBall,dist_zero_right]; exact (norm_snd_le x).trans hx.le,rfl⟩
  ext <;> simp [remainder,system,f]

theorem fixed_bound {x : V × W} (e : system A B i j C q x = 0)
    {D : ℝ} (h : ‖i x.1‖ ≤ D) :
    ‖x.2‖ ≤ ‖B.symm.toContinuousLinearMap‖ * (‖q‖ * D * D) := by
  have a : B x.2 - q (i x.1) (i x.1) = 0 := congrArg Prod.snd e
  have v := sub_eq_zero.mp a
  have r : ‖x.2‖ ≤ ‖B.symm.toContinuousLinearMap‖ * ‖B x.2‖ := by
    simpa using B.symm.toContinuousLinearMap.le_opNorm (B x.2)
  apply r.trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [v]
  refine (q.le_opNorm₂ _ _).trans ?_
  have hd := (norm_nonneg _).trans h
  gcongr

theorem moving_bound {x : V × W} (e : system A B i j C q x = 0)
    {D : ℝ} (h : ‖i x.1‖ ≤ D) {T : ℝ} (t : ‖x.2‖ ≤ T) :
    ‖A x.1‖ ≤ ‖C‖ * (‖j‖ * T) * D := by
  have a : A x.1 + C (j x.2) (i x.1) = 0 := congrArg Prod.fst e
  rw [eq_neg_of_add_eq_zero_left a,norm_neg]
  refine (C.le_opNorm₂ _ _).trans ?_
  have z := (j.le_opNorm x.2).trans (mul_le_mul_of_nonneg_left t (norm_nonneg _))
  have ht := (norm_nonneg _).trans t
  gcongr

theorem system_bounded (h : A.IsFredholm)
    (joint : ∀ v, A v = 0 → i v = 0 → v = 0)
    {D : ℝ} (small : ∀ x, system A B i j C q x = 0 → ‖i x.1‖ ≤ D) :
    ∃ N, ∀ x, system A B i j C q x = 0 → ‖x‖ ≤ N := by
  obtain ⟨K,p,k⟩ := linear_estimate h joint
  let T := ‖B.symm.toContinuousLinearMap‖ * (‖q‖ * D * D)
  refine ⟨max (K * max (‖C‖ * (‖j‖ * T) * D) D) T,?_⟩
  intro x e
  have a := small x e
  have t := fixed_bound A B i j C q e a
  have u := moving_bound A B i j C q e a t
  exact max_le_max ((k x.1).trans (mul_le_mul_of_nonneg_left (max_le_max u a) p.le)) t

theorem system_rank (h : A.IsFredholm)
    (ci : IsCompactOperator i.toLinearMap) (cj : IsCompactOperator j.toLinearMap)
    (joint : ∀ v, A v = 0 → i v = 0 → v = 0)
    {D : ℝ} (bound : ∀ x, system A B i j C q x = 0 → ‖i x.1‖ ≤ D) :
    finrank ℝ A.ker ≤ finrank ℝ (P ⧸ A.range) := by
  exact rank_bound B h (system_cont A B i j C q) (system_flip A B i j C q)
    (system_odd A B i j C q) (fun R _ => system_compact A B i j C q ci cj R)
    (system_bounded A B i j C q h joint bound)

end

end Fredholm
end RelativeSphere
end
