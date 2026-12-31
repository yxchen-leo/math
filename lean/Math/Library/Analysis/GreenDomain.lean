module

public import Math.Library.Analysis.GreenPair
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Tactic.Module
public import Mathlib.Analysis.LocallyConvex.HahnBanach

@[expose] public section

/-!
# From a graph estimate to the paired spectrum

Work on a complete domain V, compactly and densely embedded by J into F,
with T landing in E. The reduced inverse is obtained on a complement
cut out by orthogonality in F. A graph estimate gives closed range and a
finite-dimensional kernel by compactness. For the opposite operator U a
uniform commutator bound for smoothing, together with convergence on the
domain, gives regularity on the formal adjoint graph. This identifies
the two nullities used in the common spectrum. These assumptions still
need geometric verification in any particular application.

Chen Yanxi (@yxchen-leo) and OpenAI Codex (gpt-6.3-astra).
-/

open Set Filter Topology Module Module.End
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section
namespace GreenPair

/-! ## The domain and the harmonic subspace -/

section
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [CompleteSpace E] [CompleteSpace F]
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {J : V →L[ℝ] F} {T : V →L[ℝ] E}

def harmonic (J : V →L[ℝ] F) (T : V →L[ℝ] E) : Submodule ℝ F :=
  T.ker.map J.toLinearMap

def transverse (J : V →L[ℝ] F) (T : V →L[ℝ] E) : Submodule ℝ V :=
  (harmonic J T)ᗮ.comap J.toLinearMap

structure Domain (J : V →L[ℝ] F) (T : V →L[ℝ] E) : Prop where
  inj : Function.Injective J
  dense : DenseRange J
  compact : IsCompactOperator J
  closed : IsClosed (T.range : Set E)
  left : FiniteDimensional ℝ T.rangeᗮ
  right : FiniteDimensional ℝ (harmonic J T)

omit [CompleteSpace F] in
theorem Domain.of_fredholm (inj : Function.Injective J) (dense : DenseRange J)
    (compact : IsCompactOperator J) (h : T.IsFredholm) : Domain J T := by
  have : FiniteDimensional ℝ T.ker := h.finite_ker
  have : FiniteDimensional ℝ (E ⧸ T.range) := h.finite_coker
  have : CompleteSpace T.range := h.isClosed_range.completeSpace_coe
  exact ⟨inj, dense, compact, h.isClosed_range,
    (T.range.quotientEquivOfIsCompl _ T.range.isCompl_orthogonal).finiteDimensional,
    (Submodule.equivMapOfInjective J.toLinearMap inj T.ker).finiteDimensional⟩

omit [CompleteSpace E] [CompleteSpace F] in
theorem closed_transverse (J : V →L[ℝ] F) (T : V →L[ℝ] E) :
    IsClosed (transverse J T : Set V) :=
  (harmonic J T).isClosed_orthogonal.preimage J.continuous

def restricted (J : V →L[ℝ] F) (T : V →L[ℝ] E) : transverse J T →L[ℝ] T.range :=
  T.rangeRestrict.comp (transverse J T).subtypeL

end

/-! ## The restriction is bijective -/

section
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [CompleteSpace E] [CompleteSpace F]
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {J : V →L[ℝ] F} {T : V →L[ℝ] E}
variable (H : Domain J T)

omit [CompleteSpace E] [CompleteSpace F] in
theorem Domain.transverse_zero (H : Domain J T) {v : V}
    (h : v ∈ transverse J T) (e : T v = 0) : v = 0 := by
  have a : J v ∈ harmonic J T := ⟨v,e,rfl⟩
  have k := inner_self_eq_zero.mp ((Submodule.mem_orthogonal (harmonic J T) _).mp h _ a)
  exact H.inj (k.trans (map_zero J).symm)

include H in
omit [CompleteSpace E] [CompleteSpace F] in
theorem Domain.bijective : Function.Bijective (restricted J T) := by
  constructor
  · intro x y h
    have e : T (x : V) = T (y : V) := congrArg Subtype.val h
    exact Subtype.ext (sub_eq_zero.mp (H.transverse_zero
      ((transverse J T).sub_mem x.property y.property) (by rw [map_sub, e, sub_self])))
  · have : FiniteDimensional ℝ (harmonic J T) := H.right
    rintro ⟨x,v,rfl⟩
    obtain ⟨u,hu,e⟩ := (harmonic J T).starProjection_apply_mem (J v)
    refine ⟨⟨v-u,?_⟩,?_⟩
    · change J (v-u) ∈ (harmonic J T)ᗮ
      rw [map_sub, show J u = _ from e]
      exact Submodule.sub_starProjection_mem_orthogonal _
    · apply Subtype.ext
      change T (v-u) = T v
      rw [map_sub, show T u = 0 from hu, sub_zero]

end

/-! ## Constructing and testing the reduced inverse -/

section
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [CompleteSpace E] [CompleteSpace F]
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {J : V →L[ℝ] F} {T : V →L[ℝ] E}
variable [CompleteSpace V] (H : Domain J T)

def Domain.equiv (P : Domain J T) : transverse J T ≃L[ℝ] T.range :=
  have : CompleteSpace T.range := P.closed.completeSpace_coe
  have : CompleteSpace (transverse J T) := (closed_transverse J T).completeSpace_coe
  ContinuousLinearEquiv.ofBijective (restricted J T)
    (LinearMap.ker_eq_bot.mpr P.bijective.1) (LinearMap.range_eq_top.mpr P.bijective.2)

def Domain.project (P : Domain J T) : E →L[ℝ] T.range :=
  have : CompleteSpace T.range := P.closed.completeSpace_coe
  T.range.orthogonalProjectionOnto

def Domain.lift (P : Domain J T) : E →L[ℝ] V :=
  (transverse J T).subtypeL.comp (P.equiv.symm.toContinuousLinearMap.comp P.project)

def Domain.green (P : Domain J T) : E →L[ℝ] F := J.comp P.lift

omit [CompleteSpace F] in
theorem Domain.green_compact : IsCompactOperator H.green :=
  H.compact.comp_clm H.lift

omit [CompleteSpace F] in
theorem Domain.perpendicular (x : E) : H.green x ∈ (harmonic J T)ᗮ :=
  (H.equiv.symm (H.project x)).property

omit [CompleteSpace F] in
theorem Domain.identity (x : E) : T (H.lift x) = (H.project x : E) :=
  congrArg Subtype.val (H.equiv.apply_symm_apply (H.project x))

omit [CompleteSpace F] in
theorem Domain.on_range (v : V) : T (H.lift (T v)) = T v := by
  have : CompleteSpace T.range := H.closed.completeSpace_coe
  rw [H.identity]
  exact congrArg Subtype.val
    (T.range.orthogonalProjectionOnto_mem_subspace_eq_self ⟨T v,v,rfl⟩)

omit [CompleteSpace F] in
theorem Domain.modulo (v : V) : J v - H.green (T v) ∈ harmonic J T := by
  exact ⟨v - H.lift (T v),show T (v - H.lift (T v)) = 0 by
    rw [map_sub, H.on_range, sub_self], map_sub J _ _⟩

omit [CompleteSpace F] in
theorem Domain.zero (x : E) : H.green x = 0 ↔ x ∈ T.rangeᗮ := by
  have : CompleteSpace T.range := H.closed.completeSpace_coe
  rw [← Submodule.orthogonalProjectionOnto_eq_zero_iff]
  change J (H.lift x) = 0 ↔ H.project x = 0
  constructor
  · intro h
    have hx : H.lift x = 0 := H.inj (h.trans (map_zero J).symm)
    apply Subtype.ext
    rw [← H.identity, hx, map_zero]
    rfl
  · intro h
    simp [lift, h]

theorem Domain.adjoint_zero (y : F) :
    ContinuousLinearMap.adjoint H.green y = 0 ↔ y ∈ harmonic J T := by
  have : FiniteDimensional ℝ (harmonic J T) := H.right
  constructor
  · intro hy
    let W := harmonic J T
    have e (x : E) : ⟪y,H.green x⟫ = 0 := by
      rw [← H.green.adjoint_inner_left, hy, inner_zero_left]
    let z := y - W.starProjection y
    have hz : z ∈ Wᗮ := Submodule.sub_starProjection_mem_orthogonal _
    have g (x : E) : ⟪z,H.green x⟫ = 0 := by
      rw [show z = y - W.starProjection y from rfl, inner_sub_left, e,
        (W.mem_orthogonal _).mp (H.perpendicular x) _ (W.starProjection_apply_mem y), sub_zero]
    have k (v : V) : ⟪z,J v⟫ = 0 := by
      have a := (W.mem_orthogonal' _).mp hz _ (H.modulo v)
      rwa [inner_sub_right, g, sub_zero] at a
    have n : ⟪z,z⟫ = 0 :=
      H.dense.induction_on (p := fun w => ⟪z,w⟫ = 0) z
        (isClosed_eq (continuous_const.inner continuous_id) continuous_const) k
    exact W.starProjection_eq_self_iff.mp (sub_eq_zero.mp (inner_self_eq_zero.mp n)).symm
  · intro hy
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    rw [H.green.adjoint_inner_left]
    exact (Submodule.mem_orthogonal _ _).mp (H.perpendicular _) _ hy

theorem Domain.paired : ParametrixMap H.green (finrank ℝ T.rangeᗮ)
    (finrank ℝ (harmonic J T)) := by
  have a : Null H.green = T.rangeᗮ := Submodule.ext fun x => H.zero x
  have b : Null (ContinuousLinearMap.adjoint H.green) = harmonic J T :=
    Submodule.ext fun y => H.adjoint_zero y
  exact ⟨H.green_compact,by rw [a]; exact H.left,by rw [b]; exact H.right,
    by rw [a], by rw [b]⟩

def Formal (J : V →L[ℝ] F) (T : V →L[ℝ] E) (x : E) (y : F) : Prop :=
  ∀ v, ⟪x, T v⟫ = ⟪y, J v⟫

theorem Domain.forward (v : V) :
    Derivative (ContinuousLinearMap.adjoint H.green) (J v) (T v) := by
  rw [Derivative, ContinuousLinearMap.adjoint_adjoint]
  constructor
  · intro x hx
    exact (Submodule.mem_orthogonal' _ _).mp ((H.zero x).mp hx) _ ⟨v,rfl⟩
  · rw [H.adjoint_zero, ← neg_sub]
    exact (harmonic J T).neg_mem (H.modulo v)

theorem Domain.reverse {x : E} {y : F} (h : Formal J T x y) :
    Derivative H.green x y := by
  have a : y ∈ (harmonic J T)ᗮ := by
    apply (Submodule.mem_orthogonal' _ _).mpr
    rintro _ ⟨v,hv,rfl⟩
    change ⟪y,J v⟫ = 0
    rw [← h v, show T v = 0 from hv, inner_zero_right]
  refine ⟨fun w hw => (Submodule.mem_orthogonal _ _).mp a _ ((H.adjoint_zero w).mp hw), ?_⟩
  rw [H.zero]
  apply (Submodule.mem_orthogonal' _ _).mpr
  rintro _ ⟨v,rfl⟩
  change ⟪ContinuousLinearMap.adjoint H.green y - x,T v⟫ = 0
  rw [inner_sub_left, H.green.adjoint_inner_left, h v, ← inner_sub_right]
  have k := (Submodule.mem_orthogonal' _ _).mp a _ (H.modulo v)
  rwa [← neg_sub, inner_neg_right, neg_eq_zero]

def Plus (J : V →L[ℝ] F) (T : V →L[ℝ] E) (x z : E) : Prop :=
  ∃ v, Formal J T x (J v) ∧ T v = z

def Minus (J : V →L[ℝ] F) (T : V →L[ℝ] E) (y w : F) : Prop :=
  ∃ v, J v = y ∧ Formal J T (T v) w

theorem Domain.plus {x z : E} (h : Plus J T x z) : Laplace H.green x z := by
  obtain ⟨v,hv,rfl⟩ := h
  exact ⟨J v, H.reverse hv, H.forward v⟩

theorem Domain.minus {y w : F} (h : Minus J T y w) :
    Laplace (ContinuousLinearMap.adjoint H.green) y w := by
  obtain ⟨v,rfl,hv⟩ := h
  exact ⟨T v, H.forward v, by rw [ContinuousLinearMap.adjoint_adjoint]; exact H.reverse hv⟩

def Diagonalizes {ι : Type} (Q : E → E → Prop) (k : ℕ)
    (c : ι → ℝ) (b : HilbertBasis (Fin k ⊕ ι) ℝ E) : Prop :=
  ∀ f g, Q f g → ∀ i,
    ⟪b i,g⟫ = Sum.elim (fun _ => (0:ℝ)) c i * ⟪b i,f⟫

include H in
theorem Domain.spectrum {k l : ℕ}
    (hk : finrank ℝ T.rangeᗮ = k) (hl : finrank ℝ (harmonic J T) = l) :
    ∃ (ι : Type) (_ : Countable ι) (c : ι → ℝ)
      (b : HilbertBasis (Fin k ⊕ ι) ℝ E) (e : HilbertBasis (Fin l ⊕ ι) ℝ F),
      (∀ i, 0 < c i) ∧ Diagonalizes (Plus J T) k c b ∧ Diagonalizes (Minus J T) l c e := by
  subst k
  subst l
  obtain ⟨ι,m,c,b,e,pos,a,d⟩ := H.paired.bases
  exact ⟨ι,m,c,b,e,pos, fun _ _ h => a _ _ (H.plus h), fun _ _ h => d _ _ (H.minus h)⟩

end

/-! ## Closed range and finite kernel by compactness -/

section
variable {V Y Z : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {J : V →L[ℝ] Y} {T : V →L[ℝ] Z}

def Estimate (J : V →L[ℝ] Y) (T : V →L[ℝ] Z) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ v, ‖v‖ ≤ C * (‖J v‖ + ‖T v‖)

theorem Estimate.embedding (h : Estimate J T) : IsClosedEmbedding (J.prod T) := by
  obtain ⟨C,p,h⟩ := h
  refine ((J.prod T).antilipschitz_of_bound (K := ⟨C*2,by positivity⟩)
    ?_).isClosedEmbedding (J.prod T).uniformContinuous
  intro v
  change ‖v‖ ≤ C * 2 * ‖(J v,T v)‖
  rw [Prod.norm_def,mul_assoc]
  refine (h v).trans (mul_le_mul_of_nonneg_left ?_ p)
  exact (add_le_add (le_max_left _ _) (le_max_right _ _)).trans_eq (two_mul _).symm

theorem Estimate.finite (h : Estimate J T) (a : IsCompactOperator J) :
    FiniteDimensional ℝ T.ker := by
  obtain ⟨K,k,b⟩ := a.image_closedBall_subset_compact 1
  have e := h.embedding.isCompact_preimage (k.prod (isCompact_singleton (x := (0:Z))))
  have g := T.isClosed_ker.isClosedEmbedding_subtypeVal.isCompact_preimage e
  apply (isCompactOperator_id_iff_finiteDimensional (𝕜 := ℝ)).mp
  apply (isCompactOperator_iff_image_closedBall_subset_compact
    (LinearMap.id (R := ℝ) (M := ↥T.ker)) zero_lt_one).mpr
  refine ⟨_,g,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨b ⟨x.val,by simpa using hx,rfl⟩,x.property⟩

theorem Estimate.closed_image (h : Estimate J T) (a : IsCompactOperator J)
    {S : Set V} (s : IsClosed S) (v : S ⊆ Metric.closedBall 0 1) :
    IsClosed (T '' S) := by
  obtain ⟨K,k,b⟩ := a.image_closedBall_subset_compact 1
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp k
  let A := (fun p : K × Z => (p.1.val,p.2)) ⁻¹' ((J.prod T) '' S)
  have e : IsClosed A := (h.embedding.isClosedMap _ s).preimage
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  have eq : Prod.snd '' A = T '' S := by
    ext z
    constructor
    · rintro ⟨p,⟨x,hx,f⟩,rfl⟩
      exact ⟨x,hx,congrArg Prod.snd f⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨(⟨J x,b ⟨x,v hx,rfl⟩⟩,T x),⟨x,hx,rfl⟩,rfl⟩
  exact eq ▸ isClosedMap_snd_of_compactSpace _ e

theorem Estimate.anti (h : Estimate J T) (a : IsCompactOperator J)
    {W : Submodule ℝ V} (w : IsClosed (W : Set V))
    (u : ∀ x ∈ W, T x = 0 → x = 0) :
    ∃ C : NNReal, AntilipschitzWith C (T.comp W.subtypeL) := by
  have b := h.closed_image a (w.inter (Metric.isClosed_sphere (x := 0) (ε := 1)))
    (inter_subset_right.trans Metric.sphere_subset_closedBall)
  have n : 0 ∉ T '' ((W : Set V) ∩ Metric.sphere 0 1) := by
    rintro ⟨x,⟨hx,m⟩,e⟩
    simp [u _ hx e] at m
  obtain ⟨δ,d,l⟩ := Metric.mem_nhds_iff.mp (b.isOpen_compl.mem_nhds n)
  refine ⟨⟨δ⁻¹,by positivity⟩,(T.comp W.subtypeL).antilipschitz_of_bound ?_⟩
  intro x
  change ‖(x : V)‖ ≤ δ⁻¹ * ‖T (x : V)‖
  by_cases e : (x : V) = 0
  · simp [e]
  have p := norm_pos_iff.mpr e
  have m : δ ≤ ‖T (‖(x : V)‖⁻¹ • (x : V))‖ := by
    by_contra! j
    apply l (Metric.mem_ball.mpr ((dist_zero_right _).trans_lt j))
    refine ⟨_,⟨W.smul_mem _ x.property,?_⟩,rfl⟩
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos
      (inv_pos.mpr p), inv_mul_cancel₀ p.ne']
  rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr p),
    le_inv_mul_iff₀ p,mul_comm] at m
  exact (le_inv_mul_iff₀ d).mpr m

theorem Estimate.closed_range (h : Estimate J T) (a : IsCompactOperator J)
    :
    IsClosed (T.range : Set Z) := by
  have := h.finite a
  obtain ⟨W,w,u⟩ := (Submodule.ClosedComplemented.of_finiteDimensional T.ker).exists_isClosed_isCompl
  let _ : CompleteSpace W := w.completeSpace_coe
  obtain ⟨_,b⟩ := h.anti a w (Submodule.disjoint_def.mp u.disjoint.symm)
  have e : (T.range : Set Z) = Set.range (T.comp W.subtypeL) := by
    ext z
    constructor
    · rintro ⟨x,rfl⟩
      obtain ⟨y,hy,v,hv,rfl⟩ := Submodule.mem_sup.mp
        (show x ∈ T.ker ⊔ W by rw [u.sup_eq_top]; trivial)
      refine ⟨⟨v,hv⟩,?_⟩
      change T v = T (y + v)
      rw [map_add, show T y = 0 from hy, zero_add]
    · rintro ⟨x,rfl⟩
      exact ⟨x,rfl⟩
  exact e.symm ▸ b.isClosed_range (T.comp W.subtypeL).uniformContinuous

theorem Estimate.fredholm [CompleteSpace Z] (h : Estimate J T) (a : IsCompactOperator J)
    (e : T.range.CoFG) :
    T.IsFredholm := by
  have s := h.closed_range a
  let _ : CompleteSpace T.range := s.completeSpace_coe
  have sur : Function.Surjective T.rangeRestrict := by
    rintro ⟨_,x,rfl⟩
    exact ⟨x,rfl⟩
  have q := h.finite a
  refine ⟨?_,s,q,e,Submodule.ClosedComplemented.of_finiteDimensional T.ker⟩
  have b : IsOpenQuotientMap T.rangeRestrict := ⟨sur,T.rangeRestrict.continuous,
    T.rangeRestrict.isOpenMap sur⟩
  exact b.isQuotientMap

end

/-! ## Hilbert space consequences -/

section
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [CompleteSpace E] [CompleteSpace F]
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {J : V →L[ℝ] F} {T : V →L[ℝ] E}
variable [CompleteSpace V]

omit [CompleteSpace F] in
theorem Estimate.hilbert (h : Estimate J T) (a : IsCompactOperator J)
    (e : FiniteDimensional ℝ T.rangeᗮ) :
    T.IsFredholm := by
  have s := h.closed_range a
  let _ : CompleteSpace T.range := s.completeSpace_coe
  exact h.fredholm a
    (T.range.quotientEquivOfIsCompl _ T.range.isCompl_orthogonal).symm.finiteDimensional

omit [CompleteSpace F] in
theorem Domain.of_estimate (inj : Function.Injective J) (dense : DenseRange J)
    (a : IsCompactOperator J) (h : Estimate J T)
    (e : FiniteDimensional ℝ T.rangeᗮ) :
    Domain J T := by
  exact Domain.of_fredholm inj dense a (h.hilbert a e)

end

/-! ## Recovery of the opposite nullspace -/

section
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [CompleteSpace E] [CompleteSpace F]
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {J : V →L[ℝ] F} {T : V →L[ℝ] E}
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {K : W →L[ℝ] E} {U : W →L[ℝ] F}
  [CompleteSpace V] [CompleteSpace W]

structure Core (J : V →L[ℝ] F) (T : V →L[ℝ] E) (K : W →L[ℝ] E)
    (U : W →L[ℝ] F) : Prop where
  pair : ∀ w, Formal J T (K w) (U w)
  approximate : ∀ x, Formal J T x 0 → (x,(0:F)) ∈ closure (Set.range (K.prod U))

omit [CompleteSpace V] [CompleteSpace E] [CompleteSpace F] in
theorem Core.kernel (p : Core J T K U) (a : Estimate K U) :
    T.rangeᗮ = harmonic K U := by
  ext x
  rw [Submodule.mem_orthogonal']
  constructor
  · intro e
    have q := p.approximate x fun v => (e _ ⟨v,rfl⟩).trans (inner_zero_left _).symm
    rw [a.embedding.isClosed_range.closure_eq] at q
    obtain ⟨w,g⟩ := q
    exact ⟨w, congrArg Prod.snd g, congrArg Prod.fst g⟩
  · rintro ⟨w,hw,rfl⟩ _ ⟨v,rfl⟩
    change ⟪K w,T v⟫ = 0
    rw [p.pair w,show U w = 0 from hw,inner_zero_left]

omit [CompleteSpace V] [CompleteSpace E] [CompleteSpace F] in
theorem Core.rank (p : Core J T K U) (a : Estimate K U) (i : Function.Injective K) :
    finrank ℝ T.rangeᗮ = finrank ℝ U.ker := by
  rw [p.kernel a]
  exact (Submodule.equivMapOfInjective K.toLinearMap i U.ker).finrank_eq.symm

omit [CompleteSpace F] in
theorem Domain.of_pair (inj : Function.Injective J) (dense : DenseRange J)
    (a : IsCompactOperator J) (h : Estimate J T)
    (b : IsCompactOperator K)
    (e : Estimate K U) (i : Function.Injective K) (p : Core J T K U) :
    Domain J T := by
  apply Domain.of_estimate inj dense a h
  rw [p.kernel e]
  have := e.finite b
  exact (Submodule.equivMapOfInjective K.toLinearMap i U.ker).finiteDimensional

structure Smoothing (J : V →L[ℝ] F) (T : V →L[ℝ] E) (K : W →L[ℝ] E)
    (U : W →L[ℝ] F) (S : ℕ → E →L[ℝ] W) (R : ℕ → F →L[ℝ] F) : Prop where
  pair : ∀ w, Formal J T (K w) (U w)
  dense : DenseRange K
  primal : ∀ x, Tendsto (fun n => K (S n x)) atTop (𝓝 x)
  dual : ∀ y, Tendsto (fun n => R n y) atTop (𝓝 y)
  onDomain : ∀ w, Tendsto (fun n => U (S n (K w))) atTop (𝓝 (U w))
  bounded : ∃ C : ℝ, 0 < C ∧ ∀ x y, Formal J T x y → ∀ n, ‖U (S n x) - R n y‖ ≤ C * ‖x‖

omit [CompleteSpace V] [CompleteSpace W] [CompleteSpace E] [CompleteSpace F] in
theorem Formal.sub {x x' : E} {y y' : F} (h : Formal J T x y) (g : Formal J T x' y') :
    Formal J T (x-x') (y-y') := by
  intro v
  rw [inner_sub_left,inner_sub_left,h v,g v]

end

/-! ## A commutator criterion for regularity -/

section
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [CompleteSpace E] [CompleteSpace F]
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {J : V →L[ℝ] F} {T : V →L[ℝ] E}
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {K : W →L[ℝ] E} {U : W →L[ℝ] F}
  [CompleteSpace V] [CompleteSpace W]
variable {S : ℕ → E →L[ℝ] W} {R : ℕ → F →L[ℝ] F}

omit [CompleteSpace V] [CompleteSpace W] [CompleteSpace E] [CompleteSpace F] in
theorem Smoothing.converges (h : Smoothing J T K U S R) {x : E} {y : F}
    (p : Formal J T x y) : Tendsto (fun n => U (S n x)) atTop (𝓝 y) := by
  have z : Tendsto (fun n => U (S n x) - R n y) atTop (𝓝 0) := by
    obtain ⟨C,hC,c⟩ := h.bounded
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨w,hw⟩ := h.dense.exists_dist_lt x (show 0 < ε/2/C by positivity)
    rw [dist_eq_norm,lt_div_iff₀ hC,mul_comm] at hw
    have d := (h.onDomain w).sub (h.dual (U w))
    rw [sub_self] at d
    filter_upwards [Metric.tendsto_nhds.mp d (ε/2) (half_pos hε)] with n hn
    rw [dist_zero_right] at hn ⊢
    have a := (c _ _ (p.sub (h.pair w)) n).trans_lt hw
    rw [map_sub,map_sub,map_sub,sub_sub_sub_comm] at a
    exact (norm_le_norm_sub_add _ (U (S n (K w)) - R n (U w))).trans_lt
      ((add_lt_add a hn).trans_eq (add_halves ε))
  simpa using z.add (h.dual y)

omit [CompleteSpace V] [CompleteSpace W] [CompleteSpace E] [CompleteSpace F] in
theorem Smoothing.closure (h : Smoothing J T K U S R) {x : E} {y : F}
    (p : Formal J T x y) : (x,y) ∈ closure (Set.range (K.prod U)) := by
  apply mem_closure_of_tendsto ((h.primal x).prodMk_nhds (h.converges p))
  exact Eventually.of_forall fun n => ⟨S n x,rfl⟩

omit [CompleteSpace V] [CompleteSpace W] [CompleteSpace E] [CompleteSpace F] in
theorem Smoothing.core (h : Smoothing J T K U S R) : Core J T K U := by
  exact ⟨h.pair,fun _ p => h.closure p⟩

omit [CompleteSpace V] [CompleteSpace E] [CompleteSpace F] in
theorem Smoothing.regularity (h : Smoothing J T K U S R) (e : Estimate K U)
    {x : E} {y : F} (p : Formal J T x y) : ∃ w, K w = x ∧ U w = y := by
  have q := h.closure p
  rw [e.embedding.isClosed_range.closure_eq] at q
  obtain ⟨w,g⟩ := q
  exact ⟨w, congrArg Prod.fst g, congrArg Prod.snd g⟩

end

/-! ## The paired spectrum with the original nullities -/

section
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [CompleteSpace E] [CompleteSpace F]
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {J : V →L[ℝ] F} {T : V →L[ℝ] E}
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {K : W →L[ℝ] E} {U : W →L[ℝ] F}
  [CompleteSpace V] [CompleteSpace W]

structure EllipticData (J : V →L[ℝ] F) (T : V →L[ℝ] E) (K : W →L[ℝ] E)
    (U : W →L[ℝ] F) : Prop where
  injective : Function.Injective J
  coinjective : Function.Injective K
  dense : DenseRange J
  compact : IsCompactOperator J
  cocompact : IsCompactOperator K
  estimate : Estimate J T
  coestimate : Estimate K U
  smoothing : ∃ (S : ℕ → E →L[ℝ] W) (R : ℕ → F →L[ℝ] F), Smoothing J T K U S R

omit [CompleteSpace V] [CompleteSpace W] [CompleteSpace E] [CompleteSpace F] in
theorem EllipticData.core (h : EllipticData J T K U) : Core J T K U := by
  obtain ⟨S,R,f⟩ := h.smoothing
  exact f.core

omit [CompleteSpace F] in
theorem EllipticData.domain (h : EllipticData J T K U) :
    Domain J T := by
  exact Domain.of_pair h.injective h.dense h.compact h.estimate h.cocompact
    h.coestimate h.coinjective h.core

theorem EllipticData.spectrum (h : EllipticData J T K U)
    {k l : ℕ} (hk : finrank ℝ U.ker = k) (hl : finrank ℝ T.ker = l) :
    ∃ (ι : Type) (_ : Countable ι) (d : ι → ℝ)
      (b : HilbertBasis (Fin k ⊕ ι) ℝ E) (e : HilbertBasis (Fin l ⊕ ι) ℝ F),
      (∀ i, 0 < d i) ∧ Diagonalizes (Plus J T) k d b ∧ Diagonalizes (Minus J T) l d e := by
  apply h.domain.spectrum
  · exact (h.core.rank h.coestimate h.coinjective).trans hk
  · exact (Submodule.equivMapOfInjective J.toLinearMap h.injective T.ker).finrank_eq.symm.trans hl

end

end GreenPair
end
