module

public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Spectral pairing from one compact inverse

For a compact map S between real Hilbert spaces, diagonalize S* S on
its positive modes. Normalized images give all positive modes for S S*,
and the common index set is countable by compactness alone. Finite
nullspaces supply the remaining basis vectors independently. We use
these bases to test the graph of a pair of mutually adjoint operators
given by their reduced inverse.

Chen Yanxi (@yxchen-leo) and OpenAI Codex (gpt-6.3-astra).
-/

open Set Filter Topology Module Module.End
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section
namespace GreenPair

/-! ## The square and its positive eigenspaces -/

section
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [CompleteSpace E] [CompleteSpace F]

def square (S : E →L[ℝ] F) : E →L[ℝ] E :=
  (ContinuousLinearMap.adjoint S).comp S

theorem square_left (S : E →L[ℝ] F) (x y : E) :
    ⟪square S x, y⟫ = ⟪S x, S y⟫ :=
  S.adjoint_inner_left y (S x)

theorem square_right (S : E →L[ℝ] F) (x y : E) :
    ⟪x, square S y⟫ = ⟪S x, S y⟫ :=
  S.adjoint_inner_right x (S y)

theorem symmetric (S : E →L[ℝ] F) : (square S).toLinearMap.IsSymmetric := by
  intro x y
  exact (square_left S x y).trans (square_right S x y).symm

theorem compact {S : E →L[ℝ] F} (h : IsCompactOperator S) :
    IsCompactOperator (square S) :=
  h.clm_comp (ContinuousLinearMap.adjoint S)

theorem null_iff (S : E →L[ℝ] F) (x : E) : square S x = 0 ↔ S x = 0 := by
  constructor
  · intro h
    have e := square_left S x x
    rw [h, inner_zero_left] at e
    exact inner_self_eq_zero.mp e.symm
  · intro h
    simp [square, h]

theorem strict {S : E →L[ℝ] F} {x : E} {t : ℝ} (h : square S x = t • x) (hx : S x ≠ 0) :
    0 < t := by
  have e := square_left S x x
  rw [h, real_inner_smul_left, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at e
  exact pos_of_mul_pos_left ((sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx)).trans_eq e.symm) (sq_nonneg _)

omit [CompleteSpace E] in
theorem orthogonal_of_basis {ι : Type} [Fintype ι] {W : Submodule ℝ E}
    (b : OrthonormalBasis ι ℝ W) (x : E) (h : ∀ i, ⟪(b i : E), x⟫ = 0) :
    x ∈ Wᗮ := by
  refine (W.mem_orthogonal x).mpr fun y hy => ?_
  have e := congrArg (fun z : W => ⟪(z : E), x⟫) (b.sum_repr ⟨y,hy⟩)
  symm
  simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, sum_inner,
    real_inner_smul_left,h,mul_zero,Finset.sum_const_zero] using e

omit [CompleteSpace E] in
theorem orthogonal_iSup {ι : Type} {W : ι → Submodule ℝ E} {x : E}
    (h : ∀ i, x ∈ (W i)ᗮ) : x ∈ (⨆ i, W i)ᗮ := by
  have g : (⨆ i, W i) ≤ (ℝ ∙ x)ᗮ :=
    iSup_le fun i y hy => Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
      (((W i).mem_orthogonal x).mp (h i) y hy)
  exact (Submodule.mem_orthogonal _ _).mpr fun _ hy =>
    Submodule.mem_orthogonal_singleton_iff_inner_left.mp (g hy)

theorem exhaustive {S : E →L[ℝ] F} (h : IsCompactOperator S) {x : E}
    (w : ∀ t : ℝ, 0 < t → x ∈ (eigenspace (square S).toLinearMap t)ᗮ) :
    S x = 0 := by
  have k : square S x ∈ (⨆ t, eigenspace (square S).toLinearMap t)ᗮ := by
    apply orthogonal_iSup
    intro t
    refine (Submodule.mem_orthogonal _ _).mpr fun y hy => ?_
    have e : square S y = t • y := mem_eigenspace_iff.mp hy
    by_cases b : S y = 0
    · rw [square_right,b,inner_zero_left]
    rw [square_right, ← square_left, e, real_inner_smul_left,
      (Submodule.mem_orthogonal _ _).mp (w t (strict e b)) y hy, mul_zero]
  rw [ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot
    (compact h) (symmetric S),Submodule.mem_bot] at k
  exact (null_iff S x).mp k

structure Modes (S : E →L[ℝ] F) (ι : Type) where
  value : ι → ℝ
  positive : ∀ i, 0 < value i
  v : ι → E
  orth : Orthonormal ℝ v
  eqn : ∀ i, square S (v i) = value i • v i
  full : ∀ x, (∀ i, ⟪v i, x⟫ = 0) → S x = 0

theorem modes {S : E →L[ℝ] F} (h : IsCompactOperator S) :
    ∃ ι : Type, Nonempty (Modes S ι) := by
  let V (t : Ioi (0:ℝ)) := eigenspace (square S).toLinearMap t.val
  have fin (t : Ioi (0:ℝ)) : FiniteDimensional ℝ (V t) :=
    ContinuousLinearMap.finite_dimensional_eigenspace (compact h) t.val t.property.ne'
  let I := Σ t : Ioi (0:ℝ), Fin (finrank ℝ (V t))
  let b := fun t => stdOrthonormalBasis ℝ (V t)
  let e : I → E := fun i => (b i.1 i.2 : E)
  refine ⟨I,⟨⟨fun i => i.1.val,fun i => i.1.property,e,?_,?_,?_⟩⟩⟩
  · refine ⟨fun i => (b i.1).orthonormal.1 i.2,?_⟩
    rintro ⟨t,i⟩ ⟨s,j⟩ hij
    by_cases k : t = s
    · subst s
      exact (b t).orthonormal.inner_eq_zero (show i ≠ j from fun h => hij (by rw [h]))
    exact (symmetric S).orthogonalFamily_eigenspaces
      (show t.val ≠ s.val from fun h => k (Subtype.ext h)) (b t i) (b s j)
  · exact fun i => mem_eigenspace_iff.mp (b i.1 i.2).property
  · intro x hx
    apply exhaustive h
    intro t ht
    exact orthogonal_of_basis (b ⟨t,ht⟩) x (fun i => hx ⟨⟨t,ht⟩,i⟩)

end

/-! ## Transport of modes by a compact map -/

section
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [CompleteSpace E] [CompleteSpace F]
variable {S : E →L[ℝ] F} {ι : Type} (M : Modes S ι)

theorem Modes.perp (i : ι) (x : E) (hx : S x = 0) : ⟪M.v i, x⟫ = 0 := by
  have h := square_left S (M.v i) x
  rw [hx, inner_zero_right, M.eqn, real_inner_smul_left] at h
  exact (mul_eq_zero.mp h).resolve_left (M.positive i).ne'

def Modes.partner (i : ι) := (Real.sqrt (M.value i))⁻¹ • S (M.v i)

theorem Modes.adjoint (i : ι) :
    ContinuousLinearMap.adjoint S (M.partner i) = Real.sqrt (M.value i) • M.v i := by
  have p := Real.sqrt_pos.mpr (M.positive i)
  have e : (Real.sqrt (M.value i))⁻¹ * M.value i = Real.sqrt (M.value i) := by
    nth_rw 2 [← Real.sq_sqrt (M.positive i).le]
    field_simp
  rw [partner, map_smul]
  change (Real.sqrt (M.value i))⁻¹ • square S (M.v i) = _
  rw [M.eqn, smul_smul, e]

theorem Modes.inner_partner (i j : ι) :
    ⟪M.partner i, M.partner j⟫ =
      (Real.sqrt (M.value j))⁻¹ * (Real.sqrt (M.value i) * ⟪M.v i,M.v j⟫) := by
  change ⟪M.partner i, (Real.sqrt (M.value j))⁻¹ • S (M.v j)⟫ = _
  rw [real_inner_smul_right, ← S.adjoint_inner_left, M.adjoint, real_inner_smul_left]

theorem Modes.partner_orth : Orthonormal ℝ M.partner := by
  constructor
  · intro i
    have h := M.inner_partner i i
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, M.orth.1,
      one_pow, mul_one, inv_mul_cancel₀ (Real.sqrt_pos.mpr (M.positive i)).ne'] at h
    exact (sq_eq_one_iff.mp h).resolve_right (by linarith [norm_nonneg (M.partner i)])
  · intro i j hij
    rw [M.inner_partner, M.orth.inner_eq_zero hij, mul_zero, mul_zero]

theorem Modes.partner_full (y : F) (h : ∀ i, ⟪M.partner i, y⟫ = 0) :
    ContinuousLinearMap.adjoint S y = 0 := by
  have e : S (ContinuousLinearMap.adjoint S y) = 0 := by
    apply M.full
    intro i
    rw [S.adjoint_inner_right]
    have g := h i
    rw [partner, real_inner_smul_left] at g
    exact (mul_eq_zero.mp g).resolve_left (inv_ne_zero (Real.sqrt_pos.mpr (M.positive i)).ne')
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  rw [S.adjoint_inner_left, e, inner_zero_right]

def Modes.dual : Modes (ContinuousLinearMap.adjoint S) ι where
  value := M.value
  positive := M.positive
  v := M.partner
  orth := M.partner_orth
  eqn i := by
    have p := Real.sqrt_pos.mpr (M.positive i)
    rw [square, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_adjoint,
      M.adjoint, map_smul, partner, smul_smul]
    congr 1
    field_simp
    rw [Real.sq_sqrt (M.positive i).le]
  full := M.partner_full

end

/-! ## Finite nullspaces and a countable index set -/

section
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [CompleteSpace E] [CompleteSpace F]
variable {S : E →L[ℝ] F} {ι : Type} (M : Modes S ι)

abbrev Null (T : E →L[ℝ] F) := LinearMap.ker T.toLinearMap

omit [CompleteSpace E] [CompleteSpace F] in
theorem null_basis {k : ℕ} [FiniteDimensional ℝ (Null S)] (h : finrank ℝ (Null S) = k) :
    Nonempty (OrthonormalBasis (Fin k) ℝ (Null S)) := by
  subst k
  exact ⟨stdOrthonormalBasis _ _⟩

def Modes.join {k : ℕ} (b : OrthonormalBasis (Fin k) ℝ (Null S)) : Fin k ⊕ ι → E :=
  Sum.elim (fun i => (b i : E)) M.v

theorem Modes.join_orth {k : ℕ} (b : OrthonormalBasis (Fin k) ℝ (Null S)) :
    Orthonormal ℝ (M.join b) := by
  constructor
  · rintro (i|i)
    · exact b.orthonormal.1 i
    · exact M.orth.1 i
  · rintro (i|i) (j|j) hij
    · exact b.orthonormal.inner_eq_zero (show i ≠ j from fun h => hij (by rw [h]))
    · rw [real_inner_comm]
      exact M.perp j _ (b i).property
    · exact M.perp i _ (b j).property
    · exact M.orth.inner_eq_zero (show i ≠ j from fun h => hij (by rw [h]))

theorem Modes.join_total {k : ℕ} (b : OrthonormalBasis (Fin k) ℝ (Null S)) :
    (Submodule.span ℝ (range (M.join b)))ᗮ = ⊥ := by
  refine (Submodule.eq_bot_iff _).mpr fun x hx => ?_
  have z (i) : ⟪M.join b i, x⟫ = 0 :=
    (Submodule.mem_orthogonal _ _).mp hx _ (Submodule.subset_span (mem_range_self i))
  have hx₁ : x ∈ Null S := M.full x fun i => z (.inr i)
  have hx₂ := orthogonal_of_basis b x (fun i => z (.inl i))
  exact inner_self_eq_zero.mp ((Submodule.mem_orthogonal _ _).mp hx₂ x hx₁)

def Modes.basis {k : ℕ} (b : OrthonormalBasis (Fin k) ℝ (Null S)) :
    HilbertBasis (Fin k ⊕ ι) ℝ E :=
  HilbertBasis.mkOfOrthogonalEqBot (M.join_orth b) (M.join_total b)

theorem Modes.basis_apply {k : ℕ} (b : OrthonormalBasis (Fin k) ℝ (Null S)) :
    ⇑(M.basis b) = M.join b :=
  HilbertBasis.coe_mkOfOrthogonalEqBot _ _

omit [CompleteSpace E] [CompleteSpace F] in
theorem compact_range {T : E →L[ℝ] F} (h : IsCompactOperator T) :
    TopologicalSpace.IsSeparable (range T) := by
  let U := fun n : ℕ => closure (T '' Metric.closedBall (0:E) (n : ℝ))
  have a : TopologicalSpace.IsSeparable (⋃ n, U n) :=
    TopologicalSpace.isSeparable_iUnion.mpr fun n =>
      (h.isCompact_closure_image_closedBall (n:ℝ)).isSeparable
  refine a.mono ?_
  rintro _ ⟨x,rfl⟩
  obtain ⟨n,hn⟩ := exists_nat_gt ‖x‖
  exact mem_iUnion.mpr ⟨n, subset_closure ⟨x, by simpa using hn.le, rfl⟩⟩

theorem Modes.member (i : ι) : M.v i ∈ range (square S) := by
  refine ⟨(M.value i)⁻¹ • M.v i,?_⟩
  rw [map_smul, M.eqn, inv_smul_smul₀ (M.positive i).ne']

include M in
theorem Modes.countable (h : IsCompactOperator S) : Countable ι := by
  let T := range (square S)
  have : TopologicalSpace.SeparableSpace T :=
    (compact_range (compact h)).separableSpace
  let c (i : ι) : T := ⟨M.v i, M.member i⟩
  let U := fun i => Metric.ball (c i) (1/2 : ℝ)
  have d : Pairwise (Function.onFun Disjoint U) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro z hi hj
    have w := (dist_triangle (c i) z (c j)).trans_lt
      (add_lt_add (lt_of_eq_of_lt (dist_comm _ _) (Metric.mem_ball.mp hi))
        (Metric.mem_ball.mp hj))
    change dist (M.v i) (M.v j) < (1:ℝ)/2 + 1/2 at w
    rw [dist_eq_norm] at w
    have e := norm_sub_sq_real (M.v i) (M.v j)
    rw [M.orth.norm_eq_one, M.orth.norm_eq_one, M.orth.inner_eq_zero hij] at e
    nlinarith [norm_nonneg (M.v i - M.v j)]
  exact d.countable_of_isOpen_disjoint (fun _ => Metric.isOpen_ball)
    fun i => ⟨c i,Metric.mem_ball_self (by norm_num)⟩

end

/-! ## Testing the composite operator -/

section
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [CompleteSpace E] [CompleteSpace F]
variable {S : E →L[ℝ] F} {ι : Type} (M : Modes S ι)

def Derivative (T : E →L[ℝ] F) (f : E) (g : F) : Prop :=
  (∀ y, ContinuousLinearMap.adjoint T y = 0 → ⟪y, g⟫ = 0) ∧
    T (ContinuousLinearMap.adjoint T g - f) = 0

def Laplace (T : E →L[ℝ] F) (f g : E) : Prop :=
  ∃ h, Derivative T f h ∧ Derivative (ContinuousLinearMap.adjoint T) h g

theorem Laplace.recover {f g : E} (h : Laplace S f g) :
    (∀ x, S x = 0 → ⟪x,g⟫ = 0) ∧ S (square S g - f) = 0 := by
  obtain ⟨v,a,b⟩ := h
  rw [Derivative, ContinuousLinearMap.adjoint_adjoint] at b
  refine ⟨b.1,?_⟩
  have k := b.2
  rw [map_sub, sub_eq_zero] at k
  rw [square, ContinuousLinearMap.comp_apply, k, a.2]

theorem Modes.laplace {f g : E} (h : Laplace S f g) (i : ι) :
    ⟪M.v i, g⟫ = (M.value i)⁻¹ * ⟪M.v i, f⟫ := by
  have e := M.perp i _ h.recover.2
  rw [inner_sub_right, sub_eq_zero, square_right, ← square_left, M.eqn,
    real_inner_smul_left] at e
  rw [← e, inv_mul_cancel_left₀ (M.positive i).ne']

theorem Modes.test {f g : E} (h : Laplace S f g) {k : ℕ}
    (b : OrthonormalBasis (Fin k) ℝ (Null S)) (i : Fin k ⊕ ι) :
    ⟪M.basis b i,g⟫ = Sum.elim (fun _ => (0:ℝ)) (fun j => (M.value j)⁻¹) i *
      ⟪M.basis b i,f⟫ := by
  rw [M.basis_apply]
  cases i with
  | inl i =>
    rw [Sum.elim_inl, zero_mul]
    exact h.recover.1 _ (b i).property
  | inr i => exact M.laplace h i

structure ParametrixMap (S : E →L[ℝ] F) (k l : ℕ) : Prop where
  small : IsCompactOperator S
  fin : FiniteDimensional ℝ (Null S)
  cofin : FiniteDimensional ℝ (Null (ContinuousLinearMap.adjoint S))
  left : finrank ℝ (Null S) = k
  right : finrank ℝ (Null (ContinuousLinearMap.adjoint S)) = l

def Tested (S : E →L[ℝ] F) (k : ℕ) (c : ι → ℝ) (b : HilbertBasis (Fin k ⊕ ι) ℝ E) : Prop :=
  ∀ f g, Laplace S f g → ∀ i,
    ⟪b i,g⟫ = Sum.elim (fun _ => (0:ℝ)) c i * ⟪b i,f⟫

theorem ParametrixMap.bases {k l : ℕ} (H : ParametrixMap S k l) :
    ∃ (τ : Type) (_ : Countable τ) (c : τ → ℝ)
      (b : HilbertBasis (Fin k ⊕ τ) ℝ E) (e : HilbertBasis (Fin l ⊕ τ) ℝ F),
      (∀ i, 0 < c i) ∧ Tested S k c b ∧
        Tested (ContinuousLinearMap.adjoint S) l c e := by
  obtain ⟨τ,⟨P⟩⟩ := modes H.small
  have : FiniteDimensional ℝ (Null S) := H.fin
  have : FiniteDimensional ℝ (Null (ContinuousLinearMap.adjoint S)) := H.cofin
  obtain ⟨b⟩ := null_basis H.left
  obtain ⟨e⟩ := null_basis H.right
  exact ⟨τ, P.countable H.small, fun i => (P.value i)⁻¹, P.basis b, P.dual.basis e,
    fun i => inv_pos.mpr (P.positive i), fun _ _ h => P.test h b,
    fun _ _ h => P.dual.test h e⟩

end

end GreenPair
end
