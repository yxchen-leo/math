module

public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Positive frames for real intersection forms

Projection onto the sum coordinates is injective on every positive
subspace. For p hyperbolic blocks and two negative E₈ blocks, the positive
and negative indices are p and p+16. The indicated involution reverses
positive orientation for odd p, including in a moving positive frame.
Integral-coordinate agreement determines the full linear action and
bilinear form over the reals.

Chen Yanxi (@yxchen-leo) and OpenAI Codex (gpt-6.3-astra).
-/

open Set
noncomputable section
namespace PositiveFrames
variable {p : ℕ}

section
variable {D : Type*} [AddCommGroup D] [Module ℝ D]

/-! ## Coordinates of a positive plane -/

abbrev Coord (p : ℕ) := Fin p → ℝ
abbrev Space (p : ℕ) (D : Type*) := Coord p × Coord p × D

def square (N : D → ℝ) (x : Space p D) : ℝ :=
  2 * (∑ i, x.1 i * x.2.1 i) - N x.2.2

def project (p : ℕ) (D : Type*) [AddCommGroup D] [Module ℝ D] :
    Space p D →ₗ[ℝ] Coord p where
  toFun x := x.1 + x.2.1
  map_add' _ _ := add_add_add_comm _ _ _ _
  map_smul' c x := (smul_add c x.1 x.2.1).symm

def diagonal (p : ℕ) (D : Type*) [AddCommGroup D] [Module ℝ D] :
    Coord p →ₗ[ℝ] Space p D where
  toFun x := (x,x,0)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

def Positive {k : ℕ} (N : D → ℝ) (F : Coord k →ₗ[ℝ] Space p D) : Prop :=
  ∀ v, v ≠ 0 → 0 < square N (F v)

theorem pos_diagonal (p : ℕ) {N : D → ℝ} (h : N 0 = 0) :
    Positive N (diagonal p D) := by
  intro v hv
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
  change v i ≠ 0 at hi
  change 0 < 2 * (∑ j, v j * v j) - N 0
  rw [h,sub_zero]
  exact mul_pos (by norm_num) (Finset.sum_pos' (fun j _ => mul_self_nonneg _) ⟨i,Finset.mem_univ _,mul_self_pos.mpr hi⟩)

theorem nonpositive_in_kernel {N : D → ℝ} (hn : ∀ d, 0 ≤ N d)
    {x : Space p D} (hx : project p D x = 0) : square N x ≤ 0 := by
  change x.1 + x.2.1 = 0 at hx
  rw [square,eq_neg_of_add_eq_zero_left hx]
  have e : (∑ i, (-x.2.1) i * x.2.1 i) ≤ 0 := Finset.sum_nonpos fun i _ => by simp [mul_self_nonneg]
  linarith [hn x.2.2]

theorem Positive.injective {k : ℕ} {N : D → ℝ} (hn : ∀ d, 0 ≤ N d)
    {F : Coord k →ₗ[ℝ] Space p D} (h : Positive N F) :
    Function.Injective ((project p D).comp F) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro v hv
  by_contra a
  exact (h v a).not_ge (nonpositive_in_kernel hn hv)

theorem Positive.dim_le {k : ℕ} {N : D → ℝ} (hn : ∀ d, 0 ≤ N d)
    {F : Coord k →ₗ[ℝ] Space p D} (h : Positive N F) : k ≤ p := by
  have e := LinearMap.finrank_le_finrank_of_injective (h.injective hn)
  simpa [Coord,Module.finrank_pi] using e

theorem Positive.det_ne {N : D → ℝ} (hn : ∀ d, 0 ≤ N d)
    {F : Coord p →ₗ[ℝ] Space p D} (h : Positive N F) :
    LinearMap.det ((project p D).comp F) ≠ 0 := by
  intro e
  exact (LinearMap.det_eq_zero_iff_ker_ne_bot.mp e) (LinearMap.ker_eq_bot.mpr (h.injective hn))

/-! ## The orientation of a moving frame -/

theorem same_sign {f : ℝ → ℝ} (hc : Continuous f)
    (hn : ∀ t ∈ Icc (0:ℝ) 1, f t ≠ 0) : 0 < f 0 * f 1 := by
  have a := hn 0 (left_mem_Icc.mpr zero_le_one)
  have b := hn 1 (right_mem_Icc.mpr zero_le_one)
  rcases lt_or_gt_of_ne a with u|u <;> rcases lt_or_gt_of_ne b with v|v
  · exact mul_pos_of_neg_of_neg u v
  · obtain ⟨t,ht,e⟩ := intermediate_value_Icc zero_le_one hc.continuousOn (show 0 ∈ Icc (f 0) (f 1) from ⟨u.le,v.le⟩)
    exact (hn t ht e).elim
  · obtain ⟨t,ht,e⟩ := intermediate_value_Icc' zero_le_one hc.continuousOn (show 0 ∈ Icc (f 1) (f 0) from ⟨v.le,u.le⟩)
    exact (hn t ht e).elim
  exact mul_pos u v

theorem det_neg_odd (hp : Odd p) (M : Coord p →ₗ[ℝ] Coord p) :
    LinearMap.det (-M) = -LinearMap.det M := by
  rw [← LinearMap.det_toMatrix',← LinearMap.det_toMatrix' M,map_neg,Matrix.det_neg,Fintype.card_fin,hp.neg_one_pow,neg_one_mul]

def volume (F : Coord p →ₗ[ℝ] Space p D) : ℝ := LinearMap.det ((project p D).comp F)

def Moving (N : D → ℝ) (F : ℝ → Coord p →ₗ[ℝ] Space p D) : Prop :=
  (∀ t ∈ Icc (0:ℝ) 1, Positive N (F t)) ∧
    ∀ v i, Continuous (fun t => project p D (F t v) i)

theorem Moving.same_side {N : D → ℝ} {F : ℝ → Coord p →ₗ[ℝ] Space p D}
    (h : Moving N F) (hn : ∀ d, 0 ≤ N d) :
    0 < volume (F 0) * volume (F 1) := by
  have m : Continuous (fun t => LinearMap.toMatrix' ((project p D).comp (F t))) := by
    apply continuous_matrix
    intro i j
    simp only [LinearMap.toMatrix'_apply,LinearMap.comp_apply]
    exact h.2 _ _
  have v : Continuous (fun t => volume (F t)) := by
    simpa only [LinearMap.det_toMatrix',volume] using m.matrix_det
  exact same_sign v (fun t ht => (h.1 t ht).det_ne hn)

/-- The determinant is negative even in moving positive frames, so the
obstruction does not require an invariant choice of a metric. -/
theorem Moving.reverses {N : D → ℝ} {F : ℝ → Coord p →ₗ[ℝ] Space p D}
    (h : Moving N F) (hn : ∀ d, 0 ≤ N d) (hp : Odd p)
    {S : Space p D → Space p D} (hs : ∀ x, project p D (S x) = -project p D x)
    {T : Coord p →ₗ[ℝ] Coord p} (ht : ∀ v, S (F 0 v) = F 1 (T v)) :
    LinearMap.det T < 0 := by
  have eq : ((project p D).comp (F 1)).comp T = -((project p D).comp (F 0)) := by
    apply LinearMap.ext
    intro v
    change project p D (F 1 (T v)) = -project p D (F 0 v)
    rw [← ht,hs]
  have e := congrArg LinearMap.det eq
  rw [LinearMap.det_comp,det_neg_odd hp] at e
  change volume (F 1) * LinearMap.det T = -volume (F 0) at e
  have b := h.same_side hn
  by_contra! ho
  have j := mul_nonneg (sq_nonneg (volume (F 1))) ho
  linarith [congrArg (fun x => x * volume (F 1)) e]

end

/-! ## Real E₈ blocks and their signs -/

abbrev Root := Fin 8 → ℝ

/-- Bourbaki numbering, shifted down by one. -/
def oriented (x y : Root) : ℝ :=
  x 0*y 0 + x 1*y 1 + x 2*y 2 + x 3*y 3 + x 4*y 4 + x 5*y 5 + x 6*y 6 + x 7*y 7 -
  x 0*y 2 - x 1*y 3 - x 2*y 3 - x 3*y 4 - x 4*y 5 - x 5*y 6 - x 6*y 7

def rootForm (x y : Root) : ℝ := oriented x y + oriented y x

def sq8 (a b c d e f g h : ℝ) : ℝ :=
  a^2 + b^2 + c^2 + d^2 + e^2 + f^2 + g^2 + h^2

theorem root_identity (x : Root) :
    4 * rootForm x x = sq8
      (x 0 + 2*x 1 - 2*x 2) (-x 0 + 2*x 1 + 2*x 2 - 2*x 3) (-x 0 + 2*x 3 - 2*x 4)
      (-x 0 + 2*x 4 - 2*x 5) (-x 0 + 2*x 5 - 2*x 6) (-x 0 + 2*x 6 - 2*x 7)
      (-x 0 + 2*x 7) (x 0) := by
  unfold rootForm oriented sq8
  ring

theorem sq8_nonpos {a b c d e f g h : ℝ} (x : sq8 a b c d e f g h ≤ 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0 ∧ g = 0 ∧ h = 0 := by
  unfold sq8 at x
  have f : a^2 = 0 ∧ b^2 = 0 ∧ c^2 = 0 ∧ d^2 = 0 ∧ e^2 = 0 ∧ f^2 = 0 ∧ g^2 = 0 ∧ h^2 = 0 := by
    have A := sq_nonneg a
    have B := sq_nonneg b
    have C := sq_nonneg c
    have D := sq_nonneg d
    have E := sq_nonneg e
    have F := sq_nonneg f
    have G := sq_nonneg g
    have H := sq_nonneg h
    repeat' apply And.intro
    all_goals linarith
  simpa using f

theorem root_pos {x : Root} (hx : x ≠ 0) : 0 < rootForm x x := by
  by_contra! h
  have H := mul_nonpos_of_nonneg_of_nonpos (show (0:ℝ) ≤ 4 by norm_num) h
  rw [root_identity] at H
  obtain ⟨a,b,c,d,e,f,g,i⟩ := sq8_nonpos H
  apply hx
  funext j
  change x j = 0
  fin_cases j <;> linarith! only [a,b,c,d,e,f,g,i]

theorem root_nonneg (x : Root) : 0 ≤ rootForm x x := by
  by_cases hx : x = 0
  · simp [hx,rootForm,oriented]
  exact (root_pos hx).le

def cost (d : Root × Root) : ℝ := rootForm d.1 d.1 + rootForm d.2 d.2

abbrev RealLat (p : ℕ) := Space p (Root × Root)

def switch (x : RealLat p) : RealLat p := (-x.1,-x.2.1,x.2.2.2,x.2.2.1)

def form (x y : RealLat p) : ℝ :=
  (∑ i, x.1 i * y.2.1 i) + (∑ i, x.2.1 i * y.1 i) -
    rootForm x.2.2.1 y.2.2.1 - rootForm x.2.2.2 y.2.2.2

theorem cost_nonneg (d : Root × Root) : 0 ≤ cost d := by
  exact add_nonneg (root_nonneg _) (root_nonneg _)

theorem form_square (x : RealLat p) : form x x = square cost x := by
  have e : (∑ i, x.2.1 i * x.1 i) = ∑ i, x.1 i * x.2.1 i := by simp [mul_comm]
  rw [form,e,square,cost]
  ring

theorem form_switch (x y : RealLat p) : form (switch x) (switch y) = form x y := by
  simp [switch,form]
  ring

theorem proj_switch (x : RealLat p) :
    project p _ (switch x) = -project p _ x := by
  change -x.1 + -x.2.1 = -(x.1 + x.2.1)
  rw [neg_add]

theorem pos_rank (p : ℕ) :
    (∃ F : Coord p →ₗ[ℝ] RealLat p, Positive cost F) ∧
      ∀ k, ∀ F : Coord k →ₗ[ℝ] RealLat p, Positive cost F → k ≤ p := by
  exact ⟨⟨diagonal p _,pos_diagonal _ (by simp [cost,rootForm,oriented])⟩,fun _ _ h => h.dim_le cost_nonneg⟩

theorem determinant {F : ℝ → Coord 3 →ₗ[ℝ] RealLat 3} {T : Coord 3 →ₗ[ℝ] Coord 3}
    (h : Moving cost F) (ht : ∀ v, switch (F 0 v) = F 1 (T v)) : LinearMap.det T < 0 := by
  exact h.reverses cost_nonneg (by decide) proj_switch ht

/-! ## Negative planes -/

def antiProject (p : ℕ) : RealLat p →ₗ[ℝ] Coord p × Root × Root where
  toFun x := (x.1 - x.2.1,x.2.2)
  map_add' _ _ := by simp [add_sub_add_comm]
  map_smul' _ _ := by simp [smul_sub]

def antiDiagonal (p : ℕ) : Coord p × Root × Root →ₗ[ℝ] RealLat p where
  toFun y := (y.1,-y.1,y.2)
  map_add' _ _ := by simp; abel
  map_smul' _ _ := by simp

theorem anti_negative {v : Coord p × Root × Root} (hv : v ≠ 0) :
    square cost (antiDiagonal p v) < 0 := by
  have h : square cost (antiDiagonal p v) = -(2 * (∑ i, v.1 i * v.1 i)) - cost v.2 := by
    simp [antiDiagonal,square]
  rw [h]
  by_cases r : v.1 = 0
  · have c : 0 < cost v.2 := by
      unfold cost
      by_cases a : v.2.1 = 0
      · have b : v.2.2 ≠ 0 := fun e => hv (Prod.ext r (Prod.ext a e))
        exact add_pos_of_nonneg_of_pos (root_nonneg _) (root_pos b)
      exact add_pos_of_pos_of_nonneg (root_pos a) (root_nonneg _)
    simp [r,c]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp r
  have m : 0 < ∑ j, v.1 j * v.1 j := Finset.sum_pos' (fun j _ => mul_self_nonneg _) ⟨i,Finset.mem_univ _,mul_self_pos.mpr hi⟩
  linarith [cost_nonneg v.2]

theorem negative_upper {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    {F : Y →ₗ[ℝ] RealLat p} (h : ∀ y, y ≠ 0 → square cost (F y) < 0) :
    Module.finrank ℝ Y ≤ p + 16 := by
  have inj : Function.Injective ((antiProject p).comp F) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro y hy
    change ((F y).1 - (F y).2.1,(F y).2.2) = 0 at hy
    have a : (F y).1 = (F y).2.1 := sub_eq_zero.mp (congrArg Prod.fst hy)
    have b : (F y).2.2 = 0 := congrArg Prod.snd hy
    by_contra hn
    have m := h y hn
    rw [square,a,b,show cost 0 = 0 by simp [cost,rootForm,oriented],sub_zero] at m
    exact m.not_ge (mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => mul_self_nonneg _))
  have e := LinearMap.finrank_le_finrank_of_injective inj
  simpa [Root,Coord,Module.finrank_prod,Module.finrank_pi] using e

theorem neg_rank (p : ℕ) :
    Module.finrank ℝ (Coord p × Root × Root) = p + 16 ∧
    (∀ y, y ≠ 0 → square cost (antiDiagonal p y) < 0) := by
  refine ⟨?_,fun _ hy => anti_negative hy⟩
  simp [Coord,Root,Module.finrank_prod]

/-! ## Extension of the integral coordinates -/

def Spans {α : Type*} {X : Type*} [AddCommGroup X] [Module ℝ X] (j : α → X) : Prop :=
  ∀ ⦃V : Type⦄ [AddCommGroup V] [Module ℝ V], ∀ f g : X →ₗ[ℝ] V, (∀ a, f (j a) = g (j a)) → f = g

def scalar (a : Fin p → ℤ) : Coord p := fun i => a i

theorem spans_scalar (p : ℕ) : Spans (@scalar p) := by
  intro V _ _ f g he
  apply (Pi.basisFun ℝ (Fin p)).ext
  intro i
  have v : scalar (Pi.single i 1) = (Pi.basisFun ℝ (Fin p)) i := by
    rw [Pi.basisFun_apply]
    funext j
    by_cases a : j = i <;> simp [scalar,a]
  rw [← v]
  exact he _

theorem Spans.prod {α β X Y : Type*} [Zero α] [Zero β] [AddCommGroup X] [AddCommGroup Y]
    [Module ℝ X] [Module ℝ Y] {j : α → X} {k : β → Y}
    (hj : Spans j) (hk : Spans k) (j0 : j 0 = 0) (k0 : k 0 = 0) :
    Spans (Prod.map j k) := by
  intro V _ _ f g e
  apply LinearMap.prod_ext
  · apply hj
    intro a
    have h := e (a,0)
    change f (j a,0) = g (j a,0)
    simpa only [Prod.map_apply,k0] using h
  apply hk
  intro b
  have h := e (0,b)
  change f (0,k b) = g (0,k b)
  simpa only [Prod.map_apply,j0] using h

abbrev ZLat (p : ℕ) := (Fin p → ℤ) × (Fin p → ℤ) × (Fin 8 → ℤ) × (Fin 8 → ℤ)

def embed : ZLat p → RealLat p := Prod.map scalar (Prod.map scalar (Prod.map scalar scalar))

def action : RealLat p →ₗ[ℝ] RealLat p where
  toFun := switch
  map_add' x y := by
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · exact neg_add _ _
    exact neg_add _ _
  map_smul' _ _ := by simp [switch]

theorem scalar_zero (p : ℕ) : scalar (0 : Fin p → ℤ) = 0 := by
  funext i
  simp [scalar]

theorem embed_spans (p : ℕ) : Spans (@embed p) := by
  have a := (spans_scalar 8).prod (spans_scalar 8) (scalar_zero 8) (scalar_zero 8)
  have b := (spans_scalar p).prod a (scalar_zero p) (Prod.ext (scalar_zero 8) (scalar_zero 8))
  exact (spans_scalar p).prod b (scalar_zero p) (Prod.ext (scalar_zero p) (Prod.ext (scalar_zero 8) (scalar_zero 8)))

theorem action_unique {S : RealLat p →ₗ[ℝ] RealLat p}
    (h : ∀ x : ZLat p, S (embed x) = switch (embed x)) : S = action := by
  exact embed_spans p S action h

theorem determinant_of_integral {F : ℝ → Coord 3 →ₗ[ℝ] RealLat 3}
    {T : Coord 3 →ₗ[ℝ] Coord 3} {S : RealLat 3 →ₗ[ℝ] RealLat 3}
    (h : Moving cost F) (hs : ∀ x : ZLat 3, S (embed x) = switch (embed x))
    (ht : ∀ v, S (F 0 v) = F 1 (T v)) : LinearMap.det T < 0 := by
  rw [action_unique hs] at ht
  exact determinant h ht

theorem form_add (x y z : RealLat p) :
    form (x + y) z = form x z + form y z := by
  simp [form,add_mul,mul_add,Finset.sum_add_distrib,rootForm,oriented]
  ring

theorem form_smul (r : ℝ) (x y : RealLat p) :
    form (r • x) y = r * form x y := by
  simp [form,rootForm,oriented,mul_add,mul_sub,Finset.mul_sum,← mul_assoc]
  ring

theorem form_symm (x y : RealLat p) : form x y = form y x := by
  unfold form rootForm
  simp only [mul_comm]
  ring

def pairing (p : ℕ) : RealLat p →ₗ[ℝ] RealLat p →ₗ[ℝ] ℝ := by
  refine { toFun := fun x => { toFun := form x, map_add' := ?_, map_smul' := ?_ }, map_add' := ?_, map_smul' := ?_ }
  · intro y z
    rw [form_symm x,form_add,form_symm y x,form_symm z x]
  · intro r y
    change form x (r • y) = r * form x y
    rw [form_symm x,form_smul,form_symm y x]
  · intro x y
    exact LinearMap.ext fun z => form_add x y z
  intro r x
  exact LinearMap.ext fun y => form_smul r x y

theorem pairing_unique {q : RealLat p →ₗ[ℝ] RealLat p →ₗ[ℝ] ℝ}
    (h : ∀ x y : ZLat p, q (embed x) (embed y) = form (embed x) (embed y)) :
    q = pairing p := by
  apply embed_spans p
  intro x
  exact embed_spans p _ _ (h x)

end PositiveFrames
end
