module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Normalized cubical degree-two cohomology over the integers

The prism identity gives homotopy invariance. Two Leibniz identities
give a well-defined pairing on four-cycles. No identification with a
different cohomology theory or with a fundamental class is assumed.
-/

/-! ## Integer cubical cochains and homotopy invariance -/

open scoped unitInterval
noncomputable section
namespace PhaseObstruction
namespace Cubical
universe u v w
variable {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]
  {Z : Type w} [TopologicalSpace Z]

abbrev Edge (X : Type*) [TopologicalSpace X] := C(I, X)
abbrev Square (X : Type*) [TopologicalSpace X] := C(I × I, X)
abbrev Box3 (X : Type*) [TopologicalSpace X] := C(I × I × I, X)
abbrev Box4 (X : Type*) [TopologicalSpace X] := C(I × I × I × I, X)

def d1 (a : Edge X → ℤ) (s : Square X) : ℤ :=
  a ⟨fun u => s (1,u), by fun_prop⟩ - a ⟨fun u => s (0,u), by fun_prop⟩ -
  a ⟨fun t => s (t,1), by fun_prop⟩ + a ⟨fun t => s (t,0), by fun_prop⟩

def d2 (a : Square X → ℤ) (s : Box3 X) : ℤ :=
  a ⟨fun u => s (1,u.1,u.2), by fun_prop⟩ - a ⟨fun u => s (0,u.1,u.2), by fun_prop⟩ -
  a ⟨fun u => s (u.1,1,u.2), by fun_prop⟩ + a ⟨fun u => s (u.1,0,u.2), by fun_prop⟩ +
  a ⟨fun u => s (u.1,u.2,1), by fun_prop⟩ - a ⟨fun u => s (u.1,u.2,0), by fun_prop⟩

def N1 (X : Type*) [TopologicalSpace X] : Submodule ℤ (Edge X → ℤ) where
  carrier := {a | ∀ x, a (ContinuousMap.const I x) = 0}
  zero_mem' _ := rfl
  add_mem' := fun {a b} ha hb x => by simp [ha x,hb x]
  smul_mem' := fun m a ha x => by simp [ha x]

def r1 (e : Edge X) : Square X := ⟨fun u => e u.1, by fun_prop⟩
def r2 (e : Edge X) : Square X := ⟨fun u => e u.2, by fun_prop⟩

theorem d2_add (a b : Square X → ℤ) (s : Box3 X) :
    d2 (a+b) s = d2 a s + d2 b s := by
  simp only [d2,Pi.add_apply]
  abel

theorem d2_smul (n : ℤ) (a : Square X → ℤ) (s : Box3 X) :
    d2 (n • a) s = n * d2 a s := by
  simp only [d2, Pi.smul_apply, smul_eq_mul]
  ring

def Z2 (X : Type*) [TopologicalSpace X] : Submodule ℤ (Square X → ℤ) where
  carrier := {a | (∀ e, a (r1 e) = 0) ∧ (∀ e, a (r2 e) = 0) ∧ (∀ s, d2 a s = 0)}
  zero_mem' := ⟨fun _ => rfl,fun _ => rfl,fun _ => by simp [d2]⟩
  add_mem' := fun {a b} ha hb =>
    ⟨fun e => by simp [ha.1 e,hb.1 e], fun e => by simp [ha.2.1 e,hb.2.1 e],
      fun s => by rw [d2_add,ha.2.2 s,hb.2.2 s,add_zero]⟩
  smul_mem' := fun m a ha =>
    ⟨fun e => by simp [ha.1 e],fun e => by simp [ha.2.1 e],
      fun s => by rw [d2_smul,ha.2.2 s,mul_zero]⟩

theorem d2_d1 (a : Edge X → ℤ) (s : Box3 X) : d2 (d1 a) s = 0 := by
  simp only [d2,d1,ContinuousMap.coe_mk]
  abel

theorem d1_mem (a : N1 X) : d1 a.val ∈ Z2 X := by
  refine ⟨fun e => ?_, fun e => ?_, d2_d1 _⟩
  · change a.val (ContinuousMap.const I (e 1)) - a.val (ContinuousMap.const I (e 0)) -
      a.val e + a.val e = 0
    rw [a.property (e 1),a.property (e 0)]
    abel
  change a.val e - a.val e - a.val (ContinuousMap.const I (e 1)) +
    a.val (ContinuousMap.const I (e 0)) = 0
  rw [a.property (e 1), a.property (e 0)]
  abel

def delta (X : Type*) [TopologicalSpace X] : N1 X →ₗ[ℤ] Z2 X := by
  refine { toFun := fun a => ⟨d1 a.val,d1_mem a⟩, map_add' := ?_, map_smul' := ?_ }
  · intro a b
    apply Subtype.ext
    funext s
    change d1 (a.val + b.val) s = d1 a.val s + d1 b.val s
    simp only [d1,Pi.add_apply]
    abel
  intro m a
  apply Subtype.ext
  funext s
  change d1 (m • a.val) s = m * d1 a.val s
  simp only [d1,Pi.smul_apply,smul_eq_mul]
  ring

abbrev H2 (X : Type*) [TopologicalSpace X] := (Z2 X) ⧸ (delta X).range

def cls (a : Z2 X) : H2 X := Submodule.Quotient.mk a

def pullZ (f : C(X,Y)) : Z2 Y →ₗ[ℤ] Z2 X where
  toFun a := ⟨fun s => a.val (f.comp s),
    fun e => a.property.1 (f.comp e),fun e => a.property.2.1 (f.comp e),
      fun s => a.property.2.2 (f.comp s)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def pullN (f : C(X,Y)) (a : N1 Y) : N1 X :=
  ⟨fun e => a.val (f.comp e),fun x => a.property (f x)⟩

def pull (f : C(X,Y)) : H2 Y →ₗ[ℤ] H2 X := by
  refine (delta Y).range.mapQ (delta X).range (pullZ f) ?_
  rintro _ ⟨a,rfl⟩
  exact ⟨pullN f a,rfl⟩

theorem pull_cls (f : C(X,Y)) (a : Z2 Y) : pull f (cls a) = cls (pullZ f a) := rfl

theorem cls_surjective : Function.Surjective (@cls X _) :=
  Submodule.Quotient.mk_surjective _

theorem pull_comp (g : C(Y,Z)) (f : C(X,Y)) (a : H2 Z) :
    pull (g.comp f) a = pull f (pull g a) :=
  (cls_surjective a).elim fun b h => h ▸ (show pull (g.comp f) (cls b) = pull f (pull g (cls b)) from rfl)

theorem pull_id (a : H2 X) : pull (ContinuousMap.id X) a = a :=
  (cls_surjective a).elim fun b h => h ▸ (show pull (ContinuousMap.id X) (cls b) = cls b from rfl)

def prism (H : C(I × X,Y)) (a : Z2 Y) : N1 X :=
  ⟨fun e => a.val ⟨fun s => H (s.1,e s.2),by fun_prop⟩,
    fun x => a.property.1 ⟨fun t => H (t,x),by fun_prop⟩⟩

def atTime (H : C(I × X,Y)) (t : I) : C(X,Y) :=
  ⟨fun x => H (t,x),by fun_prop⟩

theorem prism_formula (H : C(I × X,Y)) (a : Z2 Y) :
    delta X (prism H a) = pullZ (atTime H 1) a - pullZ (atTime H 0) a := by
  apply Subtype.ext
  funext s
  have h := a.property.2.2 ⟨fun u => H (u.1,s (u.2.1,u.2.2)),by fun_prop⟩
  change d1 (prism H a).val s = a.val ((atTime H 1).comp s) - a.val ((atTime H 0).comp s)
  simp only [prism,d1,atTime,d2,ContinuousMap.coe_mk,ContinuousMap.comp,Function.comp_def] at h ⊢
  linear_combination -h

theorem pull_homotopic {f g : C(X,Y)} (h : f.Homotopic g) (a : H2 Y) :
    pull f a = pull g a := by
  obtain ⟨b,rfl⟩ := cls_surjective a
  obtain ⟨H⟩ := h
  have h0 : atTime H.toContinuousMap 0 = f := ContinuousMap.ext H.map_zero_left
  have h1 : atTime H.toContinuousMap 1 = g := ContinuousMap.ext H.map_one_left
  have P := prism_formula H.toContinuousMap b
  rw [h0,h1] at P
  rw [pull_cls,pull_cls]
  exact ((Submodule.Quotient.eq (delta X).range).mpr ⟨_,P⟩).symm

def pullEquiv (e : ContinuousMap.HomotopyEquiv X Y) : H2 Y ≃ₗ[ℤ] H2 X := by
  refine { pull e.toFun with invFun := pull e.invFun, left_inv := ?_, right_inv := ?_ }
  · intro a
    change pull e.invFun (pull e.toFun a) = a
    rw [← pull_comp, pull_homotopic e.right_inv, pull_id]
  intro a
  change pull e.toFun (pull e.invFun a) = a
  rw [← pull_comp, pull_homotopic e.left_inv, pull_id]

theorem of_path {f g : C(X,Y)} (H : ℝ × X → Y) (hH : Continuous H)
    (h0 : ∀ x, H (0,x) = f x) (h1 : ∀ x, H (1,x) = g x) : f.Homotopic g :=
  ⟨⟨⟨fun x => H (x.1,x.2), hH.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)⟩,
    h0,h1⟩⟩

/-! ## Pairing two integral classes on a normalized four-cycle -/

def d3 (a : Box3 X → ℤ) (s : Box4 X) : ℤ :=
  a ⟨fun t => s (1,t.1,t.2.1,t.2.2),by fun_prop⟩ - a ⟨fun t => s (0,t.1,t.2.1,t.2.2),by fun_prop⟩ -
  a ⟨fun t => s (t.1,1,t.2.1,t.2.2),by fun_prop⟩ + a ⟨fun t => s (t.1,0,t.2.1,t.2.2),by fun_prop⟩ +
  a ⟨fun t => s (t.1,t.2.1,1,t.2.2),by fun_prop⟩ - a ⟨fun t => s (t.1,t.2.1,0,t.2.2),by fun_prop⟩ -
  a ⟨fun t => s (t.1,t.2.1,t.2.2,1),by fun_prop⟩ + a ⟨fun t => s (t.1,t.2.1,t.2.2,0),by fun_prop⟩

def Normal3 (a : Box3 X → ℤ) : Prop :=
  ∀ s : Square X, a ⟨fun u => s (u.2.1,u.2.2),by fun_prop⟩ = 0 ∧
    a ⟨fun u => s (u.1,u.2.2),by fun_prop⟩ = 0 ∧
    a ⟨fun u => s (u.1,u.2.1),by fun_prop⟩ = 0

structure Cycle (X : Type*) [TopologicalSpace X] where
  len : ℕ
  cells : Fin len → Box4 X
  weight : Fin len → ℤ
  closed : ∀ a : Box3 X → ℤ, Normal3 a → ∑ i, weight i * d3 a (cells i) = 0

def Cycle.eval (c : Cycle X) (a : Box4 X → ℤ) : ℤ :=
  ∑ i, c.weight i * a (c.cells i)

def Cycle.push (c : Cycle X) (f : C(X,Y)) : Cycle Y where
  len := c.len
  cells := fun i => f.comp (c.cells i)
  weight := c.weight
  closed := fun a ha => c.closed (fun t => a (f.comp t)) (fun s => ha (f.comp s))

def cup22 (a : Square X → ℤ) (b : Square X → ℤ) (s : Box4 X) : ℤ :=
  a ⟨fun t => s (t.1,t.2,0,0),by fun_prop⟩ * b ⟨fun t => s (1,1,t.1,t.2),by fun_prop⟩ -
  a ⟨fun t => s (t.1,0,t.2,0),by fun_prop⟩ * b ⟨fun t => s (1,t.1,1,t.2),by fun_prop⟩ +
  a ⟨fun t => s (t.1,0,0,t.2),by fun_prop⟩ * b ⟨fun t => s (1,t.1,t.2,1),by fun_prop⟩ +
  a ⟨fun t => s (0,t.1,t.2,0),by fun_prop⟩ * b ⟨fun t => s (t.1,1,1,t.2),by fun_prop⟩ -
  a ⟨fun t => s (0,t.1,0,t.2),by fun_prop⟩ * b ⟨fun t => s (t.1,1,t.2,1),by fun_prop⟩ +
  a ⟨fun t => s (0,0,t.1,t.2),by fun_prop⟩ * b ⟨fun t => s (t.1,t.2,1,1),by fun_prop⟩

def cup12 (a : Edge X → ℤ) (b : Square X → ℤ) (s : Box3 X) : ℤ :=
  a ⟨fun t => s (t,0,0),by fun_prop⟩ * b ⟨fun t => s (1,t.1,t.2),by fun_prop⟩ -
  a ⟨fun t => s (0,t,0),by fun_prop⟩ * b ⟨fun t => s (t.1,1,t.2),by fun_prop⟩ +
  a ⟨fun t => s (0,0,t),by fun_prop⟩ * b ⟨fun t => s (t.1,t.2,1),by fun_prop⟩

def cup21 (a : Square X → ℤ) (b : Edge X → ℤ) (s : Box3 X) : ℤ :=
  a ⟨fun t => s (t.1,t.2,0),by fun_prop⟩ * b ⟨fun t => s (1,1,t),by fun_prop⟩ -
  a ⟨fun t => s (t.1,0,t.2),by fun_prop⟩ * b ⟨fun t => s (1,t,1),by fun_prop⟩ +
  a ⟨fun t => s (0,t.1,t.2),by fun_prop⟩ * b ⟨fun t => s (t,1,1),by fun_prop⟩

def cup13 (a : Edge X → ℤ) (b : Box3 X → ℤ) (s : Box4 X) : ℤ :=
  a ⟨fun t => s (t,0,0,0),by fun_prop⟩ * b ⟨fun t => s (1,t.1,t.2.1,t.2.2),by fun_prop⟩ -
  a ⟨fun t => s (0,t,0,0),by fun_prop⟩ * b ⟨fun t => s (t.1,1,t.2.1,t.2.2),by fun_prop⟩ +
  a ⟨fun t => s (0,0,t,0),by fun_prop⟩ * b ⟨fun t => s (t.1,t.2.1,1,t.2.2),by fun_prop⟩ -
  a ⟨fun t => s (0,0,0,t),by fun_prop⟩ * b ⟨fun t => s (t.1,t.2.1,t.2.2,1),by fun_prop⟩

def cup31 (a : Box3 X → ℤ) (b : Edge X → ℤ) (s : Box4 X) : ℤ :=
  a ⟨fun t => s (t.1,t.2.1,t.2.2,0),by fun_prop⟩ * b ⟨fun t => s (1,1,1,t),by fun_prop⟩ -
  a ⟨fun t => s (t.1,t.2.1,0,t.2.2),by fun_prop⟩ * b ⟨fun t => s (1,1,t,1),by fun_prop⟩ +
  a ⟨fun t => s (t.1,0,t.2.1,t.2.2),by fun_prop⟩ * b ⟨fun t => s (1,t,1,1),by fun_prop⟩ -
  a ⟨fun t => s (0,t.1,t.2.1,t.2.2),by fun_prop⟩ * b ⟨fun t => s (t,1,1,1),by fun_prop⟩

set_option maxHeartbeats 1600000 in
theorem leibniz12 (a : Edge X → ℤ) (b : Square X → ℤ) (s : Box4 X) :
    d3 (cup12 a b) s = cup22 (d1 a) b s - cup13 a (d2 b) s := by
  simp only [d1,d2,d3,cup12,cup22,cup13,ContinuousMap.coe_mk]
  ring

set_option maxHeartbeats 1600000 in
theorem leibniz21 (a : Square X → ℤ) (b : Edge X → ℤ) (s : Box4 X) :
    d3 (cup21 a b) s = cup31 (d2 a) b s + cup22 a (d1 b) s := by
  simp only [d1,d2,d3,cup21,cup22,cup31,ContinuousMap.coe_mk]
  ring

theorem cup12_normal (a : N1 X) (b : Z2 X) : Normal3 (cup12 a.val b.val) := by
  intro s
  have hc : a.val ⟨fun _ => s (0,0),continuous_const⟩ = 0 := a.property _
  have h11 : b.val ⟨fun t => s (t.1,1),by fun_prop⟩ = 0 :=
    b.property.1 ⟨fun t => s (t,1),by fun_prop⟩
  have h12 : b.val ⟨fun t => s (t.2,1),by fun_prop⟩ = 0 :=
    b.property.2.1 ⟨fun t => s (t,1),by fun_prop⟩
  have h21 : b.val ⟨fun t => s (1,t.1),by fun_prop⟩ = 0 :=
    b.property.1 ⟨fun t => s (1,t),by fun_prop⟩
  have h22 : b.val ⟨fun t => s (1,t.2),by fun_prop⟩ = 0 :=
    b.property.2.1 ⟨fun t => s (1,t),by fun_prop⟩
  simp [cup12,hc,h11,h12,h21,h22]

theorem cup21_normal (b : N1 X) (a : Z2 X) : Normal3 (cup21 a.val b.val) := by
  intro s
  have hc : b.val ⟨fun _ => s (1,1),continuous_const⟩ = 0 := b.property _
  have h11 : a.val ⟨fun t => s (t.1,0),by fun_prop⟩ = 0 :=
    a.property.1 ⟨fun t => s (t,0),by fun_prop⟩
  have h12 : a.val ⟨fun t => s (t.2,0),by fun_prop⟩ = 0 :=
    a.property.2.1 ⟨fun t => s (t,0),by fun_prop⟩
  have h21 : a.val ⟨fun t => s (0,t.1),by fun_prop⟩ = 0 :=
    a.property.1 ⟨fun t => s (0,t),by fun_prop⟩
  have h22 : a.val ⟨fun t => s (0,t.2),by fun_prop⟩ = 0 :=
    a.property.2.1 ⟨fun t => s (0,t),by fun_prop⟩
  simp [cup21,hc,h11,h12,h21,h22]

def pairing (c : Cycle X) (a b : Z2 X) := c.eval (cup22 a.val b.val)

theorem pairing_push (c : Cycle X) (f : C(X,Y)) (a b : Z2 Y) :
    pairing (c.push f) a b = pairing c (pullZ f a) (pullZ f b) := rfl

theorem pairing_bound_left (c : Cycle X) (a : N1 X) (b : Z2 X) :
    pairing c (delta X a) b = 0 := by
  have h : d3 (cup12 a.val b.val) = cup22 (d1 a.val) b.val := by
    funext s
    rw [leibniz12]
    simp [cup13,b.property.2.2]
  change c.eval (cup22 (d1 a.val) b.val) = 0
  rw [← h]
  exact c.closed _ (cup12_normal a b)

theorem pairing_bound_right (c : Cycle X) (a : Z2 X) (b : N1 X) :
    pairing c a (delta X b) = 0 := by
  have h : d3 (cup21 a.val b.val) = cup22 a.val (d1 b.val) := by
    funext s
    rw [leibniz21]
    simp [cup31,a.property.2.2]
  change c.eval (cup22 a.val (d1 b.val)) = 0
  rw [← h]
  exact c.closed _ (cup21_normal b a)

theorem pairing_sub_left (c : Cycle X) (a a' b : Z2 X) :
    pairing c (a - a') b = pairing c a b - pairing c a' b := by
  unfold pairing Cycle.eval
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [cup22,Submodule.coe_sub,Pi.sub_apply]
  ring

theorem pairing_sub_right (c : Cycle X) (a b b' : Z2 X) :
    pairing c a (b - b') = pairing c a b - pairing c a b' := by
  unfold pairing Cycle.eval
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [cup22,Submodule.coe_sub,Pi.sub_apply]
  ring

theorem pairing_congr (c : Cycle X) {a a' b b' : Z2 X}
    (ha : cls a = cls a') (hb : cls b = cls b') : pairing c a b = pairing c a' b' := by
  obtain ⟨u,hu⟩ := (Submodule.Quotient.eq (delta X).range).mp ha
  obtain ⟨v,hv⟩ := (Submodule.Quotient.eq (delta X).range).mp hb
  have A := pairing_bound_left c u b
  have B := pairing_bound_right c a' v
  rw [hu,pairing_sub_left,sub_eq_zero] at A
  rw [hv,pairing_sub_right,sub_eq_zero] at B
  exact A.trans B

def intersect (c : Cycle X) (a b : H2 X) : ℤ :=
  pairing c (cls_surjective a).choose (cls_surjective b).choose

theorem intersect_cls (c : Cycle X) (a b : Z2 X) :
    intersect c (cls a) (cls b) = pairing c a b :=
  pairing_congr c (cls_surjective (cls a)).choose_spec (cls_surjective (cls b)).choose_spec

theorem intersect_push (c : Cycle X) (f : C(X,Y)) (a b : H2 Y) :
    intersect (c.push f) a b = intersect c (pull f a) (pull f b) := by
  obtain ⟨a,rfl⟩ := cls_surjective a
  obtain ⟨b,rfl⟩ := cls_surjective b
  rw [pull_cls,pull_cls,intersect_cls,intersect_cls,pairing_push]

end Cubical
end PhaseObstruction
end
