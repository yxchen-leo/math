module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Combinatorics.DyadicFourCycles.CycleNumerals
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section

noncomputable section
namespace CycleComparison.Fixed
open Matrix

variable {X U V : Type} [Fintype X] [DecidableEq X] [Fintype U] [Fintype V] {j : ℕ}

section
open scoped CycleComparison.Numerals

/-- Four local real arrays, with no simultaneous bound on their heights. -/
structure Term (X U V : Type) where
  a : X → U → V → ℝ
  b : X → U → V → ℝ
  c : X → U → V → ℝ
  d : X → U → V → ℝ

def Term.eval (t : Term X U V) (x y z w : X) : ℝ :=
  ∑ i : U × U, ∑ r : V × V,
    t.a x i.1 r.2 * t.b y i.1 r.1 * t.c z i.2 r.1 * t.d w i.2 r.2

/-- Entrywise equality modulo one to half the crossing tensor. -/
def Exact (t : Fin j → Term X U V) : Prop :=
  ∀ x y z w : X, ∃ c : ℤ, ∑ l, (t l).eval x y z w =
    (if x = z ∧ y = w then (1:ℝ) / 2 else 0) + c

abbrev Word (n : ℕ) := Fin (2 ^ n)

def Attain (n u v j : ℕ) : Prop :=
  ∃ t : Fin j → Term (Word n) (Word u) (Word v), Exact t

/-- At each site the only nonzero entry allowed is a fixed amplitude.
One site carries 1/2 and each of the other three carries 1. -/
def Term.Binary (t : Term X U V) : Prop :=
  ∃ a b c d : ℝ, (a = 1 ∨ a = 1/2) ∧ (b = 1 ∨ b = 1/2) ∧
    (c = 1 ∨ c = 1/2) ∧ (d = 1 ∨ d = 1/2) ∧ a * b * c * d = 1/2 ∧
    ∀ x i r, (t.a x i r = 0 ∨ t.a x i r = a) ∧
      (t.b x i r = 0 ∨ t.b x i r = b) ∧
      (t.c x i r = 0 ∨ t.c x i r = c) ∧
      (t.d x i r = 0 ∨ t.d x i r = d)

def Bits (n u v j : ℕ) : Prop :=
  ∃ t : Fin j → Term (Word n) (Word u) (Word v), Exact t ∧ ∀ i, (t i).Binary

end

/-- An integer matrix congruent to the identity modulo two has full
real rank. The correction may have arbitrarily large integer entries. -/
theorem rank_half (A : Matrix X X ℝ)
    (h : ∀ i k, ∃ c : ℤ, A i k = (if i = k then (1:ℝ) else 0) + 2 * c) :
    A.rank = Fintype.card X := by
  let M : Matrix X X ℤ := Matrix.of fun i k =>
    (if i = k then 1 else 0) + 2 * (h i k).choose
  have hm : (Int.castRingHom (ZMod 2)).mapMatrix M = 1 := by
    ext i k
    simp [M, RingHom.mapMatrix_apply, Matrix.one_apply, show (2 : ZMod 2) = 0 from rfl]
  have hn : M.det ≠ 0 := fun hc => zero_ne_one (α := ZMod 2) <| calc
    0 = (Int.castRingHom (ZMod 2)) M.det := by simp [hc]
    _ = 1 := by rw [RingHom.map_det, hm, Matrix.det_one]
  have ha : A = (Int.castRingHom ℝ).mapMatrix M :=
    Matrix.ext fun i k => (h i k).choose_spec.trans (by simp [M, RingHom.mapMatrix_apply])
  have hdet : A.det = (M.det : ℝ) := by rw [ha, ← RingHom.map_det, Int.coe_castRingHom]
  exact A.rank_of_isUnit ((A.isUnit_iff_isUnit_det).mpr
    (hdet.symm ▸ isUnit_iff_ne_zero.mpr (Int.cast_ne_zero.mpr hn)))

/-- Fix the two wires between the first and the last pair of terminals. -/
def left (t : Fin j → Term X U V) : Matrix (X × X) (Fin j × V × V) ℝ :=
  Matrix.of fun x p => 2 * ∑ i, (t p.1).a x.1 i p.2.2 * (t p.1).b x.2 i p.2.1

def right (t : Fin j → Term X U V) : Matrix (Fin j × V × V) (X × X) ℝ :=
  Matrix.of fun p x => ∑ k, (t p.1).c x.1 k p.2.1 * (t p.1).d x.2 k p.2.2

omit [Fintype X] [DecidableEq X] in
lemma cut_eval (t : Term X U V) (x y z w : X) :
    t.eval x y z w = ∑ r : V × V, (∑ i, t.a x i r.2 * t.b y i r.1) *
      (∑ k, t.c z k r.1 * t.d w k r.2) := by
  rw [Term.eval, Finset.sum_comm]
  simp only [Finset.sum_mul]
  simp only [Fintype.sum_prod_type, Finset.mul_sum, mul_assoc]

omit [Fintype X] [DecidableEq X] in
lemma flatten (t : Fin j → Term X U V) (x y : X × X) :
    (left t * right t) x y = 2 * ∑ l, (t l).eval x.1 x.2 y.1 y.2 := by
  simp only [Matrix.mul_apply, left, right, of_apply, cut_eval, Fintype.sum_prod_type,
    mul_assoc, ← Finset.mul_sum]


lemma width_bound {t : Fin j → Term X U V} (h : Exact t) :
    Fintype.card X * Fintype.card X ≤ j * (Fintype.card V * Fintype.card V) := by
  have he : ∀ x y, ∃ c : ℤ, (left t * right t) x y =
      (if x = y then (1:ℝ) else 0) + 2 * c := by
    intro x y
    obtain ⟨c, hc⟩ := h x.1 x.2 y.1 y.2
    exact ⟨c, by simp [flatten, hc, Prod.ext_iff, mul_add, mul_ite]⟩
  simpa [rank_half _ he, Fintype.card_prod] using
    (Matrix.rank_mul_le_left (left t) (right t)).trans (left t).rank_le_card_width

/-- Change which pair of opposite sides is cut. -/
def Term.turn (t : Term X U V) : Term X V U :=
  ⟨fun x r i => t.b x i r, fun x r i => t.c x i r,
    fun x r i => t.d x i r, fun x r i => t.a x i r⟩

omit [Fintype X] [DecidableEq X] in
lemma turn_eval (t : Term X U V) (x y z w : X) :
    t.turn.eval y z w x = t.eval x y z w := by
  rw [Term.eval, Term.eval, Finset.sum_comm]
  exact Fintype.sum_equiv (Equiv.prodComm U U) _ _ fun i =>
    Fintype.sum_congr _ _ fun r => by simp [Term.turn, mul_assoc, mul_comm]

omit [Fintype X] in
lemma Exact.turn {t : Fin j → Term X U V} (h : Exact t) :
    Exact (fun i => (t i).turn) := fun y z w x => by
  simpa only [turn_eval, and_comm, eq_comm (a := x)] using h x y z w

lemma Attain.swap {n u v : ℕ} : Attain n u v j → Attain n v u j
  | ⟨_, h⟩ => ⟨_, h.turn⟩

lemma general_cut {n u v : ℕ} (hv : v ≤ n) (h : Attain n u v j) :
    2^(2*(n-v)) ≤ j := by
  have hw := width_bound h.choose_spec
  apply Nat.le_of_mul_le_mul_right (c := 2^v * 2^v) _ (Nat.mul_pos (Nat.two_pow_pos v) (Nat.two_pow_pos v))
  rw [← pow_add,← pow_add,show 2*(n-v)+(v+v) = n+n by omega,pow_add (2:ℕ) n n,pow_add]
  simpa only [Word,Fintype.card_fin] using hw

lemma one_cut (u v : ℕ) (h : Attain (u+v) u v j) : 2^(2*u) ≤ j := by
  simpa only [Nat.add_sub_cancel] using general_cut (Nat.le_add_left v u) h

/-- Two opposite cuts, with the same split used by every summand. -/
theorem required {u v : ℕ} (h : Attain (u+v) u v j) : 2^(2*max u v) ≤ j :=
  (le_total v u).elim
    (fun hu => (max_eq_left hu).symm ▸ one_cut u v h)
    (fun hv => (max_eq_right hv).symm ▸ one_cut v u ((Nat.add_comm u v) ▸ h.swap))

variable {R : Type} [DecidableEq R] [DecidableEq U] [DecidableEq V]

/-- Use the two paths for the first two blocks of the label. Each term
checks one value of the residual block and one full label at the other input. -/
def route (e : X ≃ V × V × R) (ι : V ↪ U) (p : R × X) : Term X U V where
  a x i d := if ι (e x).1 = i then if (e x).2.1 = d then
    if (e x).2.2 = p.1 then 1/2 else 0 else 0 else 0
  b y i b := if ι b = i then if y = p.2 then 1 else 0 else 0
  c z k b := if ι (e z).2.1 = k then if (e z).1 = b then
    if (e z).2.2 = p.1 then 1 else 0 else 0 else 0
  d w k d := if ι d = k then if w = p.2 then 1 else 0 else 0

omit [Fintype X] in
lemma route_eval (e : X ≃ V × V × R) (ι : V ↪ U) (p : R × X) (x y z w : X) :
    (route e ι p).eval x y z w =
      if ((e x).2.2,y) = p then if x = z ∧ y = w then 1/2 else 0 else 0 := by
  simp only [cut_eval, route, Fintype.sum_prod_type, ite_mul, zero_mul, one_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, ι.injective.eq_iff]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_one]
  have hmatch : x = z ↔ (e x).1 = (e z).1 ∧ (e x).2.1 = (e z).2.1 ∧
      (e x).2.2 = (e z).2.2 := by simp only [← Prod.ext_iff, e.injective.eq_iff]
  grind

lemma solved_route [Fintype R] (e : X ≃ V × V × R) (ι : V ↪ U) (f : Fin j ≃ R × X) :
    Exact (fun l => route e ι (f l)) := fun x y z w =>
  ⟨0, calc
    _ = ∑ p, (route e ι p).eval x y z w := Equiv.sum_comp f _
    _ = _ := by simp [route_eval]⟩

omit [Fintype X] [Fintype U] [Fintype V] in
lemma route_binary (e : X ≃ V × V × R) (ι : V ↪ U) (p : R × X) :
    (route e ι p).Binary :=
  ⟨1/2, 1, 1, 1, .inr rfl, .inl rfl, .inl rfl, .inl rfl, by simp,
    fun x i r => by grind [route]⟩

lemma Bits.swap {n u v : ℕ} : Bits n u v j → Bits n v u j
  | ⟨_, h, hd⟩ => ⟨_, h.turn, fun i => by
    obtain ⟨a,b,c,d,ha,hb,hc,hk,hp,he⟩ := hd i
    exact ⟨b,c,d,a,hb,hc,hk,ha,Eq.trans (by ring) hp, fun x r k =>
      let g := he x k r
      ⟨g.2.1,g.2.2.1,g.2.2.2,g.1⟩⟩⟩

lemma route_wide {n u v : ℕ} (hu : v ≤ u) (hn : 2*v ≤ n) :
    Bits n u v (2^(2*(n-v))) := by
  let e : Word n ≃ Word v × Word v × Word (n-2*v) :=
    Fintype.equivOfCardEq (by
      simp only [Word,Fintype.card_fin,Fintype.card_prod,← pow_add]
      rw [show v+(v+(n-2*v))=n by omega])
  let f : Fin (2^(2*(n-v))) ≃ Word (n-2*v) × Word n :=
    Fintype.equivOfCardEq (by
      simp only [Word,Fintype.card_fin,Fintype.card_prod,← pow_add]
      rw [show n-2*v+n=2*(n-v) by omega])
  let ι : Word v ↪ Word u := Fin.castLEEmb (Nat.pow_le_pow_right (by decide) hu)
  exact ⟨_, solved_route e ι f, fun i => route_binary e ι (f i)⟩

lemma route_count {u v : ℕ} (hu : v ≤ u) : Bits (u+v) u v (2^(2*u)) := by
  simpa only [Nat.add_sub_cancel] using route_wide hu (show 2*v ≤ u+v by omega)

lemma wide_cut {n u v : ℕ} (hn : min u v ≤ n) (h : Attain n u v j) :
    2^(2*(n-min u v)) ≤ j := by
  rcases le_total v u with h₁|h₂
  · rw [min_eq_right h₁] at hn ⊢
    exact general_cut hn h
  · rw [min_eq_left h₂] at hn ⊢
    exact general_cut hn h.swap

/-- The external width need not equal the sum of the edge widths.
Only the smaller width enters the exact optimum once two blocks fit. -/
theorem wide_optimal (n u v : ℕ) (hn : 2 * min u v ≤ n) :
    IsLeast {j | Attain n u v j} (2^(2*(n-min u v))) ∧
    Bits n u v (2^(2*(n-min u v))) := by
  have h : Bits n u v (2^(2*(n-min u v))) := by
    rcases le_total v u with h₁|h₂
    · rw [min_eq_right h₁] at hn ⊢
      exact route_wide h₁ hn
    · rw [min_eq_left h₂] at hn ⊢
      exact (route_wide h₂ hn).swap
  exact ⟨⟨⟨_,h.choose_spec.1⟩,fun _ hj => wide_cut (by omega) hj⟩,h⟩

/-- The balanced-budget count is too small at every larger external width. -/
theorem wider_impossible {n u v : ℕ} (hn : u+v < n) :
    ¬ Attain n u v (2^(2*max u v)) := by
  intro h
  have hw := wide_cut (show min u v ≤ n by omega) h
  exact (not_le_of_gt (Nat.pow_lt_pow_right (by decide : 1 < 2)
    (show 2*max u v < 2*(n-min u v) by omega))) hw

theorem construct (u v : ℕ) : Bits (u+v) u v (2^(2*max u v)) :=
  (le_total v u).elim
    (fun hu => (max_eq_left hu).symm ▸ route_count hu)
    (fun hv => (max_eq_right hv).symm ▸ ((Nat.add_comm v u) ▸ (route_count hv).swap))

/-- The exact optimum for a common split, even with unrestricted real entries. -/
theorem optimal (u v : ℕ) :
    IsLeast {j | Attain (u+v) u v j} (2^(2*max u v)) :=
  ⟨⟨_, (construct u v).choose_spec.1⟩, fun _ h => required h⟩

end CycleComparison.Fixed

end
