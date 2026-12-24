module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Combinatorics.DyadicFourCycles.FixedExact
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace CycleComparison.Fixed

variable {X U V : Type} [Fintype U] [Fintype V] {j : ℕ}

section
open scoped CycleComparison.Numerals

def Term.Bounded (t : Term X U V) (b : ℕ) : Prop :=
  ∀ x i r, |t.a x i r| ≤ 2^b ∧ |t.b x i r| ≤ 2^b ∧
    |t.c x i r| ≤ 2^b ∧ |t.d x i r| ≤ 2^b

/-- A fixed split, with an entry bound and error modulo one. -/
def Approx (n u v j b P : ℕ) : Prop :=
  ∃ t : Fin j → Term (Word n) (Word u) (Word v), (∀ i, (t i).Bounded b) ∧
    ∀ x y z w, ∃ c : ℤ, |(∑ l, (t l).eval x y z w) -
      (if x = z ∧ y = w then (1:ℝ) / 2 else 0) - c| ≤ 1 / 2^P

end

variable [DecidableEq X]

lemma Approx.swap {n u v j b P : ℕ} : Approx n u v j b P → Approx n v u j b P
  | ⟨t, hb, ht⟩ => ⟨fun i => (t i).turn, fun i x r k =>
      let h := hb i x k r
      ⟨h.2.1, h.2.2.1, h.2.2.2, h.1⟩,
    fun y z w x => by simpa only [turn_eval, and_comm, eq_comm (a := x)] using ht x y z w⟩

variable {A B : Type} {m n : ℕ} [DecidableEq A] [DecidableEq B] [DecidableEq V]
  [DecidableEq U]

/-- The pair of prefix labels selects the term. The suffixes contribute
powers of two at their own sites. -/
def packTerm (P : ℕ) (e : X ≃ V × V × A × Fin m) (g : X ≃ B × Fin n)
    (ι : V ↪ U) (p : A × B) : Term X U V where
  a x i d := if ι (e x).1 = i then if (e x).2.1 = d then if (e x).2.2.1 = p.1
    then (2:ℝ)^(P*(n*(e x).2.2.2.val))/2 else 0 else 0 else 0
  b y i b := if ι b = i then if (g y).1 = p.2
    then (2:ℝ)^(P*(g y).2.val) else 0 else 0
  c z k b := if ι (e z).2.1 = k then if (e z).1 = b then if (e z).2.2.1 = p.1
    then ((2:ℝ)^(P*(n*(e z).2.2.2.val)))⁻¹ else 0 else 0 else 0
  d w k d := if ι d = k then if (g w).1 = p.2
    then ((2:ℝ)^(P*(g w).2.val))⁻¹ else 0 else 0

def code (e : X ≃ V × V × A × Fin m) (g : X ≃ B × Fin n) (x y : X) : Fin (m*n) :=
  finProdFinEquiv ((e x).2.2.2, (g y).2)

def digit (P i k : ℕ) : ℝ := ((2:ℝ)^(P*i)/(2:ℝ)^(P*k))/2


lemma digit_split (P a b c d : ℕ) :
    digit P (b+a) (d+c) = (2:ℝ)^(P*a)/2 * 2^(P*b) *
      (((2:ℝ)^(P*c))⁻¹ * ((2:ℝ)^(P*d))⁻¹) := by
  simp only [digit, Nat.mul_add, pow_add, div_eq_mul_inv, mul_inv]
  ring

omit [DecidableEq X] in
lemma packed_eval (P : ℕ) (e : X ≃ V × V × A × Fin m) (g : X ≃ B × Fin n)
    (ι : V ↪ U) (p : A × B) (x y z w : X) :
    (packTerm P e g ι p).eval x y z w =
      if ((e x).2.2.1,(g y).1) = p then
        if (e x).1 = (e z).1 ∧ (e x).2.1 = (e z).2.1 ∧
            ((e z).2.2.1,(g w).1) = p
        then digit P (code e g x y).val (code e g z w).val else 0
      else 0 := by
  simp only [cut_eval, packTerm, Fintype.sum_prod_type, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, ι.injective.eq_iff]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hprod : digit P (code e g x y).val (code e g z w).val =
      (2:ℝ)^(P*(n*(e x).2.2.2.val))/2 * 2^(P*(g y).2.val) *
      (((2:ℝ)^(P*(n*(e z).2.2.2.val)))⁻¹ * ((2:ℝ)^(P*(g w).2.val))⁻¹) :=
    digit_split P _ _ _ _
  simp only [ite_mul, zero_mul, ← hprod]
  grind

/-- Distinct suffix values produce an integer or a small positive real. -/
lemma digit_spec {P : ℕ} (hP : 0 < P) (i k : ℕ) :
    ∃ c : ℤ, |digit P i k - (if i = k then 1/2 else 0) - c| ≤ 1 / 2^P := by
  rcases lt_trichotomy i k with h | h | h
  · refine ⟨0, ?_⟩
    rw [ite_eq_right h.ne, Int.cast_zero, sub_zero, sub_zero, digit, abs_of_pos (by positivity),
      div_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add, ← pow_succ]
    exact pow_le_pow_right₀ (by norm_num) ((Nat.mul_succ P i) ▸
      Nat.le_succ_of_le (Nat.mul_le_mul_left P h))
  · exact ⟨0, by simp [digit, h, show (0:ℝ) ≤ (2^P)⁻¹ by positivity]⟩
  · obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le (Nat.mul_lt_mul_of_pos_left h hP)
    have eq : digit P i k = ((2^l : ℤ) : ℝ) := by
      simp [digit, hl, pow_add, pow_succ]
      field_simp
    exact ⟨2^l, by simp [eq, h.ne', show (0:ℝ) ≤ (2^P)⁻¹ by positivity]⟩

omit [DecidableEq X] [Fintype U] [Fintype V] in
lemma pack_bounds (P : ℕ) (e : X ≃ V × V × A × Fin m) (g : X ≃ B × Fin n)
    (ι : V ↪ U) (p : A × B) : (packTerm P e g ι p).Bounded (P * (m*n-1)) := by
  intro x i r
  have hidx : (g x).2.val + n*(e x).2.2.2.val ≤ m*n-1 :=
    Nat.le_sub_one_of_lt (code e g x x).isLt
  have guard {q : Prop} [Decidable q] {v : ℝ} (h : |v| ≤ 2^(P*(m*n-1))) :
      |if q then v else 0| ≤ (2:ℝ)^(P*(m*n-1)) :=
    (Classical.em q).elim (fun hq => (ite_eq_left hq).symm ▸ h)
      (fun hq => by simp [hq, show (0:ℝ) ≤ 2^(P*(m*n-1)) by positivity])
  have hp (d : ℕ) : 1 ≤ (2:ℝ)^d := one_le_pow₀ (by norm_num)
  have inv (d : ℕ) : |((2:ℝ)^d)⁻¹| ≤ 2^(P*(m*n-1)) :=
    (abs_of_pos (by positivity)).le.trans ((inv_le_one_of_one_le₀ (hp d)).trans (hp _))
  exact ⟨guard (guard (guard ((abs_of_pos (by positivity)).le.trans
      ((div_le_self (by positivity) (by norm_num)).trans (pow_le_pow_right₀ (by norm_num)
        (Nat.mul_le_mul_left P ((Nat.le_add_left _ _).trans hidx))))))),
    guard (guard ((abs_of_pos (by positivity)).le.trans
      (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left P ((Nat.le_add_right _ _).trans hidx))))),
    guard (guard (guard (inv _))), guard (guard (inv _))⟩

lemma pack_error [Fintype A] [Fintype B] {P : ℕ} (hP : 0 < P)
    (e : X ≃ V × V × A × Fin m) (g : X ≃ B × Fin n) (ι : V ↪ U) (l : Fin j ≃ A × B)
    (x y z w : X) :
    ∃ c : ℤ, |(∑ i, (packTerm P e g ι (l i)).eval x y z w) -
        (if x = z ∧ y = w then (1:ℝ) / 2 else 0) - c| ≤ 1 / 2^P := by
  rw [Equiv.sum_comp l (fun p => (packTerm P e g ι p).eval x y z w)]
  simp only [packed_eval, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have key : (code e g x y).val = (code e g z w).val ↔
      (e x).2.2.2 = (e z).2.2.2 ∧ (g y).2 = (g w).2 := by
    simp only [← Fin.ext_iff, code, finProdFinEquiv.injective.eq_iff, Prod.mk.injEq]
  split
  · rename_i h
    have heq : (x = z ∧ y = w) ↔ (code e g x y).val = (code e g z w).val :=
      ⟨fun ⟨hx,hy⟩ => by rw [hx, hy], fun hxy =>
        ⟨e.injective (Prod.ext h.1 (Prod.ext h.2.1 (Prod.ext
          (Prod.mk.inj h.2.2.symm).1 (key.mp hxy).1))),
         g.injective (Prod.ext (Prod.mk.inj h.2.2.symm).2 (key.mp hxy).2)⟩⟩
    simpa only [heq] using digit_spec hP (code e g x y).val (code e g z w).val
  · have hm : ¬(x = z ∧ y = w) := by grind
    exact ⟨0, by simp [hm, show (0:ℝ) ≤ (2^P)⁻¹ by positivity]⟩

lemma wide_pack_count {N u v f P : ℕ} (hu : v ≤ u) (hn : 2*v ≤ N) (hf : f ≤ 2*(N-v)) (hP : 0 < P) :
    Approx N u v (2^f) (P * (2^(2*(N-v)-f)-1)) P := by
  let a := min (N-2*v) f
  let c := f-a
  let r := N-2*v-a
  let s := N-c
  have lengths : (v + (v + (a+r)) = N) ∧ (c+s = N) ∧
      (a+c = f) ∧ (r+s = 2*(N-v)-f) := by omega
  let e : Word N ≃ Word v × Word v × Word a × Word r :=
    Fintype.equivOfCardEq (by simp only [Word, Fintype.card_fin, Fintype.card_prod,
      ← pow_add, lengths.1])
  let g : Word N ≃ Word c × Word s :=
    Fintype.equivOfCardEq (by simp only [Word, Fintype.card_fin, Fintype.card_prod,
      ← pow_add, lengths.2.1])
  let l : Fin (2^f) ≃ Word a × Word c :=
    Fintype.equivOfCardEq (by simp only [Word, Fintype.card_fin, Fintype.card_prod,
      ← pow_add, lengths.2.2.1])
  let ι : Word v ↪ Word u := Fin.castLEEmb (Nat.pow_le_pow_right (by decide) hu)
  exact ⟨_, (fun i => by simpa only [← pow_add, lengths.2.2.2] using pack_bounds P e g ι (l i)),
    pack_error hP e g ι l⟩

lemma packed_count {u v f P : ℕ} (hu : v ≤ u) (hf : f ≤ 2*u) (hP : 0 < P) :
    Approx (u+v) u v (2^f) (P * (2^(2*u-f)-1)) P := by
  simpa only [Nat.add_sub_cancel] using wide_pack_count hu (show 2*v ≤ u+v by omega)
    (show f ≤ 2*(u+v-v) by omega) hP

/-- Every prefix length up to the logarithm of the exact optimum is available. -/
theorem wide_packed (N u v f P : ℕ) (hn : 2 * min u v ≤ N)
    (hf : f ≤ 2*(N-min u v)) (hP : 0 < P) :
    Approx N u v (2^f) (P * (2^(2*(N-min u v)-f)-1)) P := by
  rcases le_total v u with h₁|h₂
  · rw [min_eq_right h₁] at hn hf ⊢
    exact wide_pack_count h₁ hn hf hP
  · rw [min_eq_left h₂] at hn hf ⊢
    exact (wide_pack_count h₂ hn hf hP).swap

/-- The positional construction works at every positive precision, including
one term (zero prefix bits) and the full budget of prefix bits. -/
theorem packed (u v f P : ℕ) (hf : f ≤ 2 * max u v) (hP : 0 < P) :
    Approx (u+v) u v (2^f) (P * (2^(2*max u v-f)-1)) P :=
  (le_total v u).elim
    (fun hu => (max_eq_left hu).symm ▸ packed_count hu ((max_eq_left hu) ▸ hf) hP)
    (fun hv => (max_eq_right hv).symm ▸ ((Nat.add_comm v u) ▸
      (packed_count hv ((max_eq_right hv) ▸ hf) hP).swap))

theorem single (u v P : ℕ) (hP : 0 < P) :
    Approx (u+v) u v 1 (P*(2^(2*max u v)-1)) P := by
  simpa using packed u v 0 P (Nat.zero_le _) hP

end CycleComparison.Fixed

end
