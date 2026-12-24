module

public import Math.LinearAlgebra.ConstantMargins.CrossDouble

/-!
# All equality cases from the weak bound in doubled order

The weak bound is an explicit hypothesis of this file. It is used at
most once, at a table of twice the original order. The support test for
numerical evaluations also includes the case of no perfect matching.
-/

@[expose] public section
noncomputable section
namespace Margin.Cross
open Finset
set_option autoImplicit false

open Tilt
variable {k m n : ℕ}
variable {B : Fin k → Fin k → ℕ}


def doubledBound (k m n : ℕ) : Prop :=
  ∀ D : Table (2*k), hasMargins n D → baseline (2*k) m n ≤ total m n D

theorem mixed (hn : 0 < n) (hb : hasMargins n B) (h : ¬∃ p, B = scaled p n) :
    ∃ e : Cell k, 0 < B e.1 e.2 ∧ B e.1 e.2 < n := by
  have h' := not_forall.mp (mt (pure_scaled hn hb) h)
  obtain ⟨i,hi⟩ := h'
  obtain ⟨j,hj⟩ := not_forall.mp hi
  have hh := bound hb i j
  exact ⟨(i,j),by dsimp;omega,by dsimp;omega⟩

theorem gap_of_double (hm : 0 < m) (hn : m < n) (hb : hasMargins n B)
    (h : doubledBound k m n) (np : ¬∃ p, B = scaled p n) :
    baseline k m n < total m n B ∧
    1 + 2 / reference k m n ≤ Z m n B ^ 2 := by
  obtain ⟨e,he,hu⟩ := mixed (hm.trans hn) hb np
  exact strict_at_cell hm hn hb e he hu (h _ (lift_margins e hb))

theorem equality_of_double (hm : 0 < m) (hn : m < n) (hb : hasMargins n B)
    (h : doubledBound k m n) :
    baseline k m n ≤ total m n B ∧
    (total m n B = baseline k m n ↔ ∃ p, B = scaled p n) := by
  by_cases he : ∃ p, B = scaled p n
  · obtain ⟨p,rfl⟩ := he
    exact ⟨(perm_equality p hn.le).ge,iff_of_true (perm_equality p hn.le) ⟨p,rfl⟩⟩
  have ht := (gap_of_double hm hn hb h he).1
  exact ⟨ht.le,iff_of_false ht.ne' he⟩

theorem coefficient_of_double (hm : 0 < m) (hn : m < n) (hb : hasMargins n B)
    (h : doubledBound k m n) :
    coeff n B ≤ convolution m n B ∧
    (coeff n B = convolution m n B ↔ ∃ p, B = scaled p n) := by
  obtain ⟨hu,he⟩ := equality_of_double hm hn hb h
  exact ⟨(comparison hn.le hb).mp hu,(coef_equal hn.le hb).trans he⟩

theorem evaluation_of_double {l : ℕ} (hm : 0 < m) (hl : 0 < l)
    {X : Fin k → Fin k → ℝ} (hx : ∀ i j, 0 ≤ X i j) (h : doubledBound k m (m+l)) :
    evaluate (m+l) X ≤ evaluate m X * evaluate l X ∧
    (evaluate (m+l) X = evaluate m X * evaluate l X ↔
      ∀ p q, supports X p → supports X q → p = q) :=
  evaluated_sharp hm hl hx (fun _ hb _ => coefficient_of_double hm (by omega) hb h)

end Margin.Cross
