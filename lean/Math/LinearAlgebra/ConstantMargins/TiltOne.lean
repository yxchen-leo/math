module

public import Math.LinearAlgebra.ConstantMargins.TiltPure

/-!
# An arbitrary exceptional row, with no cutoff on order or margins

There can be arbitrarily many positive entries in the distinguished
row. Only the other rows have support at most two. The proof uses the
binomial product theorem and counts subsets of permutation layers.
-/

@[expose] public section
noncomputable section
namespace Margin.Tilt
open Finset Real
set_option autoImplicit false

open Cross
variable {k m n : ℕ} {B : Table k} {A : Box k m}


def narrow (B : Table k) : Prop :=
  ∃ r, ∀ i, i ≠ r → (active B i).card ≤ 2

theorem impure_strict (hm : 0 < m) (hn : m < n) (hb : hasMargins n B)
    (r : Fin k) (hr : ¬pureRow n B r)
    (hs : ∀ i, i ≠ r → (active B i).card ≤ 2) :
    reference k m n < W m n B := by
  let c := (n.choose m:ℚ)
  let f := (c^2)^(k-1)
  have hc : 0 < c := Nat.cast_pos.mpr (Nat.choose_pos hn.le)
  have hf : 0 < f := pow_pos (pow_pos hc _) _
  have count : c ≤ ∑ A ∈ lowerMatrices m B, (choices B A r:ℚ) := by
    unfold c
    exact_mod_cast total_choices hb r m
  have h (A : Box k m) (ha : A ∈ lowerMatrices m B) :
      f * (c * choices B A r) < mass n B A := by
    obtain ⟨hu,he⟩ := row_comparison hm hn hb ha r
    rw [mass_one_row hn.le (hm.trans hn) hb ha r hs]
    exact mul_lt_mul_of_pos_left (lt_of_le_of_ne hu (mt he.mp hr)) hf
  obtain ⟨A,ha⟩ := legal_nonempty hn.le hb
  have ht := sum_lt_sum (s := lowerMatrices m B) (fun U hu => (h U hu).le) ⟨A,ha,h A ha⟩
  rw [← mul_sum,← mul_sum] at ht
  have hu := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left count hc.le) hf.le
  refine lt_of_eq_of_lt ?_ (hu.trans_lt ht)
  rw [reference]
  change c^(2*k) = f*(c*c)
  unfold f
  rw [← pow_mul,show c*c=c^2 by ring,← pow_add,show 2*(k-1)+2=2*k by have := r.pos;omega]

theorem W_strict (hm : 0 < m) (hn : m < n) (hb : hasMargins n B)
    (hs : narrow B) (np : ¬∃ p, B = scaled p n) :
    reference k m n < W m n B := by
  obtain ⟨r,hr⟩ := hs
  by_cases h : pureRow n B r
  · have hex : ∃ i, ¬pureRow n B i := not_forall.mp (mt (pure_scaled (hm.trans hn) hb) np)
    obtain ⟨i,hi⟩ := hex
    refine impure_strict hm hn hb i hi (fun j _ => ?_)
    by_cases hj : j = r
    · rw [hj]
      exact pure_support (hm.trans hn) hb h
    · exact hr j hj
  exact impure_strict hm hn hb r h hr

/-- The original rational inequality and the complete equality condition in this class. -/
theorem one_exception (hm : 0 < m) (hn : m < n) (hb : hasMargins n B)
    (hs : ∃ r, ∀ i, i ≠ r → (univ.filter fun j => 0 < B i j).card ≤ 2) :
    (n.choose m:ℚ)^(2*(k:ℤ)-(k:ℤ)^2) ≤ total m n B ∧
      (total m n B = (n.choose m:ℚ)^(2*(k:ℤ)-(k:ℤ)^2) ↔ ∃ p, B = scaled p n) := by
  by_cases hp : ∃ p, B = scaled p n
  · obtain ⟨p,rfl⟩ := hp
    exact ⟨(perm_equality p hn.le).ge,iff_of_true (perm_equality p hn.le) ⟨p,rfl⟩⟩
  have ht := W_strict hm hn hb hs hp
  rw [W_eq,ref_value hn.le] at ht
  have h := lt_of_mul_lt_mul_left ht
    (pow_nonneg (Nat.cast_nonneg (n.choose m)) (k*k))
  exact ⟨h.le,iff_of_false h.ne' hp⟩

theorem one_coefficient (hm : 0 < m) (hn : m < n) (hb : hasMargins n B)
    (hs : narrow B) :
    coeff n B ≤ convolution m n B ∧
      (coeff n B = convolution m n B ↔ ∃ p, B = scaled p n) := by
  have h := one_exception hm hn hb hs
  exact ⟨(comparison hn.le hb).mp h.1,(coef_equal hn.le hb).trans h.2⟩

end Margin.Tilt
