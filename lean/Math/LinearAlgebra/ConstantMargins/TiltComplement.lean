module

public import Math.LinearAlgebra.ConstantMargins.TiltProduct
public import Math.LinearAlgebra.ConstantMargins.CrossMass

/-!
# The complement product on one row

The upper bound in this application was described by yuka30240 in
Left to Solve note 2762309 for MO 198423. Here the sharp array
inequality also identifies every equality case.
-/

@[expose] public section
noncomputable section
namespace Margin.Tilt
open Finset Real
set_option autoImplicit false

variable {m n r x y : ℕ} {q : ℝ}


variable {k : ℕ} {B : Fin k → Fin k → ℕ} {A : Cross.Box k m}

theorem remainder_sum {a : Fin k → ℕ} (h : ∑ i, a i = m) :
    ∑ i, (m-a i) = (k-1)*m := by
  have hh (i : Fin k) (_ : i ∈ univ) : a i ≤ m :=
    (single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (mem_univ _)).trans_eq h
  rw [sum_tsub_distrib univ hh,h,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,
    Nat.sub_mul,one_mul]

theorem complement_product (hm : 0 < m) (hn : m < n) (hb : hasMargins n B)
    (ha : A ∈ lowerMatrices m B) (i : Fin k) :
    (∏ j, (n-B i j).choose (m-(A i j).val)) ≤ n.choose m ^ (k-1) ∧
    ((∏ j, (n-B i j).choose (m-(A i j).val)) = n.choose m ^ (k-1) ↔
      ∀ j, B i j = 0 ∨ B i j = n) := by
  let a := fun j => m-(A i j).val
  let b := fun j => n-B i j-a j
  have hv (j : Fin k) : a j ≤ n-B i j := room hn.le hb ha i j
  have he (j : Fin k) : a j + b j = n-B i j := Nat.add_sub_of_le (hv j)
  have h₁ : ∑ j, a j = (k-1)*m :=
    remainder_sum (a := entries A i) (((legal_iff _).mp ha).1.1 i)
  have h₂ : ∑ j, b j = (k-1)*(n-m) := by
    unfold b
    rw [sum_tsub_distrib univ (fun j _ => hv j),h₁,remainder_sum (hb.1 i),
      Nat.mul_sub]
  have h := product_ceiling hm (Nat.sub_pos_of_lt hn) h₁ h₂
    (fun _ _ => Nat.sub_le _ _)
  simp only [he,Nat.add_sub_of_le hn.le,mem_univ,forall_const] at h
  refine ⟨h.1,h.2.trans (forall_congr' fun j => ?_)⟩
  have hle : (A i j).val ≤ B i j := ((legal_iff _).mp ha).2 i j
  have hj := bound hb i j
  have hj' := (A i j).isLt
  have hj'' := hv j
  unfold b a
  unfold a at hj''
  omega

end Margin.Tilt
