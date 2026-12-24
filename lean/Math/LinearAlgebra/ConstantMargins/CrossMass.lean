module

public import Math.LinearAlgebra.ConstantMargins.CrossPairs

/-!
# Exact factorization on the double cover

We multiply each local ratio by C = choose(n,m). This makes a zero
entry with zero split contribute one, so that no factors from empty
blocks appear in the product. The reference value for a table of
order k becomes C^(2k).
-/

@[expose] public section
noncomputable section
namespace Margin.Cross
open Finset
set_option autoImplicit false

variable {k m n : ℕ}
variable {B : Fin k → Fin k → ℕ}


def localMass (m n b a : ℕ) : ℚ :=
  (n.choose m : ℚ) * ((b.choose a : ℚ) / ((n-b).choose (m-a) : ℚ))

def mass (n : ℕ) (B : Table k) (A : Box k m) : ℚ :=
  ∏ i, ∏ j, localMass m n (B i j) (A i j).val

def W (m n : ℕ) (B : Table k) : ℚ := ∑ A ∈ lowerMatrices m B, mass n B A

def reference (k m n : ℕ) : ℚ := (n.choose m : ℚ) ^ (2*k)

theorem blank (hm : m ≤ n) : localMass m n 0 0 = 1 := by
  have h : 0 < (n.choose m : ℚ) := Nat.cast_pos.mpr (Nat.choose_pos hm)
  simp [localMass,h.ne']

theorem mass_eq (n : ℕ) (B : Table k) (A : Box k m) :
    mass n B A = (n.choose m : ℚ)^(k*k) * weight m n B A := by
  simp only [mass,localMass,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,
    pow_mul,weight]

theorem W_eq (m n : ℕ) (B : Table k) :
    W m n B = (n.choose m : ℚ)^(k*k) * total m n B := by
  simp only [W,total,mass_eq,mul_sum]

theorem mass_pos {A : Box k m} (hm : m ≤ n) (hb : hasMargins n B)
    (ha : A ∈ lowerMatrices m B) : 0 < mass n B A := by
  have h : 0 < (n.choose m : ℚ) := Nat.cast_pos.mpr (Nat.choose_pos hm)
  have ht := ((legal_iff _).mp ha).2
  exact prod_pos fun i _ => prod_pos fun j _ => mul_pos h
    (div_pos (Nat.cast_pos.mpr (Nat.choose_pos (ht i j)))
      (Nat.cast_pos.mpr (positiveDenom hm hb ha i j)))

theorem W_nonneg (hm : m ≤ n) (hb : hasMargins n B) : 0 ≤ W m n B :=
  sum_nonneg fun _ ha => (mass_pos hm hb ha).le

theorem single_column (hm : m ≤ n) (e : Cell k) (B : Table k)
    (A : Bool → Box k m) (a : Bool) (i j : Fin k) :
    (∏ b : Bool, localMass m n (lift e B (label k (a,i)) (label k (b,j)))
      (stitch e A (label k (a,i)) (label k (b,j))).val) =
      localMass m n (B i j) (A a i j).val := by
  rw [prod_eq_single (wire e a i j)]
  · simp only [lift,stitch_at,ite_true]
  · intro b _ h
    simp only [lift,stitch_at,ite_eq_right h,Fin.val_zero,blank hm]
  · exact fun h => False.elim (h (mem_univ _))

theorem mass_join (hm : m ≤ n) (e : Cell k) (B : Table k)
    (p : Box k m × Box k m) :
    mass n (lift e B) (stitch e (sheets p)) = mass n B p.1 * mass n B p.2 := by
  have h (a : Bool) (i : Fin k) :
      (∏ v, localMass m n (lift e B (label k (a,i)) v)
        (stitch e (sheets p) (label k (a,i)) v).val) =
        ∏ j, localMass m n (B i j) (sheets p a i j).val := by
    rw [prod_labels,prod_comm]
    exact prod_congr rfl fun j _ => single_column hm e B (sheets p) a i j
  unfold mass
  rw [prod_labels]
  simp only [h,Fintype.prod_bool]
  exact mul_comm _ _

/-- The mass after switching one entry is the sum over pairs agreeing there. -/
theorem crossed_sum (hm : m ≤ n) (e : Cell k) (B : Table k) :
    W m n (lift e B) = ∑ p ∈ pairs m B e, mass n B p.1 * mass n B p.2 := by
  symm
  exact sum_bij (fun p _ => stitch e (sheets p)) (fun p hp => (paired p).mp hp)
    (fun _ _ _ _ h => stitch_inj e h) (fun _ h => by
      obtain ⟨p,hp,he⟩ := stitch_onto h
      exact ⟨p,hp,he⟩)
    (fun p _ => (mass_join hm e B p).symm)

theorem W_square (m n : ℕ) (B : Table k) :
    W m n B ^ 2 =
      ∑ p ∈ (lowerMatrices m B) ×ˢ (lowerMatrices m B), mass n B p.1 * mass n B p.2 := by
  rw [W,sq,sum_mul_sum,sum_product]

end Margin.Cross
