module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Logic.PowersOfTwo.SignedRelations

/-!
# The arithmetic input for a monoid

The Mann property is stated for the fraction group with arbitrary nonzero
complex coefficients. The point of this file is the reduction from a
minimal signed zero sum to one of those equations.
-/

@[expose] public section
noncomputable section
namespace MonoidTrace
open FirstOrder FirstOrder.Language OMA.S_mo_484017
set_option autoImplicit false

variable {ι κ : Type} {D : Submonoid ℂ}

def sign (c : ι → Bool) (i : ι) : ℂ := if c i then 1 else -1

lemma sign_ne (c : ι → Bool) (i : ι) : sign c i ≠ 0 := by
  unfold sign
  split <;> simp

def ratioVector (v : ι → D) (j : ι) (i : ι) : ℂ := (v i:ℂ) / (v j:ℂ)

def coeff (c : ι → Bool) (j i : ι) : ℂ := sign c i / (-sign c j)

lemma scaled_sum (v : ι → D) (c : ι → Bool) (j : ι) (t : Finset ι) :
    (∑ i ∈ t, coeff c j i * ratioVector v j i) =
      balance t c v / (-sign c j * (v j:ℂ)) := by
  rw [balance,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [coeff,ratioVector,div_mul_div_comm]
  simp only [sign,ite_mul,one_mul,neg_one_mul]

lemma minimal.unit_equation [DecidableEq ι] (hz : (0:ℂ) ∉ D) {s : Finset ι} {c : ι → Bool}
    {v : ι → D} (h : minimal s c v) (j : ↥s) :
    nondegenerate D (s.erase j.val) (coeff c j.val) (ratioVector v j.val) := by
  have hn := mul_ne_zero (neg_ne_zero.mpr (sign_ne c j.val)) (val_ne hz (v j.val))
  refine ⟨fun i _ => ⟨v i,v j,rfl⟩,?_,?_⟩
  · rw [scaled_sum,div_eq_iff hn,one_mul]
    have r := Finset.sum_erase_add s (fun i => if c i then (v i:ℂ) else -(v i:ℂ)) j.property
    change balance _ c v + _ = balance s c v at r
    rw [h.1] at r
    rw [eq_neg_of_add_eq_zero_left r,neg_mul,sign]
    simp only [ite_mul,one_mul,neg_one_mul]
  · intro t ht he
    rw [scaled_sum]
    exact div_ne_zero (h.2 t (lt_of_le_of_lt ht (Finset.erase_ssubset j.property)) he) hn

theorem Mann.finite_ratios (h : Mann D) (hz : (0:ℂ) ∉ D) : FiniteRatios D := by
  classical
  intro ι _ s c j
  let f := fun y : ↥(s.erase j.val) → ℂ => fun i : ↥s =>
    if hi : i.val = j.val then (1:ℂ) else y ⟨i.val,Finset.mem_erase.mpr ⟨hi,i.property⟩⟩
  have ht : ∀ i ∈ s.erase j.val, coeff c j.val i ≠ 0 :=
    fun i _ => div_ne_zero (sign_ne c i) (neg_ne_zero.mpr (sign_ne c _))
  apply ((h ι (s.erase j.val) (coeff c j.val) ht).image f).subset
  rintro _ ⟨v,rfl⟩
  refine ⟨fun i => ratioVector v.val j.val i,
    ⟨⟨_,v.property.unit_equation hz j⟩,rfl⟩,?_⟩
  funext i
  unfold f
  split
  · rename_i hi
    change 1 = (v.val i:ℂ) / (v.val j:ℂ)
    rw [hi,div_self (val_ne hz _)]
  · rfl

end MonoidTrace
end
