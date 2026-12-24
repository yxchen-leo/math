module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Logic.PowersOfTwo.BinaryCriterion
public import Mathlib.Data.Nat.BitIndices
public import Mathlib.Combinatorics.Colex

/-!
# Uniqueness of finite binary sums with integer exponents

Multiplication by a sufficiently large power of two reduces a pair
of finite Laurent sums to ordinary binary expansions.
-/

@[expose] public section
noncomputable section
namespace MonoidTrace
open FirstOrder FirstOrder.Language OMA.S_mo_484017
set_option autoImplicit false

variable {ι κ : Type} {D : Submonoid ℂ}

namespace Binary

lemma shift (s : Finset ℤ) : ∃ k : ℤ, ∀ i ∈ s, 0 ≤ i + k := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | insert i s _ ih =>
    obtain ⟨k,hk⟩ := ih
    refine ⟨max (-i) k,?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|h
    · omega
    · have := hk j h
      omega

def liftIndex (k i : ℤ) : ℕ := (i+k).toNat

lemma lift_inj {s : Finset ℤ} {k : ℤ} (h : ∀ i ∈ s, 0 ≤ i + k) :
    Set.InjOn (liftIndex k) (s : Set ℤ) := by
  intro i hi j hj e
  have := h i hi
  have := h j hj
  unfold liftIndex at e
  omega

lemma lifted_value (s : Finset ℤ) (k : ℤ) (h : ∀ i ∈ s, 0 ≤ i + k) :
    (∑ i ∈ s, (2:ℚ)^i) * 2^k = ((∑ n ∈ s.image (liftIndex k), (2:ℕ)^n : ℕ) : ℚ) := by
  rw [Finset.sum_mul,Finset.sum_image (lift_inj h),Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← zpow_add₀ (by norm_num : (2:ℚ) ≠ 0),Nat.cast_pow, Nat.cast_ofNat,← zpow_natCast]
  rw [liftIndex,Int.toNat_of_nonneg (h i hi)]

lemma unique_binary (s t : Finset ℤ) (e : (∑ i ∈ s, (2:ℚ)^i) = ∑ i ∈ t, (2:ℚ)^i) :
    s = t := by
  obtain ⟨k,h⟩ := shift (s ∪ t)
  have a := lifted_value s k (fun i hi => h i (Finset.mem_union_left _ hi))
  have b := lifted_value t k (fun i hi => h i (Finset.mem_union_right _ hi))
  rw [e,b] at a
  have q := Nat.cast_injective (R:=ℚ) a
  have d := congrArg (fun n : ℕ => n.bitIndices.toFinset) q
  simp only [Finset.toFinset_bitIndices_sum_two_pow] at d
  ext i
  constructor
  · intro hi
    obtain ⟨j,hj,u⟩ := Finset.mem_image.mp (d.symm ▸ Finset.mem_image_of_mem (liftIndex k) hi :
        liftIndex k i ∈ t.image (liftIndex k))
    rwa [← lift_inj h (Finset.mem_union_right _ hj) (Finset.mem_union_left _ hi) u]
  · intro hi
    obtain ⟨j,hj,u⟩ := Finset.mem_image.mp (d ▸ Finset.mem_image_of_mem (liftIndex k) hi :
        liftIndex k i ∈ s.image (liftIndex k))
    rwa [← lift_inj h (Finset.mem_union_left _ hj) (Finset.mem_union_right _ hi) u]

end Binary

end MonoidTrace
end
