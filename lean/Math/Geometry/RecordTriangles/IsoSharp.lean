module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Geometry.RecordTriangles.IsoProduct

/-!
# Sharp divisor bounds and the correction to the oriented count
-/

@[expose] public section
namespace LatticeTriangles
open OMA.S_oeis_a372916 Finset

set_option autoImplicit false

variable {n : ℕ}

/-- Squares of divisors always give allowable norm divisors. -/
theorem divisor_lower (hn : 0 < n) : n.divisors.card ≤ (isosceles n).card + 1 := by
  rw [iso_count hn]
  have h : n.divisors.image (fun k => k^2) ⊆ normDivisors n := by
    intro i hi
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hi
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr
      ⟨pow_dvd_pow_of_dvd (Nat.mem_divisors.mp hk).1 2,by positivity⟩,k,0,by simp⟩
  have hi : Function.Injective (fun k : ℕ => k^2) :=
    fun _ _ h => (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp h
  simpa only [card_image_of_injective _ hi] using card_le_card h

/-- Characterization of all equality cases in the sharper upper bound. -/
theorem divisor_equality (hn : 0 < n) :
    (isosceles n).card + 1 = (n^2).divisors.card ↔
      ∀ p ∈ n.primeFactors, p%4 ≠ 3 := by
  rw [iso_count hn]
  constructor
  · intro he p hp heq
    have h : normDivisors n = (n^2).divisors :=
      eq_of_subset_of_card_le (filter_subset _ _) he.ge
    have hp' := Nat.prime_of_mem_primeFactors hp
    have hpd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
    have hp2 : p ∈ normDivisors n := by
      rw [h]
      exact Nat.mem_divisors.mpr ⟨dvd_pow hpd (by decide : 2 ≠ 0),by positivity⟩
    have hv := Nat.eq_sq_add_sq_iff.mp (mem_filter.mp hp2).2 p
      (Nat.mem_primeFactors.mpr ⟨hp',dvd_refl _,hp'.ne_zero⟩) heq
    let _ : Fact p.Prime := ⟨hp'⟩
    rw [padicValNat_self] at hv
    simp at hv
  · intro h
    apply congrArg Finset.card
    apply filter_true_of_mem
    intro i hi
    rw [Nat.eq_sq_add_sq_iff]
    intro p hp he
    have hp' := Nat.primeFactors_mono (Nat.mem_divisors.mp hi).1
      (by positivity : n^2 ≠ 0) hp
    rw [Nat.primeFactors_pow n (by decide : 2 ≠ 0)] at hp'
    exact (h p hp' he).elim

/-- Give one orientation to an isosceles signature and two to a scalene one. -/
def oriented (n : ℕ) : ℕ :=
  (classes n).card + ((classes n).filter fun l => l.Nodup).card

theorem grid_card (n : ℕ) : (classes n).card = triangleCount n := by
  unfold classes triangleCount
  apply congrArg Finset.card
  apply Finset.ext
  intro l
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]

theorem exact_orientation (n : ℕ) :
    oriented n + (isosceles n).card = 2*triangleCount n := by
  rw [← grid_card n]
  unfold oriented
  unfold isosceles
  rw [add_assoc,card_filter_add_card_filter_not,two_mul]

theorem count_with_product (hn : 0 < n) :
    2*triangleCount n + 1 = oriented n +
      ∏ p ∈ n.primeFactors, normFactor p (n.factorization p) := by
  rw [← exact_orientation n,add_assoc,iso_product hn]

end LatticeTriangles
