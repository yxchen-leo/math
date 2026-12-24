module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Geometry.RecordTriangles.FactorLists

/-!
# Controlling all remaining prime factors at once

If v is below the (r+1)-st power of k and has no prime factor below k,
there are at most r prime factors with multiplicity. The divisor sum
and the number of divisors have separate bounds.
-/

@[expose] public section
namespace LatticeTriangles.Sieve
open Finset LatticeDivisors
set_option autoImplicit false
variable {v r k p b a s c e : ℕ}

def Rough (k v : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ v → k ≤ p

theorem rough_one (h : Rough k v) (hp : 0 < v) (hv : v < k) : v = 1 := by
  by_contra hn
  have hl := h _ (Nat.minFac_prime hn) (Nat.minFac_dvd v)
  exact (not_le_of_gt hv) (hl.trans (Nat.le_of_dvd hp (Nat.minFac_dvd v)))

theorem rough_bounds (_hk : 1 < k) (hv : 0 < v) (h : Rough k v) (hr : v < k^(r+1)) :
    mass v * k^r ≤ v*(k+1)^r ∧ v.divisors.card ≤ 2^r := by
  induction r generalizing v with
  | zero =>
    rw [zero_add,pow_one] at hr
    rw [rough_one h hv hr]
    simp [mass]
  | succ r ih =>
    by_cases ht : v = 1
    · subst v
      simp only [mass,Nat.divisors_one,sum_singleton,one_mul,card_singleton]
      exact ⟨Nat.pow_le_pow_left (Nat.le_succ k) _,Nat.one_le_pow _ _ (by decide)⟩
    let p := v.minFac
    have hp : p.Prime := Nat.minFac_prime ht
    have hd : p ∣ v := Nat.minFac_dvd _
    have hkp := h _ hp hd
    obtain ⟨w,hw⟩ := hd
    have hw' : 0 < w := Nat.pos_of_mul_pos_left (by rw [← hw];exact hv : 0 < p*w)
    have hs : Rough k w := fun q hq hdiv => h q hq (hdiv.trans ⟨p,by rw [hw,mul_comm]⟩)
    have hl : w < k^(r+1) := by
      apply lt_of_mul_lt_mul_left _ (Nat.zero_le k)
      rw [pow_succ' k (r+1),hw] at hr
      exact lt_of_le_of_lt (Nat.mul_le_mul_right w hkp) hr
    obtain ⟨h₁,h₂⟩ := ih hw' hs hl
    rw [hw]
    constructor
    · calc
        _ ≤ (mass p * mass w)*k^(r+1) := Nat.mul_le_mul_right _ (mass_mul_le hp.pos hw')
        _ = ((p+1)*k)*(mass w*k^r) := by rw [mass_prime hp,pow_succ];ring
        _ ≤ (p*(k+1))*(w*(k+1)^r) := Nat.mul_le_mul (by nlinarith) h₁
        _ = _ := by rw [pow_succ];ring
    · rw [pow_succ']
      exact (count_mul_le hp.pos hw').trans (by rw [count_prime hp];exact Nat.mul_le_mul_left _ h₂)

theorem power_mass (hp : p.Prime) (e : ℕ) :
    mass (p^e) = geometric p e ∧ (p^e).divisors.card = e+1 := by
  constructor
  · rw [mass,Nat.sum_divisors_prime_pow hp,geometric_eq]
  · rw [Nat.divisors_prime_pow hp,card_map,card_range]

/-- At the current prime the exponent is left open until its last division. -/
def Prefix (b p e s c : ℕ) : Prop :=
  ∃ a, 0 < a ∧ 2*b = a*p^e ∧ mass a ≤ s ∧ a.divisors.card ≤ c ∧
    (e = 0 ∨ p.Prime)

theorem prefix_start : Prefix 1 2 1 1 1 := by
  exact ⟨1,by decide,by decide,by simp [mass],by simp,Or.inr Nat.prime_two⟩

theorem prefix_take (hf : Prefix b p e s c) (hp : p.Prime) :
    Prefix (b*p) p (e+1) s c := by
  obtain ⟨a,ha,he,hm,hc,_⟩ := hf
  exact ⟨a,ha,by rw [← mul_assoc,he,pow_succ,mul_assoc],hm,hc,Or.inr hp⟩

theorem prefix_bounds (hf : Prefix b p e s c) :
    mass (2*b) ≤ s * geometric p e ∧ (2*b).divisors.card ≤ c*(e+1) := by
  obtain ⟨a,ha,he,hm,hc,hp⟩ := hf
  rw [he]
  rcases hp with rfl|hp
  · simpa [geometric] using And.intro hm hc
  obtain ⟨hs,ht⟩ := power_mass hp e
  exact ⟨(mass_mul_le ha (pow_pos hp.pos e)).trans (Nat.mul_le_mul hm hs.le),
    (count_mul_le ha (pow_pos hp.pos e)).trans (Nat.mul_le_mul hc ht.le)⟩

theorem prefix_next (hb : 0 < b) (hf : Prefix b p e s c) :
    Prefix b (p+1) 0 (s*geometric p e) (c*(e+1)) := by
  have h := prefix_bounds hf
  exact ⟨_,by exact mul_pos (by decide : 0 < 2) hb,by simp,h.1,h.2,Or.inl rfl⟩

end LatticeTriangles.Sieve
end
