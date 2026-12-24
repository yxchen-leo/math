module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Geometry.RecordTriangles.DivSigma

@[expose] public section
/-! A large prime p can be replaced by the largest smaller multiple of j.
   Constants are the three exact divisor sums, before and after. -/

namespace LatticeDivisors

theorem prime_step {p j b v : ℕ}
    (hp : p.Prime) (h : 37 ≤ p)
    (hbj : (b = 3 ∧ j = 2) ∨ (b = 2 ∧ j = 3) ∨ (b = 1 ∧ j = 6))
    (hv : 0 < v) (hc : Nat.Coprime j (b*p*v)) : Witness (b*p*v) := by
  have hbj' : b*j = 6 := by rcases hbj with h|h|h <;> simp [h.1,h.2]
  have hb : 0 < b := by omega
  have hj : 0 < j := by omega
  have hk' : j ∣ p-p%j := Nat.dvd_sub_mod p
  have h1 : p%j < j := Nat.mod_lt p hj
  have h2 : p%j ≠ 0 := by
    intro hh
    have hd : j ∣ p := Nat.dvd_of_mod_eq_zero hh
    rcases (Nat.dvd_prime hp).mp hd with hf|hf <;> omega
  set k := p-p%j
  have hks : k < p := by omega
  have hkp : 0 < k := by omega
  have hstep : p ≤ k+(j-1) := by omega
  have hcost₀ : S (b*p) = S b * (p+1) := S_prime_mul hp hb (by omega)
  refine ⟨b,p,v,j,k,rfl,hb,hp.pos,hv,hkp,hks,?_,hk',hc,?_,?_,?_⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false]
    omega
  · apply dvd_mul_of_dvd_left
    rw [← hbj']
    exact Nat.mul_dvd_mul_left b hk'
  · rw [hcost₀]
    have : 0 < S b := by
      unfold S
      rw [← ArithmeticFunction.sigma_one_apply,ArithmeticFunction.sigma_pos_iff]
      omega
    exact Nat.mul_pos this (by omega)
  · have hS : S (b*j) = 28 := by rw [hbj']; decide +kernel
    have hsq : 37*p ≤ p*p := Nat.mul_le_mul_right p h
    rw [hcost₀,hS]
    rcases hbj with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · have h1 : S 3 = 12 := by decide +kernel
      rw [h1]
      have hh := Nat.mul_le_mul (show p ≤ k+1 by omega) (show p ≤ k+1 by omega)
      nlinarith only [hh,hsq,hks,h]
    · have h1 : S 2 = 7 := by decide +kernel
      rw [h1]
      have hh := Nat.mul_le_mul (show p ≤ k+2 by omega) (show p ≤ k+2 by omega)
      nlinarith only [hh,hsq,hks,h]
    · have h1 : S 1 = 3 := by decide +kernel
      rw [h1]
      have hh := Nat.mul_le_mul (show p ≤ k+5 by omega) (show p ≤ k+5 by omega)
      nlinarith only [hh,hsq,hks,h]

end LatticeDivisors
