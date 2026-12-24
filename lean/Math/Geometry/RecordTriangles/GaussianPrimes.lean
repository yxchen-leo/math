module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Geometry.RecordTriangles.GaussianFrame
public import Mathlib.NumberTheory.SumTwoSquares

/-!
# Prime divisors of a Gaussian norm

A rational prime congruent to three modulo four remains prime.
For the prime two we use the common factor 1+i. At a split prime
we choose one of the two conjugate factors and retain the other.
-/

@[expose] public section
namespace LatticeTriangles.Marks
set_option autoImplicit false
variable {p : ℕ} {a b : GI}

theorem N_dvd (h : a ∣ b) : N a ∣ N b := by
  obtain ⟨k,rfl⟩ := h
  rw [N_mul]
  exact dvd_mul_right _ _

theorem prime_of_N (hp : (N a).Prime) : Prime a := by
  rw [← irreducible_iff_prime,irreducible_iff]
  refine ⟨mt N_unit.mpr hp.ne_one,?_⟩
  intro x y he
  rw [← N_unit,← N_unit]
  have he' : N x * N y = N a := (N_mul x y).symm.trans (congrArg N he.symm)
  have h := (Nat.dvd_prime hp).mp (show N x ∣ N a from ⟨N y,he'.symm⟩)
  rcases h with h|h
  · exact Or.inl h
  · rw [h] at he'
    exact Or.inr (Nat.eq_of_mul_eq_mul_left hp.pos (he'.trans (mul_one _).symm))

theorem star_dvd (h : a ∣ b) : star a ∣ star b := by
  obtain ⟨k,rfl⟩ := h
  rw [star_mul]
  exact dvd_mul_left _ _

theorem factor_norm (ha : Prime a) (h : a ∣ (N b:GI)) : a ∣ b ∨ star a ∣ b := by
  rw [N_val] at h
  rcases ha.dvd_or_dvd h with h|h
  · exact Or.inl h
  · exact Or.inr (by simpa using star_dvd h)

theorem rational_dvd {m : ℕ} (h : p ∣ m) : (p:GI) ∣ (m:GI) := by
  obtain ⟨k,rfl⟩ := h
  rw [Nat.cast_mul]
  exact dvd_mul_right _ _

def ramified : GI := ⟨1,1⟩

theorem ramified_norm : N ramified = 2 := by decide

theorem even_factor (h : 2 ∣ N a) : ramified ∣ a := by
  have h₂ : ramified ∣ (↑(2:ℕ):GI) := by
    rw [← ramified_norm,N_val]
    exact dvd_mul_right _ _
  have hp := prime_of_N (show (N ramified).Prime by rw [ramified_norm]; exact Nat.prime_two)
  rcases factor_norm hp (h₂.trans (rational_dvd h)) with ha|ha
  · exact ha
  · exact dvd_trans (show ramified ∣ star ramified from ⟨(⟨0,-1⟩ : GI),by decide⟩) ha

theorem inert_factor (hp : p.Prime) (h₃ : p % 4 = 3) (h : p ∣ N a) : (p:GI) ∣ a := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hpi := GaussianInt.prime_of_nat_prime_of_mod_four_eq_three p h₃
  rcases factor_norm hpi (rational_dvd h) with ha|ha
  · exact ha
  · simpa using ha

theorem inert_or_two (hp : p.Prime) (hs : p % 4 ≠ 1) : p = 2 ∨ p % 4 = 3 := by
  rcases hp.eq_two_or_odd with h|h
  · exact Or.inl h
  · omega

theorem primitive_norm (hc : IsCoprime a b) (hp : p.Prime)
    (ha : p ∣ N a) (hb : p ∣ N b) : p % 4 = 1 := by
  by_contra hs
  rcases inert_or_two hp hs with h|h
  · subst p
    have he := N_unit.mpr (hc.isUnit_of_dvd' (even_factor ha) (even_factor hb))
    rw [ramified_norm] at he
    omega
  · let _ : Fact p.Prime := ⟨hp⟩
    exact (GaussianInt.prime_of_nat_prime_of_mod_four_eq_three p h).not_isUnit
      (hc.isUnit_of_dvd' (inert_factor hp h ha) (inert_factor hp h hb))

theorem split_prime_exists (hp : p.Prime) (hs : p % 4 = 1) : ∃ a : GI, N a = p := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨x,y,he⟩ := Nat.Prime.sq_add_sq (show p % 4 ≠ 3 by omega)
  exact ⟨num (x,y),by rw [N_len]; simpa [len] using he⟩

noncomputable def above (p : ℕ) : GI := by
  classical
  exact if h : ∃ a : GI, N a = p then Classical.choose h else 1

theorem above_norm (hp : p.Prime) (hs : p % 4 = 1) : N (above p) = p := by
  have he := split_prime_exists hp hs
  rw [above,dite_eq_left he]
  exact Classical.choose_spec he

theorem split_factor (hp : p.Prime) (hs : p % 4 = 1) (h : p ∣ N b) :
    above p ∣ b ∨ star (above p) ∣ b := by
  have he := above_norm hp hs
  have h₁ : above p ∣ (p:GI) := by
    conv => rhs; rw [← he,N_val]
    exact dvd_mul_right _ _
  exact factor_norm (prime_of_N (he.symm ▸ hp)) (h₁.trans (rational_dvd h))

end LatticeTriangles.Marks
end
