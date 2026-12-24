module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Geometry.RecordTriangles.CoprimeRatio
public import Math.Geometry.RecordTriangles.AreaKernel

/-!
# Removing common factors above split primes

Only prime factors congruent to one modulo four are removed.
The other primes do not create additional choices of orientation.
-/

@[expose] public section
namespace LatticeTriangles.Marks
open Weight Inversion
set_option autoImplicit false

def Regular (r : Frame) : Prop := ∀ a, Divides a r → splitPart (N a) = 1

variable {a b : GI} {r s : Frame} {p d : ℕ}

theorem divides_trans (h : a ∣ b) (hr : Divides b r) : Divides a r :=
  ⟨h.trans hr.1,h.trans hr.2⟩

theorem divides_self (a : GI) (r : Frame) : Divides a (scaleBy a r) :=
  divides_iff.mpr ⟨r,rfl⟩

theorem unscale_index (hd : 0 < d) (hi : index (scaleBy a r) = d) :
    0 < N a ∧ N a ∣ d ∧ index r = ↑(d / N a) ∧ 0 < d / N a := by
  have hf := divides_index (divides_self a r) hi
  have hn := Nat.pos_of_dvd_of_pos hf hd
  refine ⟨hn,hf,?_,Nat.div_pos (Nat.le_of_dvd hd hf) hn⟩
  rw [scale_index] at hi
  apply mul_left_cancel₀ (by exact_mod_cast hn.ne' : (N a:ℤ) ≠ 0)
  rw [hi,← Nat.cast_mul,Nat.mul_div_cancel' hf]

theorem common_split (hc : IsCoprime a b) (ha : 0 < N a) (he : N a = N b) :
    core (N a) = 1 := by
  by_contra hn
  obtain ⟨p,hp,h⟩ := Nat.exists_prime_and_dvd hn
  have hd := h.trans (core_dvd ha)
  have hs := primitive_norm hc hp hd (he ▸ hd)
  exact hp.coprime_iff_not_dvd.mp ((prime_away hp (N a)).1 hs) h

theorem regular_iff (hi : index r ≠ 0) :
    Regular r ↔ ∀ p : ℕ, p.Prime → p % 4 = 1 →
      ¬Divides (above p) r ∧ ¬Divides (star (above p)) r := by
  constructor
  · intro h p hp hs
    have hv (a : GI) (ha : N a = p) : ¬Divides a r := by
      intro hd
      have := h a hd
      rw [ha,(at_prime hp).1,ite_eq_left hs] at this
      exact hp.ne_one this
    exact ⟨hv _ (above_norm hp hs),hv _ ((N_star _).trans (above_norm hp hs))⟩
  · intro h a ha
    by_contra hn
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hn
    have he : 0 < N a := N_pos.mpr (fun hz => num_left_ne hi (zero_dvd_iff.mp (hz ▸ ha.1)))
    have hs : p % 4 = 1 := by
      by_contra h'
      exact hp.coprime_iff_not_dvd.mp ((prime_away hp (N a)).2 h') hd
    rcases split_factor hp hs (hd.trans (split_dvd he)) with hl|hl
    · exact (h p hp hs).1 (divides_trans hl ha)
    · exact (h p hp hs).2 (divides_trans hl ha)

theorem reduce_split (hd : 0 < d) (hi : index r = d) :
    ∃ a s, r = scaleBy a s ∧ core (N a) = 1 ∧ Regular s := by
  induction d using Nat.strong_induction_on generalizing r with
  | h d ih =>
    by_cases hr : Regular r
    · exact ⟨1,r,(scale_one _).symm,by rw [N_unit.mpr isUnit_one]; simp [core],hr⟩
    rw [regular_iff (hi ▸ (by exact_mod_cast hd.ne' : (d:ℤ) ≠ 0))] at hr
    push Not at hr
    obtain ⟨p,hp,hs,h⟩ := hr
    obtain ⟨a,ha,hc⟩ : ∃ a, N a = p ∧ Divides a r := by
      by_cases h' : Divides (above p) r
      · exact ⟨_,above_norm hp hs,h'⟩
      · exact ⟨_,(N_star _).trans (above_norm hp hs),h h'⟩
    obtain ⟨s,rfl⟩ := divides_iff.mp hc
    obtain ⟨hn,_,hi',hd'⟩ := unscale_index hd hi
    obtain ⟨b,t,rfl,hb,ht⟩ := ih _ (Nat.div_lt_self hd (ha.symm ▸ hp.one_lt)) hd' hi'
    refine ⟨a*b,t,scale_mul _ _ _,?_,ht⟩
    rw [N_mul,core_mul hn (unscale_index hd' hi').1,hb,ha,(at_prime hp).2,ite_eq_left hs,one_mul]

end LatticeTriangles.Marks
end
