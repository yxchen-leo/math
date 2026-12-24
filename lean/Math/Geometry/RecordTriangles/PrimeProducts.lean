module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Geometry.RecordTriangles.RotationCount

/-!
# Squarefree Gaussian products for the two inclusion-exclusion sums

The two factors may contain the same rational prime. Their Gaussian
prime factors are nevertheless coprime, including in that case.
-/

@[expose] public section
namespace LatticeTriangles.Marks
open Finset Weight Inversion ArithmeticFunction
open scoped Classical ArithmeticFunction.Moebius
set_option autoImplicit false

noncomputable def upper (n : ℕ) : GI := ∏ p ∈ n.primeFactors, above p
noncomputable def lower (n : ℕ) : GI := ∏ p ∈ n.primeFactors, star (above p)
noncomputable def twist (u v : ℕ) : GI := upper u * lower v

def Good (n : ℕ) : Prop := ∀ p ∈ n.primeFactors, p % 4 = 1

variable {u v p q : ℕ} {a b : GI} {r : Frame}

theorem good_iff (hu : 0 < u) : Good u ↔ core u = 1 := by
  constructor
  · intro h
    unfold core Finsupp.prod
    apply prod_eq_one
    intro p hp
    simp only [ite_eq_left (h p hp),one_pow]
  · intro h p hp
    have he := (split_unit hu).mp h
    have hh := Nat.mem_primeFactors.mp hp
    by_contra hs
    exact hh.1.coprime_iff_not_dvd.mp ((prime_away hh.1 u).2 hs) (by rw [he]; exact hh.2.1)

theorem signed_support (h : signed u ≠ 0) : Good u ∧ Squarefree u := by
  have hu : 0 < u := Nat.pos_of_ne_zero (by rintro rfl; simp at h)
  rw [signed_apply] at h
  split at h
  next e =>
    exact ⟨(good_iff hu).mpr e,moebius_ne_zero_iff_squarefree.mp (by exact_mod_cast h)⟩
  next => contradiction

theorem prime_separation (hp : p.Prime) (hq : q.Prime)
    (ha : N a = p) (hb : N b = q) (h : p ≠ q) : IsCoprime a b := by
  apply (prime_of_N (ha.symm ▸ hp)).coprime_iff_not_dvd.mpr
  intro he
  have hd := N_dvd he
  rw [ha,hb] at hd
  exact h (((Nat.dvd_prime hq).mp hd).resolve_left hp.ne_one)

theorem norm_product (S : Finset ℕ) (f : ℕ → GI) :
    N (∏ i ∈ S, f i) = ∏ i ∈ S, N (f i) := by
  induction S using Finset.induction_on with
  | empty => simp only [prod_empty,N_unit.mpr isUnit_one]
  | @insert a S h ih => rw [prod_insert h,prod_insert h,N_mul,ih]

theorem norm_lift (h : signed u ≠ 0) (f : ℕ → GI)
    (hf : ∀ p : ℕ, p.Prime → p % 4 = 1 → N (f p) = p) :
    N (∏ p ∈ u.primeFactors, f p) = u := by
  obtain ⟨hg,hs⟩ := signed_support h
  rw [norm_product]
  refine Eq.trans ?_ (Nat.prod_primeFactors_of_squarefree hs)
  exact prod_congr rfl fun p hp => hf p (Nat.prime_of_mem_primeFactors hp) (hg p hp)

theorem twist_norm (hu : signed u ≠ 0) (hv : signed v ≠ 0) : N (twist u v) = u*v := by
  rw [twist,N_mul,upper,lower,norm_lift hu above (fun _ => above_norm),norm_lift hv]
  intro p hp hs
  rw [N_star,above_norm hp hs]

theorem coprime_twists (hu : Good u) (hv : Good v) : IsCoprime (upper u) (lower v) := by
  apply IsCoprime.prod_left
  intro p hp
  apply IsCoprime.prod_right
  intro q hq
  have h₁ := Nat.prime_of_mem_primeFactors hp
  have h₂ := Nat.prime_of_mem_primeFactors hq
  have he := above_norm h₁ (hu p hp)
  by_cases h : p = q
  · subst q
    exact coprime_conjugate h₁ (hu p hp) he
  · exact prime_separation h₁ h₂ he ((N_star _).trans (above_norm h₂ (hv q hq))) h

theorem product_divides (hu : Good u) (f : ℕ → GI)
    (hf : ∀ p : ℕ, p.Prime → p % 4 = 1 → N (f p) = p) :
    Divides (∏ p ∈ u.primeFactors,f p) r ↔ ∀ p ∈ u.primeFactors, Divides (f p) r := by
  refine ⟨fun h p hp => divides_trans (dvd_prod_of_mem f hp) h,?_⟩
  intro h
  have hc : (↑u.primeFactors : Set ℕ).Pairwise (Function.onFun IsCoprime f) := by
    intro p hp q hq hne
    have h₁ := Nat.prime_of_mem_primeFactors hp
    have h₂ := Nat.prime_of_mem_primeFactors hq
    exact prime_separation h₁ h₂ (hf p h₁ (hu p hp)) (hf q h₂ (hu q hq)) hne
  exact ⟨prod_dvd_of_coprime hc fun p hp => (h p hp).1,
    prod_dvd_of_coprime hc fun p hp => (h p hp).2⟩

theorem twist_divides (hu : Good u) (hv : Good v) :
    Divides (twist u v) r ↔ Divides (upper u) r ∧ Divides (lower v) r := by
  have hc := coprime_twists hu hv
  exact ⟨fun h => ⟨divides_trans (dvd_mul_right _ _) h,divides_trans (dvd_mul_left _ _) h⟩,
    fun ⟨h,h'⟩ => ⟨hc.mul_dvd h.1 h'.1,hc.mul_dvd h.2 h'.2⟩⟩

end LatticeTriangles.Marks
end
