module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Geometry.RecordTriangles.PrimeProducts

/-!
# Detecting absence of a common Gaussian prime

The divisibility test runs over squarefree rational indices. Its supporting
divisors are exactly the divisors of the product of the forbidden primes.
-/

@[expose] public section
namespace LatticeTriangles.Marks
open Finset Weight Inversion ArithmeticFunction
open scoped Classical ArithmeticFunction.Moebius ArithmeticFunction.zeta
set_option autoImplicit false
variable {d n u v : ℕ} {r : Frame}

noncomputable def forbidden (d : ℕ) (r : Frame) (f : ℕ → GI) : Finset ℕ :=
  d.primeFactors.filter (fun p => p % 4 = 1 ∧ Divides (f p) r)

noncomputable def radical (d : ℕ) (r : Frame) (f : ℕ → GI) :=
  ∏ p ∈ forbidden d r f, p

def Avoids (r : Frame) (f : ℕ → GI) : Prop :=
  ∀ p : ℕ, p.Prime → p % 4 = 1 → ¬Divides (f p) r

variable (f : ℕ → GI)

theorem radical_dvd (d : ℕ) (r : Frame) : radical d r f ∣ d :=
  (prod_dvd_prod_of_subset _ _ id (filter_subset _ _)).trans (Nat.prod_primeFactors_dvd _)

theorem radical_factors (d : ℕ) (r : Frame) :
    (radical d r f).primeFactors = forbidden d r f :=
  Nat.primeFactors_prod fun _ h => Nat.prime_of_mem_primeFactors (mem_filter.mp h).1

theorem radical_one (hf : ∀ p : ℕ, p.Prime → p % 4 = 1 → N (f p) = p)
    (hd : 0 < d) (hr : index r = d) :
    radical d r f = 1 ↔ Avoids r f := by
  rw [radical,prod_eq_one_iff]
  constructor
  · intro h p hp hs hh
    have he := divides_index hh hr
    rw [hf p hp hs] at he
    exact hp.ne_one (h p (mem_filter.mpr ⟨hp.mem_primeFactors he hd.ne',hs,hh⟩))
  · intro h p hp
    obtain ⟨hm,hs,hh⟩ := mem_filter.mp hp
    exact (h p (Nat.prime_of_mem_primeFactors hm) hs hh).elim

theorem radical_support (hf : ∀ p : ℕ, p.Prime → p % 4 = 1 → N (f p) = p)
    (hd : 0 < d) (hu : u ∈ d.divisors) (hm : μ u ≠ 0) :
    u ∣ radical d r f ↔ core u = 1 ∧ Divides (∏ p ∈ u.primeFactors,f p) r := by
  have hn := Nat.pos_of_mem_divisors hu
  have hq := Nat.pos_of_dvd_of_pos (radical_dvd f d r) hd
  constructor
  · intro h
    have hsub := Nat.primeFactors_mono h hq.ne'
    rw [radical_factors] at hsub
    have hg : Good u := fun _ hp => (mem_filter.mp (hsub hp)).2.1
    exact ⟨(good_iff hn).mp hg,(product_divides hg f hf).mpr
      (fun _ hp => (mem_filter.mp (hsub hp)).2.2)⟩
  · rintro ⟨hc,h⟩
    have hg := (good_iff hn).mpr hc
    have hsub : u.primeFactors ⊆ forbidden d r f := by
      intro p hp
      exact mem_filter.mpr ⟨Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hu) hd.ne' hp,
        hg p hp,(product_divides hg f hf).mp h p hp⟩
    have he := Nat.prod_primeFactors_of_squarefree (moebius_ne_zero_iff_squarefree.mp hm)
    exact he ▸ (show ∏ p ∈ u.primeFactors, p ∣ radical d r f from
      prod_dvd_prod_of_subset _ _ id hsub)

theorem moebius_total (n : ℕ) :
    ∑ u ∈ n.divisors, (μ u:ℝ) = if n = 1 then 1 else 0 := by
  have h := congrArg (fun F : ArithmeticFunction ℝ => F n)
    (coe_moebius_mul_coe_zeta (R := ℝ))
  change (↑μ * ↑ζ : ArithmeticFunction ℝ) n = (1 : ArithmeticFunction ℝ) n at h
  rw [coe_mul_zeta_apply,ArithmeticFunction.one_apply] at h
  simpa using h

noncomputable def summand (f : ℕ → GI) (r : Frame) (u : ℕ) : ℝ :=
  if Divides (∏ p ∈ u.primeFactors, f p) r then signed u else 0

theorem radical_sum (hf : ∀ p : ℕ, p.Prime → p % 4 = 1 → N (f p) = p)
    (hd : 0 < d) (hr : index r = d) :
    ∑ u ∈ d.divisors, summand f r u = if Avoids r f then 1 else 0 := by
  have h₁ (u : ℕ) (hu : u ∈ d.divisors) :
      summand f r u = if u ∣ radical d r f then (μ u:ℝ) else 0 := by
    rw [summand,signed_apply]
    by_cases hm : μ u = 0
    · simp [hm]
    simp only [radical_support f hf hd hu hm]
    by_cases hc : core u = 1 <;> simp [hc]
  rw [sum_congr rfl h₁,← sum_filter]
  have he : d.divisors.filter (fun u => u ∣ radical d r f) = (radical d r f).divisors := by
    have hq := radical_dvd f d r
    ext u
    rw [mem_filter,Nat.mem_divisors,Nat.mem_divisors]
    exact ⟨fun h => ⟨h.2,(Nat.pos_of_dvd_of_pos hq hd).ne'⟩,
      fun h => ⟨⟨h.1.trans hq,hd.ne'⟩,h.1⟩⟩
  simp only [he,moebius_total,radical_one f hf hd hr]

noncomputable def upperTerm := summand above
noncomputable def lowerTerm := summand (fun p => star (above p))

theorem absence_product (hd : 0 < d) (hr : index r = d) :
    (∑ u ∈ d.divisors, upperTerm r u) * (∑ v ∈ d.divisors, lowerTerm r v) =
      if Regular r then 1 else 0 := by
  have he : Regular r ↔ Avoids r above ∧ Avoids r (fun p => star (above p)) := by
    rw [regular_iff (by rw [hr]; omega),Avoids,Avoids]
    exact ⟨fun h => ⟨fun p hp hs => (h p hp hs).1,fun p hp hs => (h p hp hs).2⟩,
      fun h p hp hs => ⟨h.1 p hp hs,h.2 p hp hs⟩⟩
  rw [upperTerm,lowerTerm,radical_sum _ (fun _ => above_norm) hd hr,
    radical_sum _ (fun _ hp hs => (N_star _).trans (above_norm hp hs)) hd hr]
  by_cases ha : Avoids r above <;> simp [he,ha]

end LatticeTriangles.Marks
end
