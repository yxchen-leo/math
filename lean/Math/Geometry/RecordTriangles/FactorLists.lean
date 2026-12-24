module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Geometry.RecordTriangles.SieveDivisors
public import Math.Geometry.RecordTriangles.DivSigma

/-!
# Evaluating a divisor sum from a checked factorization

Trial division only proposes a short list. Acceptance checks the product,
the primality of each base and the coprimality with the remaining product.
In particular an exhausted search cannot justify a missing divisor.
-/

@[expose] public section
namespace LatticeTriangles.Sieve
open Finset LatticeDivisors OMA.R_oeis_a372916_R1_H2_R1
set_option autoImplicit false

def attachPrime (p : ℕ) : Factors → Factors
  | [] => [(p,1)]
  | (q,e)::xs => if p = q then (p,e+1)::xs else (p,1)::(q,e)::xs

def propose : ℕ → ℕ → ℕ → Factors
  | 0, _, _ => []
  | fuel+1, p, n =>
    if n ≤ 1 then []
    else if n < p*p then [(n,1)]
    else if n%p = 0 then attachPrime p (propose fuel p (n/p))
    else propose fuel (p+1) n

def factors (n : ℕ) := propose 96 2 n

def certified (n : ℕ) (xs : Factors) := valid xs && decide (product xs = n)

def blocks : Factors → List ℕ
  | [] => [1]
  | (p,e)::xs =>
      let a := (List.range (e+1)).map fun i => p^i
      (a ×ˢ blocks xs).map timesPair

def noSplits (xs : Factors) := xs.all (fun x => decide (x.1%4 ≠ 1))

variable {p n : ℕ} {xs : Factors}

theorem product_pos (hv : valid xs = true) : 0 < product xs := by
  induction xs with
  | nil => exact Nat.one_pos
  | cons z xs ih =>
    obtain ⟨p,e⟩ := z
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at hv
    exact mul_pos (pow_pos hv.1.1.pos e) (ih hv.2)

theorem powers (hp : p.Prime) (e : ℕ) :
    ((List.range (e+1)).map (fun i => p^i)).toFinset = (p^e).divisors := by
  ext d
  simp only [List.mem_toFinset,List.mem_map,List.mem_range,Nat.lt_succ_iff,
    Nat.mem_divisors_prime_pow hp]
  exact exists_congr fun _ => and_congr_right fun _ => eq_comm

theorem products (a b : List ℕ) :
    ((a ×ˢ b).map timesPair).toFinset = (a.toFinset ×ˢ b.toFinset).image timesPair := by
  ext d
  simp only [List.mem_toFinset,List.mem_map,mem_image,Prod.exists,List.mem_product,mem_product]

theorem blocks_correct (hv : valid xs = true) :
    (blocks xs).toFinset = (product xs).divisors ∧
      (blocks xs).length = (product xs).divisors.card := by
  induction xs with
  | nil => simp [blocks,product]
  | cons z xs ih =>
    obtain ⟨p,e⟩ := z
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at hv
    obtain ⟨hs,hc⟩ := ih hv.2
    have hp := hv.1.1
    constructor
    · simp only [blocks,products,powers hp,hs,product,
        all_products (pow_pos hp.pos e) (product_pos hv.2)]
    · simp only [blocks,List.length_map,List.length_product,List.length_range,hc,product,
        (hv.1.2.pow_left e).card_divisors_mul,Nat.divisors_prime_pow hp,card_map,card_range]

theorem certified_good (h : certified n xs = true) :
    valid xs = true ∧ product xs = n := by
  simpa only [certified,Bool.and_eq_true,decide_eq_true_eq] using h

theorem certified_sum (h : certified n xs = true) (f : ℕ → ℕ) :
    ((blocks xs).map f).sum = ∑ d ∈ n.divisors, f d := by
  obtain ⟨hv,rfl⟩ := certified_good h
  obtain ⟨hs,hc⟩ := blocks_correct hv
  have hn : (blocks xs).Nodup := by
    apply (Multiset.toFinset_card_eq_card_iff_nodup (m := (↑(blocks xs) : Multiset ℕ))).mp
    exact (congrArg Finset.card hs).trans hc.symm
  rw [← hs,List.sum_toFinset f hn]

theorem certified_mass (h : certified n xs = true) : value xs = mass n := by
  obtain ⟨hv,rfl⟩ := certified_good h
  rw [← sigma_value xs hv,ArithmeticFunction.sigma_one_apply,mass]

theorem certified_count (h : certified n xs = true) : (blocks xs).length = n.divisors.card := by
  obtain ⟨hv,rfl⟩ := certified_good h
  exact (blocks_correct hv).2

theorem certified_clean (h : certified n xs = true) (hs : noSplits xs = true) : clean n := by
  obtain ⟨hv,rfl⟩ := certified_good h
  clear h
  induction xs with
  | nil => simp [clean,product]
  | cons z xs ih =>
    obtain ⟨p,e⟩ := z
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at hv
    simp only [noSplits,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at hs
    intro q hq
    have h' := Nat.mem_primeFactors.mp hq
    rcases h'.1.dvd_mul.mp h'.2.1 with hp|hp
    · have he := h'.1.dvd_of_dvd_pow hp
      have ht := ((Nat.dvd_prime hv.1.1).mp he).resolve_left h'.1.ne_one
      rw [ht]
      exact hs.1
    · exact ih hs.2 hv.2 q (h'.1.mem_primeFactors hp (product_pos hv.2).ne')

end LatticeTriangles.Sieve
end
