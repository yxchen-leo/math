module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Geometry.RecordTriangles.WeightBounds
public import Math.Geometry.RecordTriangles.RangeSpec

/-!
# The correction H in the two notations

The reduction filters divisors for nonsplit prime factors.
These are exactly the divisors of the nonsplit part of the index.
-/

@[expose] public section
namespace LatticeTriangles
open Weight Finset
open OMA.R_oeis_a372916_R1_H2_R1

set_option autoImplicit false

variable {n : ℕ}

theorem clean_core (n : ℕ) : clean (core n) := by
  intro p hp h
  have h' := Nat.mem_primeFactors.mp hp
  exact h'.1.coprime_iff_not_dvd.mp ((prime_away h'.1 n).1 h) h'.2.1

theorem split_one (hn : 0 < n) : clean n ↔ splitPart n = 1 := by
  constructor
  · intro h
    unfold splitPart
    exact prod_eq_one fun p hp => by
      have h₁ := h p hp
      simp only [ite_eq_right h₁,one_pow]
  · intro h
    have he := parts hn
    rw [h,one_mul] at he
    simpa only [he] using clean_core n

theorem clean_divisors (hn : 0 < n) :
    n.divisors.filter clean = (core n).divisors := by
  ext d
  constructor
  · intro h
    obtain ⟨hd,hc⟩ := mem_filter.mp h
    have hd₀ := Nat.pos_of_mem_divisors hd
    obtain ⟨k,hk⟩ := Nat.dvd_of_mem_divisors hd
    have hk₀ : 0 < k := Nat.pos_of_mul_pos_left (show 0 < d*k by rw [← hk]; exact hn)
    have he := parts hd₀
    rw [(split_one hd₀).mp hc,one_mul] at he
    refine Nat.mem_divisors.mpr ⟨⟨core k,?_⟩,(core_pos hn).ne'⟩
    rw [hk,core_mul hd₀ hk₀,he]
  · intro h
    have hd := Nat.dvd_of_mem_divisors h
    refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd.trans (core_dvd hn),hn.ne'⟩,?_⟩
    exact fun p hp => clean_core n p (Nat.primeFactors_mono hd (core_pos hn).ne' hp)

theorem H_formula (hn : 0 < n) :
    (H n : ℝ) = 2*n*reciprocal (core (2*n)) ∧
      (H n : ℝ) = splitPart (2*n) * mass (core (2*n)) := by
  have hn' : 0 < 2*n := by omega
  have hc := core_pos hn'
  have e : (H n : ℝ) = 2*n*reciprocal (core (2*n)) := by
    rw [H,clean_divisors hn',Nat.cast_sum,reciprocal_sum hc,mul_sum]
    refine sum_congr rfl ?_
    intro d hd
    have hd' := (Nat.dvd_of_mem_divisors hd).trans (core_dvd hn')
    rw [Nat.cast_div hd' (by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne'),
      Nat.cast_mul,Nat.cast_ofNat,one_div,div_eq_mul_inv]
  refine ⟨e,?_⟩
  have ht : (2:ℝ)*n = splitPart (2*n)*(core (2*n):ℝ) := by
    exact_mod_cast (parts hn').symm
  rw [e,ht,reciprocal]
  field_simp

end LatticeTriangles
