module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Geometry.RecordTriangles.GridSpec
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

/-!
# Squared lengths and the isosceles contribution

We use the determinant of the actual grid vertices. The parity of
the base follows from the identity in the three squared lengths.
-/

@[expose] public section
namespace LatticeTriangles
open OMA.S_oeis_a372916

set_option autoImplicit false

variable {n : ℕ}

/-- Heron's identity in integer squared lengths at area n. -/
theorem side_identity {p q r : GridPoint n} (ha : twiceArea p q r = 2*n) :
    let x := squaredLength p q
    let y := squaredLength p r
    let z := squaredLength q r
    2*(x*y+x*z+y*z) = x^2+y^2+z^2+16*n^2 := by
  let x := squaredLength p q
  let y := squaredLength p r
  let z := squaredLength q r
  have h : 2*(x*y+x*z+y*z) = x^2+y^2+z^2+4*(twiceArea p q r)^2 := by
    apply Int.ofNat_inj.mp
    simp only [x,y,z,squaredLength,twiceArea, Nat.cast_mul, Nat.cast_add, Nat.cast_pow,
      Nat.cast_ofNat, Int.natAbs_sq]
    ring
  rw [ha] at h
  change 2*(x*y+x*z+y*z) = x^2+y^2+z^2+16*n^2
  nlinarith only [h]

private theorem even_of_square {x : ℕ} (h : 2 ∣ x^2) : 2 ∣ x :=
  Nat.prime_two.dvd_of_dvd_pow h

/-- The squared lengths t,t,b determine positive factors i,j of n² with
base b = 4i and t = i+j. -/
theorem iso_factors {t b : ℕ} (hn : 0 < n)
    (h : 4*t*b = b^2+16*n^2) :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i*j = n^2 ∧ b = 4*i ∧ t = i+j := by
  have hb : 2 ∣ b^2 := by
    rw [mul_assoc] at h
    omega
  obtain ⟨c,rfl⟩ := even_of_square hb
  have hc : 2*t*c = c^2+4*n^2 := by nlinarith only [h]
  have hcc : 2 ∣ c^2 := by
    rw [mul_assoc] at hc
    omega
  obtain ⟨i,rfl⟩ := even_of_square hcc
  have hi : i*t = i^2+n^2 := by nlinarith only [hc]
  have hn2 : 0 < n^2 := by positivity
  have hit : i < t := by
    by_contra! he
    nlinarith only [hi,hn2,Nat.mul_le_mul_left i he]
  have hi0 : 0 < i := by
    by_contra! hz
    rw [show i = 0 by omega] at hi
    simp at hi
    omega
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hit.le
  refine ⟨i,j,hi0,by omega,?_,by omega,hj⟩
  rw [hj] at hi
  nlinarith only [hi]

private theorem not_three_times_square (n : ℕ) (hn : 0 < n) (i : ℕ) :
    n^2 ≠ 3*i^2 := by
  induction n using Nat.strong_induction_on generalizing i with
  | h n ih =>
    intro h
    have hi : 0 < i := by
      by_contra! he
      rw [show i = 0 by omega] at h
      simp at h
      omega
    have lt : i < n := by
      by_contra! he
      nlinarith only [h,Nat.pow_le_pow_left he 2,show 0 < i^2 by positivity]
    have hd : 3 ∣ n^2 := ⟨i^2,h⟩
    obtain ⟨k,hk⟩ := Nat.prime_three.dvd_of_dvd_pow hd
    apply ih i lt hi k
    rw [hk] at h
    nlinarith only [h]

/-- The isosceles factorization rules out a third side of the same length. -/
theorem unequal_base {t b : ℕ} (hn : 0 < n) (h : 4*t*b = b^2+16*n^2) : b ≠ t := by
  obtain ⟨i,j,_,_,hij,hb,ht⟩ := iso_factors hn h
  intro he
  have hj : j = 3*i := by omega
  apply not_three_times_square n hn i
  rw [← hij,hj]
  ring

theorem no_equilateral {p q r : GridPoint n} (hn : 0 < n)
    (ha : twiceArea p q r = 2*n)
    (he : squaredLength p q = squaredLength p r) :
    squaredLength q r ≠ squaredLength p q := by
  apply unequal_base hn
  have h := side_identity ha
  dsimp only at h
  rw [← he] at h
  nlinarith only [h]

/-- A divisor of n² is either at most n or paired with a divisor below n. -/
theorem divisor_cap (hn : 0 < n) : (n^2).divisors.card ≤ 2*n-1 := by
  let f (i : ℕ) := n^2/i
  have h : (n^2).divisors ⊆ Finset.Icc 1 n ∪ (Finset.Ico 1 n).image f := by
    intro i hi
    obtain ⟨hd,hn'⟩ := Nat.mem_divisors.mp hi
    have hi' : 0 < i := Nat.pos_of_dvd_of_pos hd (by positivity)
    rw [Finset.mem_union]
    by_cases hl : i ≤ n
    · exact Or.inl (Finset.mem_Icc.mpr ⟨hi',hl⟩)
    right
    refine Finset.mem_image.mpr ⟨n^2/i, Finset.mem_Ico.mpr ⟨?_,?_⟩,Nat.div_div_self hd hn'⟩
    · exact Nat.div_pos (Nat.le_of_dvd (by positivity) hd) hi'
    · rw [Nat.div_lt_iff_lt_mul hi']
      nlinarith only [Nat.mul_lt_mul_of_pos_left (lt_of_not_ge hl) hn]
  refine (Finset.card_le_card h).trans ((Finset.card_union_le _ _).trans ?_)
  apply (Nat.add_le_add_left (Finset.card_image_le) _).trans
  rw [Nat.card_Icc,Nat.card_Ico]
  omega

end LatticeTriangles
