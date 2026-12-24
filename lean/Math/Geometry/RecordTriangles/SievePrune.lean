module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Geometry.RecordTriangles.SieveScores
public import Math.Geometry.RecordTriangles.RoughBounds

/-!
# Excluding a whole set of multiples

The first two divisors in the polygon subtraction at five already give
a useful lower bound for the amount subtracted. The square contribution
is bounded uniformly over the remaining rough factor.
-/

@[expose] public section
namespace LatticeTriangles.Sieve
open Finset LatticeDivisors Marks OMA.R_oeis_a372916_R1_H2_R1
set_option autoImplicit false
variable {n m L B s c e p b v r x y : ℕ}

theorem J_mono (p : ℕ) (h : x ≤ y) : J p x ≤ J p y := by
  change (quarter p x).card ≤ (quarter p y).card
  apply card_le_card
  intro z hz
  obtain ⟨hp,hc,hs⟩ := mem_quarter.mp hz
  exact mem_quarter.mpr ⟨hp,hc,hs.trans h⟩

def credit (m b : ℕ) :=
  if 5 ∣ b then lowerJ 5 m + 2*lowerJ 5 (m/2) else 0

theorem first_two (hn : 0 < n) (hd : 5 ∣ n) : J 5 n + 2 * J 5 (n/2) ≤ C 5 n := by
  have hp := quotient_pos hn hd
  have hq : 2*n/5 = 2*(n/5) := Nat.mul_div_assoc _ hd
  have hs : ({1,2} : Finset ℕ) ⊆ (2*n/5).divisors := by
    rw [hq]
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    apply Nat.mem_divisors.mpr
    constructor
    · rcases hi with rfl|rfl
      · exact one_dvd _
      · exact dvd_mul_right _ _
    · positivity
  have he := sum_le_sum_of_subset (f := fun g => g*J 5 (n/g)) hs
  rwa [sum_pair (by decide : (1:ℕ) ≠ 2),Nat.div_one,one_mul] at he

theorem credit_lower (hn : 0 < n) (hm : m < n) (hu : n ≤ 5000000)
    (hb : b ∣ n) :
    credit m b ≤ if D n = 1 then 0 else C (D n) n := by
  rw [credit]
  split
  next h =>
    have hd := h.trans hb
    rw [D,ite_eq_left hd,ite_eq_right (by decide : (5:ℕ) ≠ 1)]
    have hp : Supported 5 := Or.inr (Or.inl rfl)
    exact le_trans (Nat.add_le_add
      ((boundsJ hp (hm.le.trans hu)).1.trans (J_mono 5 hm.le))
      (Nat.mul_le_mul_left 2 ((boundsJ hp ((Nat.div_le_self m 2).trans (hm.le.trans hu))).1.trans
        (J_mono 5 (Nat.div_le_div_right hm.le))))) (first_two hn hd)
  next => exact Nat.zero_le _

def estimate (B b p r s c : ℕ) :=
  630*B*B*s*(p+1)^r + 3000*B*b*c*2^r*p^r

theorem estimate_sound (hb : 0 < b) (hp : 1 < p) (hv : 0 < v)
    (hm : mass (2*b) ≤ s) (hc : (2*b).divisors.card ≤ c)
    (h : Rough p v) (hr : v < p^(r+1)) (hB : b*v ≤ B) (hu : b*v ≤ 5000000) :
    C 1 (b*v) * (2000*b*p^r) ≤ estimate B b p r s c := by
  obtain ⟨h₁,h₂⟩ := rough_bounds hp hv h hr
  have hd : 0 < 2*b := by omega
  have hs : mass (2*(b*v))*p^r ≤ s*(v*(p+1)^r) := by
    rw [← mul_assoc]
    calc
      _ ≤ mass (2*b) * mass v * p^r := Nat.mul_le_mul_right _ (mass_mul_le hd hv)
      _ ≤ _ := by rw [mul_assoc]; exact Nat.mul_le_mul hm h₁
  have ht : (2*(b*v)).divisors.card ≤ c*2^r := by
    rw [← mul_assoc]
    exact (count_mul_le hd hv).trans (Nat.mul_le_mul hc h₂)
  have ht' : b*(mass (2*(b*v))*p^r) ≤ s*(B*(p+1)^r) := by
    refine (Nat.mul_le_mul_left _ hs).trans ?_
    rw [mul_left_comm b s,← mul_assoc b]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hB)
  calc
    _ = (2000 * C 1 (b*v))*(b*p^r) := by ring
    _ ≤ (630*(b*v)*mass (2*(b*v))+3000*(b*v)*(2*(b*v)).divisors.card)*(b*p^r) :=
      Nat.mul_le_mul_right _ (square_bound hu)
    _ = 630*(b*v)*(b*(mass (2*(b*v))*p^r)) +
        3000*(b*v)*b*(2*(b*v)).divisors.card*p^r := by ring
    _ ≤ 630*B*(s*(B*(p+1)^r))+3000*B*b*(c*2^r)*p^r := by gcongr
    _ = _ := by rw [estimate];ring

def depth : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | fuel+1, p, u => if u < p then 0 else depth fuel p (u/p)+1

def prune (m B L b p s c : ℕ) : Bool :=
  let u := B/b
  let r := depth 24 p u
  decide (0 < L ∧ u < p^(r+1) ∧
    estimate (b*u) b p r s c < (L+credit m b)*(2000*b*p^r))

theorem prune_sound (hb : 0 < b) (hp : 1 < p) (hv : 0 < v)
    (hs : mass (2*b) ≤ s) (hc : (2*b).divisors.card ≤ c)
    (h : Rough p v) (hl : m < b*v) (hu : b*v ≤ B) (hB : B ≤ 5000000)
    (he : prune m B L b p s c = true) : U (b*v) < L := by
  simp only [prune,decide_eq_true_eq] at he
  have hq : v ≤ B/b := (Nat.le_div_iff_mul_le hb).mpr (by rw [mul_comm];exact hu)
  have ht := estimate_sound hb hp hv hs hc h (hq.trans_lt he.2.1)
    (Nat.mul_le_mul_left b hq) (hu.trans hB)
  have hx := lt_of_mul_lt_mul_right (ht.trans_lt he.2.2) (Nat.zero_le _)
  have hy := credit_lower (mul_pos hb hv) hl (hu.trans hB) (dvd_mul_right b v)
  unfold U
  omega

end LatticeTriangles.Sieve
end
