module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Geometry.RecordTriangles.IsoArithmetic
public import Mathlib.NumberTheory.SumTwoSquares
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# The arithmetic of the possible half-bases
-/

@[expose] public section
namespace LatticeTriangles
open OMA.S_oeis_a372916
set_option autoImplicit false

variable {n i : ℕ}

def classes (n : ℕ) : Finset (List ℕ) :=
  let triples : Finset (GridPoint n × GridPoint n × GridPoint n) := Finset.univ
  (triples.filter fun s => 0 < n ∧ twiceArea s.1 s.2.1 s.2.2 = 2*n).image
    fun s => triangleSignature s.1 s.2.1 s.2.2

def isosceles (n : ℕ) : Finset (List ℕ) :=
  (classes n).filter fun l => ¬ l.Nodup

/-- The parameter is the squared length of the half-base. -/
def isoSides (n i : ℕ) : List ℕ :=
  let t := i + n^2/i
  [t,t,4*i].mergeSort (· ≤ ·)

def normDivisors (n : ℕ) : Finset ℕ :=
  (n^2).divisors.filter fun i => ∃ x y : ℕ, i = x^2 + y^2

theorem cancel_square {t a : ℕ} (ha : 0 < a)
    (h : ∃ x y : ℕ, a^2*t = x^2+y^2) :
    ∃ x y : ℕ, t = x^2+y^2 := by
  rw [Nat.eq_sq_add_sq_iff] at h ⊢
  intro p hp hp3
  have ht := (Nat.mem_primeFactors.mp hp).2.2
  let _ : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
  have hd : t ∣ a^2*t := dvd_mul_left _ _
  have hh := h p (Nat.primeFactors_mono hd (by positivity) hp) hp3
  rw [padicValNat.mul (show a^2 ≠ 0 by positivity) ht, padicValNat.pow] at hh
  simpa [Nat.even_add] using hh

/-- Any admissible divisor can be written i = a²t with n = abt and t
a sum of two squares. No particular representation of i is fixed. -/
theorem split_norm (hi : i ∈ normDivisors n) :
    ∃ a b x y : ℕ, 0 < a ∧ 0 < b ∧
      i = a^2*(x^2+y^2) ∧ n = a*b*(x^2+y^2) := by
  obtain ⟨hid,hs⟩ := Finset.mem_filter.mp hi
  obtain ⟨hd,hn⟩ := Nat.mem_divisors.mp hid
  have hip := Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hn)
  have hn' : 0 < n := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hn
  let g := i.gcd n
  let a := i/g
  let b := n/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left n hip
  have e : g*a = i := Nat.mul_div_cancel' (Nat.gcd_dvd_left i n)
  have f : g*b = n := Nat.mul_div_cancel' (Nat.gcd_dvd_right i n)
  have ha : 0 < a := Nat.div_pos (Nat.le_of_dvd hip (Nat.gcd_dvd_left i n)) hg
  have hb : 0 < b := Nat.div_pos (Nat.le_of_dvd hn' (Nat.gcd_dvd_right i n)) hg
  have hc : a.Coprime b := Nat.coprime_div_gcd_div_gcd hg
  have h1 : g*a ∣ g*(g*b^2) := by
    rw [e,← mul_assoc,← pow_two,← mul_pow,f]
    exact hd
  have h2 : a ∣ g*b^2 := Nat.dvd_of_mul_dvd_mul_left hg h1
  obtain ⟨t,ht⟩ := (hc.pow_right 2).dvd_of_dvd_mul_right h2
  have h3 : i = a^2*t := by rw [← e,ht]; ring
  have h4 : n = a*b*t := by rw [← f,ht]; ring
  rw [h3] at hs
  obtain ⟨x,y,hxy⟩ := cancel_square ha hs
  exact ⟨a,b,x,y,ha,hb,hxy ▸ h3,hxy ▸ h4⟩

end LatticeTriangles
