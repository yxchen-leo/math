module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Geometry.RecordTriangles.FactorLists
public import Math.Geometry.RecordTriangles.ConjugateSquares

/-!
# Certified evaluations of the sieve scores

An upper bound for the excluded index is compared to a lower bound
for a fixed earlier multiple of six. The divisor correction in the
lower bound uses all divisors, a safe overestimate of H.
-/

@[expose] public section
namespace LatticeTriangles.Sieve
open Finset LatticeDivisors Marks OMA.R_oeis_a372916_R1_H2_R1
set_option autoImplicit false
variable {p n m L : ℕ} {xs : Factors}

def sumC (f : ℕ → ℕ → ℕ) (p n : ℕ) (xs : Factors) : ℕ :=
  ((blocks xs).map fun g => g * f p (n/g)).sum

def bottom (n : ℕ) (a b : Factors) :=
  sumC lowerJ 1 n a - if D n = 1 then 0 else sumC upperJ (D n) n b
def top (n : ℕ) (a b : Factors) :=
  sumC upperJ 1 n a - if D n = 1 then 0 else sumC lowerJ (D n) n b

def checkedInputs (n : ℕ) (a b : Factors) :=
  certified (2*n) a && certified (2*n/D n) b

def acceptEarlier (m L : ℕ) : Bool :=
  let a := factors (2*m)
  let b := factors (2*m/D m)
  checkedInputs m a b && noSplits b &&
    decide (3 ≤ m ∧ m ≤ 5000000 ∧ 6 ∣ m ∧ L+value a ≤ bottom m a b)

def acceptLater (n L : ℕ) : Bool :=
  let a := factors (2*n)
  let b := factors (2*n/D n)
  checkedInputs n a b && decide (top n a b < L)

theorem inputs_ok {a b : Factors} (h : checkedInputs n a b = true) :
    certified (2*n) a = true ∧ certified (2*n/D n) b = true := by
  simpa only [checkedInputs,Bool.and_eq_true] using h

theorem evalC (hu : n ≤ 5000000) (hp : Supported p)
    (h : certified (2*n/p) xs = true) :
    sumC lowerJ p n xs ≤ C p n ∧ C p n ≤ sumC upperJ p n xs := by
  rw [sumC,sumC,certified_sum h,certified_sum h,C]
  constructor
  · exact sum_le_sum fun _ _ => Nat.mul_le_mul_left _
      (boundsJ hp ((Nat.div_le_self n _).trans hu)).1
  · exact sum_le_sum fun _ _ => Nat.mul_le_mul_left _
      (boundsJ hp ((Nat.div_le_self n _).trans hu)).2

theorem scores {a b : Factors} (hu : n ≤ 5000000) (h : checkedInputs n a b = true) :
    bottom n a b ≤ U n ∧ U n ≤ top n a b := by
  obtain ⟨ha,hb⟩ := inputs_ok h
  have h₁ := evalC hu (show Supported 1 from Or.inl rfl) (xs := a) (by rw [Nat.div_one];exact ha)
  have h₂ := evalC hu (show Supported (D n) from (selection n).2) hb
  rw [bottom,top,U]
  split <;> omega

theorem inputs_clean {a b : Factors} (hn : 0 < n)
    (h : checkedInputs n a b = true) (hs : noSplits b = true) : clean (n/D n) := by
  have hd := (selection n).1
  have h₂ := quotient_pos hn hd
  have he : 2*n / D n = 2 * (n/D n) := by rw [Nat.mul_div_assoc _ hd]
  have hc := certified_clean (inputs_ok h).2 hs
  rw [he] at hc
  exact fun _ hp => hc _ (Nat.primeFactors_mono (dvd_mul_left (n/D n) 2) (by positivity) hp)

theorem earlier_sound (h : acceptEarlier m L = true) :
    3 ≤ m ∧ 6 ∣ m ∧ clean (m/D m) ∧ L+H m ≤ U m := by
  simp only [acceptEarlier,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hc,hs⟩,hm,hu,h₆,he⟩ := h
  rw [certified_mass (inputs_ok hc).1] at he
  have h' := (scores hu hc).1
  have h'' := H_le m
  exact ⟨hm,h₆,inputs_clean (by omega) hc hs,by omega⟩

theorem later_sound (hu : n ≤ 5000000) (h : acceptLater n L = true) : U n < L := by
  simp only [acceptLater,Bool.and_eq_true,decide_eq_true_eq] at h
  exact lt_of_le_of_lt (scores hu h.1).2 h.2

end LatticeTriangles.Sieve
end
