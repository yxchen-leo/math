module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Support.NumberTheory.OEISA279609.RobinReduction
public import Math.External.Robin1984.Finite.RobinFiniteStartupCATangent7560

@[expose] public section

/-! # Direct factor checks between the last Robin exception and 7560 -/
namespace A279609Startup
open A279609Replay
open ArithmeticFunction (sigma isMultiplicative_sigma)

/-- Proposed valuation. The verifier checks the product and coprimality. -/
def copies (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, n => if n % p = 0 then copies p k (n/p) + 1 else 0

def total : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, n =>
    if n = 1 then 1 else
    let p := n.minFac
    let a := copies p 13 n
    let q := p^a
    let t := n/q
    if q*t = n ∧ q.gcd t = 1 then geom p a * total k t else 0

theorem total_spec (k n : ℕ) (h : total k n ≠ 0) : total k n = sigma 1 n := by
  induction k generalizing n with
  | zero => exact (h rfl).elim
  | succ k ih =>
    rw [total] at h ⊢
    by_cases hn : n = 1
    · subst n
      simp
    rw [if_neg hn] at h ⊢
    let p := n.minFac
    let a := copies p 13 n
    let q := p^a
    let t := n/q
    have hp : Nat.Prime p := Nat.minFac_prime hn
    by_cases hc : q*t = n ∧ q.gcd t = 1
    · rw [if_pos hc] at h ⊢
      have ht : total k t ≠ 0 := right_ne_zero_of_mul h
      have hg : Nat.Coprime q t := hc.2
      calc
        _ = sigma 1 q * sigma 1 t := by rw [geom_eq hp, ih t ht]
        _ = sigma 1 (q*t) := (isMultiplicative_sigma.map_mul_of_coprime hg).symm
        _ = _ := by rw [hc.1]
    · rw [if_neg hc] at h
      contradiction

private def pass (n : ℕ) : Bool :=
  let z := total 6 n
  z != 0 && 35*z ≤ 127*n

private def block : ℕ → ℕ → Bool
  | 0, n => pass n
  | k+1, n => block k n && block k (n+2^k)

private theorem block_spec (k b n : ℕ) (h : block k b = true) (hl : b ≤ n) (hu : n < b+2^k) :
    35 * sigma 1 n ≤ 127 * n := by
  induction k generalizing b with
  | zero =>
    have : n = b := by simp at hu; omega
    subst b
    simp only [block,pass,Bool.and_eq_true,bne_iff_ne,decide_eq_true_eq] at h
    rw [← total_spec 6 n h.1]
    exact h.2
  | succ k ih =>
    rw [block,Bool.and_eq_true] at h
    rw [pow_succ] at hu
    by_cases hx : n < b+2^k
    · exact ih b h.1 hl hx
    · exact ih (b+2^k) h.2 (by omega) (by omega)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 50000000 in
private theorem tested : block 11 5041 = true ∧ block 9 7048 = true := by decide +kernel

theorem initial_robin {n : ℕ} (h : 5040 < n) (hu : n < 720720) :
    Robin1984.Core.NativeRobinInequality n := by
  by_cases hc : 7560 ≤ n
  · exact Robin1984.nativeRobinInequality_startup_from_7560 hc hu
  apply Robin1984.nativeRobinInequality_of_sigmaOneNat_le_127_div_35 (by omega)
  by_cases ha : n < 7089
  · exact block_spec _ _ n tested.1 (by omega) ha
  · exact block_spec _ _ n tested.2 (by omega) (by norm_num; omega)

end A279609Startup

#print axioms A279609Startup.initial_robin
