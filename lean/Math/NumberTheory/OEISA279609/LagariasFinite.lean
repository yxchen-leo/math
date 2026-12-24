module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.NumberTheory.OEISA279609.Startup
public import Math.NumberTheory.OEISA279609.Numbers

@[expose] public section

/-! # A certificate for the strict Lagarias inequality up to 5040 -/
namespace A279609Small
open A279609Startup A279609Numbers A279609Replay A279609Converse Real
open ArithmeticFunction (sigma)

/-- Binary search proposes a lower logarithm. The following predicate
checks the power inequality, so the search itself is outside the proof. -/
private def propose (m : ℕ) : ℕ → ℕ → ℕ
  | 0, b => b
  | k+1, b =>
    let j := b+2^k
    propose m k (if 1 <<< (640+j) ≤ m then j else b)

private def pass (n v : ℕ) : Bool :=
  if n = 1 ∨ n = 2 ∨ n = 6 ∨ n = 12 then true else
    let j := propose (v^32) 7 0
    let d := total 6 n
    d != 0 && (1 <<< (640+j)) ≤ v^32 &&
      100000*32*1048576*d < 100000*32*v + 178100*n*j*726817

private def test : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k+1, n, h =>
    let v := h + 1048576 / (n+1)
    pass (n+1) v && test k (n+1) v

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1500000 in
private theorem pass_spec {n v : ℕ} (hn : 1 < n)
    (hv : (v:ℝ) ≤ 1048576 * harmonic n) (ht : pass n v = true) :
    0 < D n := by
  by_cases hs : n = 1 ∨ n = 2 ∨ n = 6 ∨ n = 12
  · rcases hs with h | rfl | rfl | rfl
    · omega
    · linarith only [D2.1]
    · linarith only [D6.1]
    · linarith only [D12.1]
  simp only [pass,if_neg hs,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at ht
  let j := propose (v^32) 7 0
  have hp : 0 < v := by
    have h : 1 <<< (640+j) ≤ v^32 := ht.1.2
    rw [Nat.one_shiftLeft] at h
    by_contra! hz
    rw [show v^32 = 0 by rw [Nat.eq_zero_of_le_zero hz]; norm_num] at h
    exact (by positivity : (0:ℕ) < 2^(640+j)).not_ge h
  have hpos : (0:ℝ) < harmonic n := Rat.cast_pos.mpr (harmonic_pos (by omega))
  have hl := log_le_log (Nat.cast_pos.mpr hp) hv
  rw [log_mul (by norm_num) hpos.ne',show (1048576:ℝ) = 2^20 by norm_num,log_pow] at hl
  have hi := log_power_lower (show 1 <<< (640+j) ≤ v^32 from ht.1.2)
  change (↑(640+j) : ℝ)*log 2 ≤ (↑(32:ℕ):ℝ)*log v at hi
  push_cast at hl hi
  have hlog : (j:ℝ)*726817 ≤ 32*1048576*log (harmonic n:ℝ) := by
    linarith only [hl,hi,mul_le_mul_of_nonneg_left ln2_bounds.1 (Nat.cast_nonneg (α:=ℝ) j)]
  have hlog0 : 0 ≤ log (harmonic n:ℝ) := by linarith [Nat.cast_nonneg (α:=ℝ) j]
  have hn0 : 0 < n := by omega
  have hex : 178100*(n:ℝ) ≤ 100000*exp (harmonic n:ℝ) := by
    have hh := exp_le_exp.mpr (show eulerMascheroniConstant+log n ≤ (harmonic n:ℝ) by
      linarith only [(A279609Certificate.offset_bounds hn0).1])
    rw [exp_add,exp_log (Nat.cast_pos.mpr hn0)] at hh
    linarith only [hh,mul_le_mul_of_nonneg_right exp_gamma_bounds.1 (Nat.cast_nonneg (α:=ℝ) n)]
  have hmul := mul_le_mul hex hlog (by exact mul_nonneg (Nat.cast_nonneg j) (by norm_num)) (by positivity)
  have hb := (Nat.cast_lt (α:=ℝ)).mpr ht.2
  rw [total_spec _ _ ht.1.1] at hb
  change ((↑(100000*32*1048576*sigma 1 n : ℕ)):ℝ) < ↑(100000*32*v + 178100*n*j*726817 : ℕ) at hb
  push_cast at hb
  unfold D B
  linarith only [hv,hmul,hb]

private theorem test_spec (k n h : ℕ) (hh : (h:ℝ) ≤ 1048576*harmonic n)
    (ht : test k n h = true) (x : ℕ) (hx : 1 < x) (hl : n < x) (hu : x ≤ n+k) :
    0 < D x := by
  induction k generalizing n h with
  | zero => omega
  | succ k ih =>
    simp only [test,Bool.and_eq_true] at ht
    have h1 : (↑(h+1048576/(n+1):ℕ):ℝ) ≤ 1048576*harmonic (n+1) := by
      have hj := (div_bounds 1048576 (n+1) (Nat.succ_pos n)).1
      rw [harmonic_succ,Rat.cast_add,Rat.cast_inv,Rat.cast_natCast,Nat.cast_add,mul_add]
      refine add_le_add hh ?_
      simpa only [Nat.cast_ofNat,div_eq_mul_inv] using hj
    rcases (show n+1 ≤ x from hl).eq_or_lt with h | h
    · subst x
      exact pass_spec hx h1 ht.1
    · exact ih _ _ h1 ht.2 h (by omega)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 50000000 in
private theorem all_pass : test 5040 0 0 = true := by decide +kernel

theorem finite_lagarias {n : ℕ} (hn : 1 < n) (hu : n ≤ 5040) : 0 < D n :=
  test_spec 5040 0 0 (by norm_num) all_pass n hn (by omega) hu

end A279609Small
#print axioms A279609Small.finite_lagarias
