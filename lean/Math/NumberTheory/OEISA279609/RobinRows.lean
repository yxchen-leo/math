module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.NumberTheory.OEISA279609.Extended
public import Math.NumberTheory.OEISA279609.Enumeration
public import Math.NumberTheory.OEISA279609.ReverseEndpoints

@[expose] public section

/-! # Robin's inequality along the extended chain
The certified binary exponent b bounds log n from below. A second binary
exponent gives a lower bound for log log n, this time without the harmonic
offset. No floating-point value enters the check.
-/
namespace A279609Robin
open Real A279609Replay A279609Certificate A279609Trace
open OMA.S_oeis_a279609 A279609Enumeration A279609Converse
open ArithmeticFunction (sigma)

def heightLB (n b : ℕ) := b*726817 / resolution n
/-- Reuse the harmonic log indices as proposals. The two integer
comparisons below certify each exponent independently. -/
def cell (n b i : ℕ) := i -
  (if n < 549755813888 then 90 else if b < 128 then 33 else if b < 256 then 11
   else if b < 512 then 6 else if b < 1024 then 4 else if b < 2048 then 2 else 1)

def passes (n total b i : ℕ) : Bool :=
  if n ≤ 5040 then true else
  let j := cell n b i
  (1 <<< (20480+j)) ≤ heightLB n b ^ 1024 &&
    100000 * 1024 * 1048576 * total < 178100 * n * j * 726817

def check : State → List ℕ → List ℕ → Bool
  | _, [], _ => true
  | _, _::_, [] => false
  | s, p::ps, c::cs =>
    let t := advance s p c
    passes t.n t.total (idx c) (leftIdx c) && check t ps cs

private theorem small_log {n b : ℕ} (hb : 1 <<< b ≤ n ^ resolution n) :
    (heightLB n b:ℝ) ≤ 1048576 * log n := by
  have he : 0 < resolution n := by unfold resolution; split <;> decide
  have heR : (0:ℝ) < resolution n := by exact_mod_cast he
  have hx := (div_bounds (b*726817) (resolution n) he).1
  apply hx.trans
  rw [Nat.cast_mul,Nat.cast_ofNat]
  apply (div_le_iff₀ heR).mpr
  linarith only [log_power_lower hb, mul_le_mul_of_nonneg_left ln2_bounds.1
    (Nat.cast_nonneg (α := ℝ) b)]

set_option exponentiation.threshold 1024 in
private theorem double_log {n b j : ℕ} (hb : 1 <<< b ≤ n ^ resolution n)
    (hj : 1 <<< (20480+j) ≤ heightLB n b ^ 1024) :
    (j:ℝ) * 726817 ≤ 1024 * 1048576 * log (log n) := by
  have hp : 0 < heightLB n b := by
    by_contra! hz
    rw [Nat.one_shiftLeft, Nat.eq_zero_of_le_zero hz, zero_pow (by decide)] at hj
    exact (by positivity : (0:ℕ) < 2^(20480+j)).not_ge hj
  have hl := small_log hb
  have hm := log_le_log (Nat.cast_pos.mpr hp) hl
  have hpos : 0 < log n := by linarith [show (0:ℝ)<heightLB n b by exact_mod_cast hp]
  rw [log_mul (by norm_num) hpos.ne',show (1048576:ℝ) = 2^20 by norm_num,log_pow] at hm
  have hj' := log_power_lower hj
  push_cast at hm hj'
  linarith only [hm,hj',mul_le_mul_of_nonneg_left ln2_bounds.1 (Nat.cast_nonneg (α:=ℝ) j)]

def Good (n : ℕ) : Prop :=
  (sigma 1 n:ℝ) / n ≤ exp eulerMascheroniConstant * log (log n)

theorem good_of_pass {n d b i : ℕ} (hn : 5040 < n) (hd : d = sigma 1 n)
    (hb : 1 <<< b ≤ n ^ resolution n) (h : passes n d b i = true) : Good n := by
  simp only [passes,if_neg (not_le.mpr hn),Bool.and_eq_true,decide_eq_true_eq] at h
  have hh := double_log hb h.1
  have hp : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hj : (0:ℝ) ≤ cell n b i := Nat.cast_nonneg _
  have hl : 0 ≤ log (log n) := by linarith
  rw [hd] at h
  have hv := (Nat.cast_lt (α:=ℝ)).mpr h.2
  push_cast at hv
  have h1 := mul_le_mul_of_nonneg_left hh hp.le
  have h2 := mul_le_mul_of_nonneg_right exp_gamma_bounds.1 (mul_nonneg hl hp.le)
  unfold Good
  apply (div_le_iff₀ hp).mpr
  linarith only [hv,h1,h2]

theorem checked_CA (s : State) (ps cs : List ℕ) (hs : Sound s)
    (hsteps : Steps s.n ps) (h : verify s ps cs = true)
    (hcheck : check s ps cs = true) (h0 : 5040 < s.n → Good s.n)
    {n : ℕ} (hn : 5040 < n) (hc : IsCA n) (hd : s.n ∣ n) (hu : n ≤ s.n*ps.prod) :
    Good n := by
  induction ps generalizing s cs with
  | nil =>
    rw [List.prod_nil,mul_one] at hu
    have heq := Nat.le_antisymm hu (Nat.le_of_dvd (by omega) hd)
    subst n
    exact h0 hn
  | cons p ps ih =>
    by_cases heq : n = s.n
    · subst n; exact h0 hn
    cases cs with
    | nil => simp [verify] at h
    | cons c cs =>
      rw [verify,Bool.and_eq_true] at h
      simp only [check,Bool.and_eq_true] at hcheck
      have ht := (step_spec s p c hs hsteps.1.1 h.1).1
      have hb := h.1
      simp only [valid,boundsOK,Bool.and_eq_true,decide_eq_true_eq] at hb
      have hd' := force_next (by omega) hc (by have := hs.size; omega) hd
        ((Nat.le_of_dvd (by omega) hd).lt_of_ne (Ne.symm heq)) hsteps.1
      rw [List.prod_cons,← Nat.mul_assoc] at hu
      exact ih _ cs ht hsteps.2.2 h.2 hcheck.2
        (fun hv => good_of_pass hv ht.total hb.1.2.1.1.1 hcheck.1) hd' hu

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 30000 in
theorem checked : check start A279609Extended.factors A279609Extended.records = true := by
  decide +kernel

private theorem from_start {ps cs : List ℕ} (ht : Steps 12 ps)
    (hv : verify start ps cs = true) (hg : check start ps cs = true)
    {n : ℕ} (hn : 5040 < n) (hc : IsCA n) (hd : 12 ∣ n) (hu : n ≤ 12 * ps.prod) :
    Good n :=
  checked_CA start ps cs sound_start ht hv hg
    (fun h => False.elim ((by decide : ¬ 5040 < 12) h)) hn hc hd hu

theorem good_CA {n : ℕ} (hn : 5040 < n) (hc : IsCA n)
    (hd : 12 ∣ n) (hu : n ≤ A279609Extended.v) : Good n :=
  from_start A279609Extended.steps A279609Extended.replay checked hn hc hd hu

end A279609Robin

#print axioms A279609Robin.good_CA
