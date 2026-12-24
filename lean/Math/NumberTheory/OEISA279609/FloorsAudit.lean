module

-- Math collection. Rebased project imports. See notices/sources.json.
public import Math.NumberTheory.OEISA279609.LogExpAudit
public import Math.Support.NumberTheory.OEISA279609.RobinReduction

/-! Independently check integer term certificates. A proposed factorization and
rational endpoints have no mathematical status until the kernel checks them. -/
@[expose] public section
namespace HarmonicAudit
open OMA.S_oeis_a279609 Real
open ArithmeticFunction (sigma isMultiplicative_sigma)
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000

def number : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p,a)::xs => p^a * number xs
def dsum : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p,a)::xs => A279609Replay.geom p a * dsum xs
def valid : List (ℕ × ℕ) → Bool
  | [] => true
  | (p,_)::xs => decide p.Prime && decide (p.Coprime (number xs)) && valid xs

theorem correct (xs : List (ℕ × ℕ)) (h : valid xs = true) :
    sigma 1 (number xs) = dsum xs := by
  induction xs with
  | nil => simp [number,dsum]
  | cons x xs ih =>
    rcases x with ⟨p,a⟩
    simp only [valid, Bool.and_eq_true,decide_eq_true_eq] at h
    rw [number,dsum,isMultiplicative_sigma.map_mul_of_coprime (h.1.2.pow_left a),
      A279609Replay.geom_eq h.1.1,ih h.2]

theorem factor {n s : ℕ} (xs : List (ℕ × ℕ))
    (h : valid xs = true ∧ n = number xs ∧ s = dsum xs) : sigma 1 n = s := by
  rw [h.2.1,h.2.2,correct xs h.1]

def gap (n : ℕ) : ℝ :=
  (harmonic n:ℝ) + exp (harmonic n:ℝ) * log (harmonic n:ℝ) - sigma 1 n

abbrev check (n s k j : ℕ) (lo hi wl wu hl hu el eu ll lu : ℚ) : Prop :=
  0 < n ∧ wl ≤ baseL+lq (1/n) ∧ baseU+uq (1/n) ≤ wu ∧
  0 ≤ wl ∧ wu ≤ 1 ∧ 2^k ≤ (n:ℚ) ∧
  hl ≤ logL n k + wl ∧ logU n k + wu ≤ hu ∧
  2^j ≤ hl ∧ 2^j ≤ hu ∧ 0 ≤ ll ∧ 0 ≤ el ∧
  ll ≤ logL hl j ∧ logU hu j ≤ lu ∧
  el ≤ expL wl ∧ expU wu ≤ eu ∧
  lo + s ≤ hl + n*el*ll ∧ hu + n*eu*lu < hi + s

theorem interval {n s : ℕ} (k j : ℕ) (lo hi wl wu hl hu el eu ll lu : ℚ)
    (hs : sigma 1 n = s) (c : check n s k j lo hi wl wu hl hu el eu ll lu) :
    (lo : ℝ) ≤ gap n ∧ gap n < hi := by
  obtain ⟨hn,hw1,hw2,hw0,hw3,hk,hh1,hh2,hj,hj',hl0,he0,hc1,hc2,he1,he2,hfl,hfu⟩ := c
  have wn := relative hn
  have ln := logInterval hk
  have a := ((Rat.cast_le (K:=ℝ)).mpr hw1).trans wn.1
  have b := wn.2.trans ((Rat.cast_le (K:=ℝ)).mpr hw2)
  have wh : wl ≤ wu := (Rat.cast_le (K:=ℝ)).mp (a.trans b)
  have el' := ((Rat.cast_le (K:=ℝ)).mpr he1).trans (expInterval hw0 (wh.trans hw3)).1
  have eu' := (expInterval (hw0.trans wh) hw3).2.trans ((Rat.cast_le (K:=ℝ)).mpr he2)
  have el'' := el'.trans (exp_le_exp.mpr a)
  have eu'' := (exp_le_exp.mpr b).trans eu'
  have hh1' := (Rat.cast_le (K:=ℝ)).mpr hh1
  have hh2' := (Rat.cast_le (K:=ℝ)).mpr hh2
  push_cast at ln hh1' hh2'
  have ll' := ((Rat.cast_le (K:=ℝ)).mpr hc1).trans (logInterval hj).1
  have lu' := (logInterval hj').2.trans ((Rat.cast_le (K:=ℝ)).mpr hc2)
  have hp : 0 < (hl:ℝ) := by exact_mod_cast lt_of_lt_of_le (by positivity) hj
  have hlow : (hl:ℝ) ≤ harmonic n := by linarith only [ln.1,a,hh1']
  have hupp : (harmonic n:ℝ) ≤ hu := by linarith only [ln.2,b,hh2']
  have ll'' := ll'.trans (log_le_log hp hlow)
  have lu'' := (log_le_log (hp.trans_le hlow) hupp).trans lu'
  have hll : 0 ≤ (ll:ℝ) := by exact_mod_cast hl0
  have hel : 0 ≤ (el:ℝ) := by exact_mod_cast he0
  have ne : 0 < (n:ℝ) := by exact_mod_cast hn
  have eql : (n:ℝ) * exp ((harmonic n:ℝ)-log n) = exp (harmonic n:ℝ) := by
    rw [exp_sub,exp_log ne,mul_div_cancel₀ _ ne.ne']
  have pl := mul_le_mul_of_nonneg_left el'' ne.le
  have pu := mul_le_mul_of_nonneg_left eu'' ne.le
  rw [eql] at pl pu
  have fl := (Rat.cast_le (K:=ℝ)).mpr hfl
  have fu := (Rat.cast_lt (K:=ℝ)).mpr hfu
  push_cast at fl fu
  unfold gap
  rw [hs,le_sub_iff_add_le,sub_lt_iff_lt_add]
  exact ⟨fl.trans (add_le_add hlow (mul_le_mul pl ll'' hll (exp_pos _).le)),
    lt_of_le_of_lt (add_le_add hupp
      (mul_le_mul pu lu'' (hll.trans ll'') ((exp_pos _).le.trans pu))) fu⟩

theorem integer {n i : ℕ} {lo hi : ℚ} (h : (lo : ℝ) ≤ gap n ∧ gap n < hi)
    (h' : i ≤ lo ∧ hi ≤ (i:ℚ)+1) : F n = (i:ℤ) := by
  have l := (Rat.cast_le (K:=ℝ)).mpr h'.1
  have u := (Rat.cast_le (K:=ℝ)).mpr h'.2
  push_cast at l u
  have r := l.trans h.1
  have t := h.2.trans_le u
  unfold gap at r t
  unfold F
  rw [sub_eq_iff_eq_add, Int.floor_eq_iff]
  push_cast
  constructor <;> linarith only [r,t]

end
end HarmonicAudit
#print axioms HarmonicAudit.factor
#print axioms HarmonicAudit.interval
#print axioms HarmonicAudit.integer
