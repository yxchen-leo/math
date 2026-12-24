module
public import Mathlib

/-! Exact enclosures of the harmonic numbers. They do not require a decimal value of
Euler's constant. The upper and lower corrections are justified by differencing. -/
@[expose] public section

namespace HarmonicAudit
open Real Set
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 8000

def U (x : ℝ) := x/2 - x^2/12 + x^4/120
def L (x : ℝ) := U x - x^6/252
def r (x : ℝ) := x / (1+x)
def err (g : ℝ → ℝ) (x : ℝ) := log (1+x) - r x - g x + g (r x)
def shift (g : ℝ → ℝ) (n : ℕ) := (harmonic n : ℝ) - log n - g (1/(n:ℝ))

private theorem du (x : ℝ) : HasDerivAt U (1/2 - x/6 + x^3/30) x := by
  have h := hasDerivAt_id' x
  have m := ((h.div_const 2).sub ((h.pow 2).div_const 12)).add ((h.pow 4).div_const 120)
  convert m using 1
  · rfl
  · norm_num; ring

private theorem dl (x : ℝ) : HasDerivAt L (1/2 - x/6 + x^3/30 - x^5/42) x := by
  have m := (du x).sub (((hasDerivAt_id' x).pow 6).div_const 252)
  convert m using 1
  · rfl
  · norm_num; ring

private theorem dr {x : ℝ} (hx : 0 ≤ x) : HasDerivAt r (1/(1+x)^2) x := by
  have h := hasDerivAt_id' x
  have m := h.div ((hasDerivAt_const x (1:ℝ)).add h) (by change 1 + x ≠ 0; positivity)
  convert m using 1
  · rfl
  · simp only [Pi.add_apply]; ring

private theorem de {g g' : ℝ → ℝ} (hg : ∀ x, HasDerivAt g (g' x) x)
    {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt (err g) (1/(1+x)-1/(1+x)^2-g' x+g' (r x)*(1/(1+x)^2)) x := by
  have h : HasDerivAt (fun t : ℝ => 1+t) 1 x := (hasDerivAt_id' x).const_add _
  exact (((h.log (by positivity)).sub (dr hx)).sub (hg x)).add
    ((hg (r x)).comp x (dr hx))

private theorem deU {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt (err U) (-(x^6 * (5+5*x+x^2)/(30*(1+x)^5))) x := by
  have d := de (g' := fun t => 1/2 - t/6 + t^3/30) du hx
  convert d using 1
  unfold r
  field_simp
  ring

private theorem deL {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt (err L) (x^8*(63+126*x+98*x^2+35*x^3+5*x^4)/(210*(1+x)^7)) x := by
  have d := de (g' := fun t => 1/2 - t/6 + t^3/30 - t^5/42) dl hx
  convert d using 1
  unfold r
  field_simp
  ring

theorem error_signs {x : ℝ} (hx : 0 ≤ x) : err U x ≤ 0 ∧ 0 ≤ err L x := by
  have au : AntitoneOn (err U) (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
    · exact fun y hy => (deU hy).continuousAt.continuousWithinAt
    · exact fun y hy => (deU (interior_subset hy)).differentiableAt.differentiableWithinAt
    · intro y hy
      have hy' : 0 ≤ y := interior_subset hy
      rw [(deU hy').deriv]
      exact neg_nonpos.mpr (by positivity)
  have ml : MonotoneOn (err L) (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · exact fun y hy => (deL hy).continuousAt.continuousWithinAt
    · exact fun y hy => (deL (interior_subset hy)).differentiableAt.differentiableWithinAt
    · intro y hy
      have hy' : 0 ≤ y := interior_subset hy
      rw [(deL hy').deriv]
      positivity
  have eu : err U 0 = 0 := by norm_num [err,U,r]
  have el : err L 0 = 0 := by norm_num [err,L,U,r]
  exact ⟨(au (show (0:ℝ) ∈ Ici (0:ℝ) from le_rfl) hx hx).trans_eq eu,
    el.ge.trans (ml (show (0:ℝ) ∈ Ici (0:ℝ) from le_rfl) hx hx)⟩

theorem errs (g : ℝ → ℝ) (n : ℕ) (hn : 0 < n) :
    shift g n - shift g (n+1) = err g (1/(n:ℝ)) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hl : log (1+1/(n:ℝ)) = log (n+1:ℝ) - log n := by
    rw [show 1+1/(n:ℝ) = (n+1:ℝ)/n by field_simp, log_div (by positivity) hn'.ne']
  have hr : r (1/(n:ℝ)) = 1/(n+1:ℝ) := by unfold r; field_simp
  unfold shift err
  rw [harmonic_succ,Rat.cast_add,Rat.cast_inv,Rat.cast_natCast,Nat.cast_add,
    Nat.cast_one,hl,hr]
  ring

theorem cross (i j : ℕ) (hi : 0 < i) (hj : 0 < j) : shift U i ≤ shift L j := by
  have inc : MonotoneOn (shift U) {n | 1 ≤ n} := by
    apply monotoneOn_nat_Ici_of_le_succ
    intro n hn
    have hn' : 0 < n := hn
    exact sub_nonpos.mp ((errs U n hn').trans_le
      (error_signs (x:=1/(n:ℝ)) (by positivity)).1)
  have dec : AntitoneOn (shift L) {n | 1 ≤ n} := by
    apply antitoneOn_nat_Ici_of_succ_le
    intro n hn
    have hn' : 0 < n := hn
    exact sub_nonneg.mp ((error_signs (x:=1/(n:ℝ)) (by positivity)).2.trans_eq
      (errs L n hn').symm)
  have hm : max i j ∈ {n : ℕ | 1 ≤ n} := le_trans hi (le_max_left i j)
  refine (inc hi hm (le_max_left i j)).trans (le_trans ?_ (dec hj hm (le_max_right i j)))
  unfold shift L
  linarith [show (0:ℝ) ≤ (1 / ((max i j:ℕ):ℝ))^6 / 252 by positivity]

-- A balanced exact computation with directed rounding of reciprocals.
def total : ℕ → ℕ → ℕ
  | 0, k => 10^34/(k+1)
  | m+1, k => total m k + total m (k+2^m)
theorem total_spec (m k : ℕ) :
    (total m k : ℝ) ≤ (10:ℝ)^34 * ((harmonic (k+2^m):ℝ)-harmonic k) ∧
    (10:ℝ)^34 * ((harmonic (k+2^m):ℝ)-harmonic k) ≤ (total m k:ℝ)+2^m := by
  induction m generalizing k with
  | zero =>
    rw [total,pow_zero,pow_zero,harmonic_succ,Rat.cast_add,Rat.cast_inv,
        Rat.cast_natCast,add_sub_cancel_left,← div_eq_mul_inv]
    have hp : (0:ℝ) < ↑(k+1:ℕ) := by positivity
    constructor
    · apply (le_div_iff₀ hp).mpr
      exact_mod_cast Nat.div_mul_le_self (10^34) (k+1)
    · apply (div_le_iff₀ hp).mpr
      have hb : (10:ℕ)^34 ≤ ((10^34)/(k+1)+1)*(k+1) :=
        Nat.le_of_lt ((Nat.div_lt_iff_lt_mul (show 0 < k+1 by omega)).mp (Nat.lt_succ_self _))
      exact_mod_cast hb
  | succ m ih =>
    obtain ⟨h1,h2⟩ := ih k
    obtain ⟨h3,h4⟩ := ih (k+2^m)
    rw [show k+2^(m+1) = k+2^m+2^m by rw [pow_succ];omega,total,Nat.cast_add,pow_succ (2:ℝ) m]
    constructor <;> linarith only [h1,h2,h3,h4]

set_option maxHeartbeats 10000000 in
theorem anchor :
    (88951038969663228719366919472740899:ℝ)/10^34 ≤ harmonic 4096 ∧
    (harmonic 4096:ℝ) ≤ 88951038969663228719366919472744995/10^34 := by
  have a := total_spec 12 0
  have h : total 12 0 = 88951038969663228719366919472740899 := by decide +kernel
  rw [h] at a
  norm_num only [Nat.cast_ofNat, harmonic_zero, Rat.cast_zero, sub_zero,
     Nat.zero_add, Nat.reducePow] at a
  constructor <;> linarith only [a.1,a.2]
end
end HarmonicAudit
#print axioms HarmonicAudit.cross
#print axioms HarmonicAudit.anchor
