module

-- Math collection. Rebased project imports. See notices/sources.json.
public import Math.NumberTheory.OEISA279609.HarmonicAudit

/-! Certified rational comparisons for log, exp and Hₙ−log n.
All computational premises are decidable over ℚ. -/
@[expose] public section
namespace HarmonicAudit
open Real Finset
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

def y (x : ℚ) := (x-1)/(x+1)
def lower (x : ℚ) := 2 * ∑ i ∈ range 28, y x ^ (2*i+1)/(2*(i:ℚ)+1)
def upper (x : ℚ) := lower x + 2 * y x ^ 57/(1 - y x ^ 2)
def logL (x : ℚ) (k : ℕ) := k*lower 2 + lower (x/2^k)
def logU (x : ℚ) (k : ℕ) := k*upper 2 + upper (x/2^k)
def expL (x : ℚ) := ∑ i ∈ range 27, x^i/(i.factorial:ℚ)
def expU (x : ℚ) := expL x + x^27 * 28 / ((27).factorial*27:ℚ)
def uq (x : ℚ) := x/2 - x^2/12 + x^4/120
def lq (x : ℚ) := uq x - x^6/252

theorem logBasic {x : ℚ} (hx : 1 ≤ x) :
    (lower x : ℝ) ≤ log x ∧ log (x:ℝ) ≤ upper x := by
  have hx' : (1:ℝ) ≤ x := by exact_mod_cast hx
  have gp : 0 < (x:ℝ)+1 := by linarith
  let z := (y x:ℝ)
  have hz : z = ((x:ℝ)-1)/(x+1) := by simp [z,y]
  have h0 : 0 ≤ z := by rw [hz];exact div_nonneg (by linarith) gp.le
  have h1 : z < 1 := by rw [hz];exact (div_lt_one gp).mpr (by linarith)
  have he : (1+z)/(1-z) = (x:ℝ) := by
    apply (div_eq_iff (sub_pos.mpr h1).ne').mpr
    rw [hz]
    field_simp
    ring
  have hl := sum_range_le_log_div h0 h1 28
  have hu := log_div_le_sum_range_add h0 h1 28
  rw [he] at hl hu
  rw [show (2:ℕ)*28+1=57 by decide] at hu
  unfold upper lower
  push_cast
  change 2 * (∑ i ∈ range 28, z ^ (2*i+1)/(2*(i:ℝ)+1)) ≤ log (x:ℝ) ∧
    log (x:ℝ) ≤ 2 * (∑ i ∈ range 28, z ^ (2*i+1)/(2*(i:ℝ)+1)) + 2 * z ^ 57/(1-z^2)
  rw [mul_div_assoc (2:ℝ) (z^57)]
  constructor <;> linarith only [hl,hu]

theorem logInterval {x : ℚ} {k : ℕ} (hx : 2^k ≤ x) :
    (logL x k : ℝ) ≤ log x ∧ log (x:ℝ) ≤ logU x k := by
  have hp : 0 < x := lt_of_lt_of_le (by positivity) hx
  have hx' : (0:ℝ) < x := by exact_mod_cast hp
  obtain ⟨hl,hu⟩ := logBasic ((one_le_div (by positivity)).mpr hx)
  have h2 := logBasic (x:=2) (by norm_num)
  have a := mul_le_mul_of_nonneg_left h2.1 (Nat.cast_nonneg (α:=ℝ) k)
  have b := mul_le_mul_of_nonneg_left h2.2 (Nat.cast_nonneg (α:=ℝ) k)
  rw [Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat,log_div hx'.ne' (by positivity),log_pow] at hl hu
  rw [Rat.cast_ofNat] at a b
  unfold logL logU
  rw [Rat.cast_add,Rat.cast_mul,Rat.cast_natCast,Rat.cast_add,Rat.cast_mul,Rat.cast_natCast]
  constructor <;> linarith only [hl,hu,a,b]

theorem expInterval {x : ℚ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    (expL x : ℝ) ≤ exp x ∧ exp (x:ℝ) ≤ expU x := by
  have ha : (0:ℝ) ≤ x := by exact_mod_cast h0
  have hb : (x:ℝ) ≤ 1 := by exact_mod_cast h1
  unfold expU expL
  push_cast
  exact ⟨sum_le_exp_of_nonneg ha 27, by simpa only [Nat.cast_ofNat,
    (show (27:ℝ)+1 = 28 by norm_num)] using exp_bound' ha hb (show 0 < 27 by decide)⟩

def baseL : ℚ := 57721566490153286060651/10^23
def baseU : ℚ := 57721566490153286060652/10^23

theorem reference :
    (baseL:ℝ) ≤ shift U 4096 ∧ shift L 4096 ≤ (baseU:ℝ) := by
  have r := logInterval (x:=4096) (k:=12) (by norm_num)
  have l : baseL ≤ 88951038969663228719366919472740899/10^34 -
      logU 4096 12 - uq (1/4096) := by decide +kernel
  have u : 88951038969663228719366919472744995/10^34 -
      logL 4096 12 - lq (1/4096) ≤ baseU := by decide +kernel
  have hl := (Rat.cast_le (K:=ℝ)).mpr l
  have hu := (Rat.cast_le (K:=ℝ)).mpr u
  unfold lq at hu
  unfold uq at hl hu
  unfold shift L U
  push_cast at hl hu r ⊢
  constructor
  · exact hl.trans (sub_le_sub (sub_le_sub anchor.1 r.2) le_rfl)
  · exact le_trans (sub_le_sub (sub_le_sub anchor.2 r.1) le_rfl) hu

theorem relative {n : ℕ} (hn : 0 < n) :
    ((baseL+lq (1/n) : ℚ):ℝ) ≤ (harmonic n : ℝ)-log n ∧
    (harmonic n : ℝ)-log n ≤ ((baseU+uq (1/n) : ℚ):ℝ) := by
  have a := reference.1.trans (cross 4096 n (by decide) hn)
  have b := (cross n 4096 hn (by decide)).trans reference.2
  unfold shift L U at a
  unfold shift U at b
  unfold lq uq
  push_cast
  exact ⟨le_sub_iff_add_le.mp a,sub_le_iff_le_add.mp b⟩

end
end HarmonicAudit
#print axioms HarmonicAudit.logInterval
#print axioms HarmonicAudit.expInterval
#print axioms HarmonicAudit.relative
