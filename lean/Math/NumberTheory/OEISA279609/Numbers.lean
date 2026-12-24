module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.NumberTheory.OEISA279609.ReverseCore

@[expose] public section

/-! # Certified logarithms and the first six differences -/

namespace A279609Numbers
open Real Finset A279609Converse A279609Certificate A279609Trace
open OMA.S_oeis_a279609
open ArithmeticFunction (sigma)

noncomputable def L (n : ℕ) (z : ℝ) := 2 * ∑ i ∈ range n, z^(2*i+1)/(2*(i:ℝ)+1)

theorem log_pair {x : ℝ} (hx : 1 ≤ x) (n : ℕ) :
    let z := (x-1)/(x+1)
    L n z ≤ log x ∧ log x ≤ L n z + 2*z^(2*n+1)/(1-z^2) := by
  let z := (x-1)/(x+1)
  have hp : 0 < x+1 := by linarith
  have h0 : 0 ≤ z := div_nonneg (sub_nonneg.mpr hx) hp.le
  have h1 : z < 1 := (div_lt_one hp).mpr (by linarith)
  have heq : (1+z)/(1-z) = x := by
    apply (div_eq_iff (sub_pos.mpr h1).ne').mpr
    dsimp [z]
    field_simp
    ring
  have hl := sum_range_le_log_div h0 h1 n
  have hu := log_div_le_sum_range_add h0 h1 n
  rw [heq] at hl hu
  change L n z ≤ log x ∧ log x ≤ L n z + 2*z^(2*n+1)/(1-z^2)
  unfold L
  rw [mul_div_assoc (2:ℝ) (z^(2*n+1))]
  constructor <;> linarith

set_option maxHeartbeats 1200000 in
theorem ln2 : (69314718055:ℝ)/10^11 < log 2 ∧ log 2 < (69314718057:ℝ)/10^11 := by
  have h := log_pair (x := 2) (by norm_num) 12
  norm_num [L, sum_range_succ] at h
  constructor <;> linarith

private theorem compare_logs (x y : ℕ) (hx : 0 < x) (hy : 0 < y)
    (h : 11541402 * y ≤ x * 10000000 ∧ x * 10000000 ≤ 11541403 * y) :
    log (11541402/10000000) + log y ≤ log x ∧
    log x ≤ log (11541403/10000000) + log y := by
  have hl : (11541402:ℝ) * y ≤ (x:ℝ) * 10000000 := by exact_mod_cast h.1
  have hu : (x:ℝ) * 10000000 ≤ (11541403:ℝ) * y := by exact_mod_cast h.2
  have hl' : (11541402:ℝ)/10000000 * y ≤ x := by linarith only [hl]
  have hu' : (x:ℝ) ≤ (11541403:ℝ)/10000000 * y := by linarith only [hu]
  have h₁ := log_le_log (by positivity) hl'
  have h₂ := log_le_log (by positivity) hu'
  rw [log_mul (by norm_num) (by positivity)] at h₁ h₂
  exact ⟨h₁,h₂⟩

set_option exponentiation.threshold 100000 in
theorem endpoint_log :
    (655878090:ℝ)/10000 < log endpoint ∧ log endpoint < (655878091:ℝ)/10000 := by
  have hv : 11541402 * (1 <<< 94623) ≤ endpoint * 10000000 ∧
      endpoint * 10000000 ≤ 11541403 * (1 <<< 94623) := by
    rw [endpoint,A279609Product.terminal_product]
    decide +kernel
  rw [Nat.one_shiftLeft] at hv
  obtain ⟨h₁,h₂⟩ := compare_logs endpoint (2^94623) endpoint_pos (by positivity) hv
  have hlog (k : ℕ) : log ((↑(2^k : ℕ)) : ℝ) = (k:ℝ)*log 2 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, log_pow]
  rw [hlog 94623] at h₁ h₂
  have a := (log_pair (x := 11541402/10000000) (by norm_num) 4).1
  have b := (log_pair (x := 11541403/10000000) (by norm_num) 4).2
  norm_num [L,sum_range_succ] at a b
  push_cast at h₁ h₂
  constructor <;> linarith only [a,b,h₁,h₂,ln2.1,ln2.2]

private noncomputable def E (x : ℝ) := ∑ i ∈ range 12, (x/8)^i / i.factorial
private noncomputable def R (x : ℝ) := (x/8)^12 * (12+1) / ((12).factorial * (12:ℝ))

private theorem exp_pair {x : ℝ} (hx : 1 ≤ x) (hx' : x ≤ 8) :
    E x ^ 8 ≤ exp x ∧ exp x ≤ (E x + R x)^8 := by
  have h : 0 ≤ x/8 := by linarith
  have h₁ : E x ≤ exp (x/8) := sum_le_exp_of_nonneg h _
  have h₂ : exp (x/8) ≤ E x + R x := by
    simpa [E,R] using exp_bound' h (by linarith) (show 0 < 12 by decide)
  have he : exp x = exp (x/8)^8 := by rw [← exp_nat_mul]; norm_num; ring
  rw [he]
  exact ⟨pow_le_pow_left₀ (by unfold E; positivity) h₁ _,
    pow_le_pow_left₀ (exp_pos _).le h₂ _⟩

private noncomputable def lo (k : ℕ) (x : ℝ) :=
  let w := x / 2^k
  k * ((69314718055:ℝ)/10^11) + L 7 ((w-1)/(w+1))
private noncomputable def hi (k : ℕ) (x : ℝ) :=
  let w := x / 2^k
  let z := (w-1)/(w+1)
  k * ((69314718057:ℝ)/10^11) + (L 7 z + 2*z^15/(1-z^2))

private theorem logs {k : ℕ} {x : ℝ} (h : 2^k ≤ x) :
    lo k x ≤ log x ∧ log x ≤ hi k x := by
  have hx := (show (0:ℝ) < 2^k by positivity).trans_le h
  obtain ⟨ha,hb⟩ := log_pair ((one_le_div (by positivity)).mpr h) 7
  rw [log_div hx.ne' (by positivity),log_pow] at ha hb
  have h1 := mul_le_mul_of_nonneg_left ln2.1.le (Nat.cast_nonneg (α:=ℝ) k)
  have h2 := mul_le_mul_of_nonneg_left ln2.2.le (Nat.cast_nonneg (α:=ℝ) k)
  unfold lo hi
  dsimp only
  norm_num only [show (2:ℕ)*7+1=15 by decide] at hb
  constructor <;> linarith only [ha,hb,h1,h2]

private theorem small {n k d : ℕ} {x y a b : ℝ} (hs : sigma 1 n = d)
    (h₁ : 1 ≤ x) (h₂ : 2^k ≤ x) (h₃ : y ≤ 8)
    (h : x ≤ (harmonic n : ℝ) ∧ (harmonic n : ℝ) ≤ y)
    (hp : 0 ≤ lo k x)
    (hl : a < x + (E x)^8 * lo k x - d)
    (hr : y + (E y + R y)^8 * hi k y - d < b) :
    a < D n ∧ D n < b := by
  have hxy := h.1.trans h.2
  have hx : 0 < x := by linarith
  have hlow := (logs h₂).1.trans (log_le_log hx h.1)
  have hupp := (log_le_log (hx.trans_le h.1) h.2).trans (logs (h₂.trans hxy)).2
  have he := (exp_pair h₁ (hxy.trans h₃)).1.trans (exp_le_exp.mpr h.1)
  have he' := (exp_le_exp.mpr h.2).trans (exp_pair (h₁.trans hxy) h₃).2
  unfold D B
  rw [hs]
  exact ⟨hl.trans_le (sub_le_sub (add_le_add h.1 (mul_le_mul he hlow hp (exp_pos _).le)) le_rfl),
    lt_of_le_of_lt (sub_le_sub (add_le_add h.2 (mul_le_mul he' hupp (hp.trans hlow)
      ((exp_pos _).le.trans he'))) le_rfl) hr⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem D2 : 31/100 < D 2 ∧ D 2 < 32/100 := by
  apply small (k := 0) (x := 15000000/10^7) (y := 15000001/10^7) (d := 3) (by decide +kernel)
  all_goals norm_num [lo, hi, E, R, L, sum_range_succ, Nat.factorial]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem D6 : 83/100 < D 6 ∧ D 6 < 84/100 := by
  apply small (k := 1) (x := 24500000/10^7) (y := 24500001/10^7) (d := 12) (by decide +kernel)
  all_goals norm_num [lo, hi, E, R, L, sum_range_succ, Nat.factorial]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem D12 : 32/100 < D 12 ∧ D 12 < 33/100 := by
  apply small (k := 1) (x := 31032106/10^7) (y := 31032107/10^7) (d := 28) (by decide +kernel)
  all_goals norm_num [lo, hi, E, R, L, sum_range_succ, Nat.factorial]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem D60 : 2 < D 60 ∧ D 60 < 3 := by
  apply small (k := 2) (x := 46798704/10^7) (y := 46798705/10^7) (d := 168) (by decide +kernel)
  all_goals norm_num [lo, hi, E, R, L, sum_range_succ, Nat.factorial]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem D120 : 6 < D 120 ∧ D 120 < 7 := by
  apply small (k := 2) (x := 53688682/10^7) (y := 53688683/10^7) (d := 360) (by decide +kernel)
  all_goals norm_num [lo, hi, E, R, L, sum_range_succ, Nat.factorial]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem D360 : 34 < D 360 ∧ D 360 < 35 := by
  apply small (k := 2) (x := 64647079/10^7) (y := 64647080/10^7) (d := 1170) (by decide +kernel)
  all_goals norm_num [lo, hi, E, R, L, sum_range_succ, Nat.factorial]

theorem initial_floors :
    F 2 = 0 ∧ F 6 = 0 ∧ F 12 = 0 ∧ F 60 = 2 ∧ F 120 = 6 ∧ F 360 = 34 := by
  have fl (n : ℕ) : F n = ⌊D n⌋ := floor_realGap n
  simp only [fl,Int.floor_eq_iff]
  norm_num only [Int.cast_ofNat,Int.cast_zero]
  rcases D2 with ⟨a,b⟩
  rcases D6 with ⟨c,d⟩
  rcases D12 with ⟨e,f⟩
  rcases D60 with ⟨g,h⟩
  rcases D120 with ⟨i,j⟩
  rcases D360 with ⟨l,m⟩
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,
    ⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

theorem drop : D 12 < D 6 := by linarith only [D12.2,D6.1]
theorem first_increase : D 2 < D 6 := by linarith only [D2.2,D6.1]

end A279609Numbers

#print axioms A279609Numbers.endpoint_log
#print axioms A279609Numbers.initial_floors
