module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.NumberTheory.OEISA279609.Intervals

@[expose] public section

/-! # Soundness of directed rounding and of the two comparison tests -/
namespace A279609Rounding
open Real A279609Converse A279609Certificate OMA.S_oeis_a279609 A279609Replay
open ArithmeticFunction (sigma isMultiplicative_sigma)

structure Holds (Q : ℝ) (l u : ℤ) (x : ℝ) : Prop where
  lo : (l:ℝ) / Q ≤ x
  hi : x ≤ (u:ℝ) / Q

variable {Q x y : ℝ} {a b c d : ℤ}

theorem rounded (h : 0 < Q) {l u : ℝ} (hl : l ≤ x) (hu : x ≤ u) :
    Holds Q ⌊Q*l⌋ ⌈Q*u⌉ x := by
  constructor
  · exact (div_le_iff₀ h).mpr ((Int.floor_le _).trans (by rw [mul_comm x]; gcongr))
  · exact (le_div_iff₀ h).mpr ((by rw [mul_comm x]; gcongr : x*Q ≤ Q*u).trans (Int.le_ceil _))

theorem add (hx : Holds Q a b x) (hy : Holds Q c d y) :
    Holds Q (a+c) (b+d) (x+y) := by
  constructor
  · rw [Int.cast_add,add_div]; exact add_le_add hx.lo hy.lo
  · rw [Int.cast_add,add_div]; exact add_le_add hx.hi hy.hi

theorem sub (hx : Holds Q a b x) (hy : Holds Q c d y) :
    Holds Q (a-d) (b-c) (x-y) := by
  constructor
  · rw [Int.cast_sub,sub_div]; exact sub_le_sub hx.lo hy.hi
  · rw [Int.cast_sub,sub_div]; exact sub_le_sub hx.hi hy.lo

theorem scale (h : 0 < Q) (hx : Holds Q a b x) {r : ℝ} (hr : 0 ≤ r) :
    Holds Q ⌊(a:ℝ)*r⌋ ⌈(b:ℝ)*r⌉ (x*r) := by
  have ht := rounded h (mul_le_mul_of_nonneg_right hx.lo hr) (mul_le_mul_of_nonneg_right hx.hi hr)
  rwa [← mul_assoc, mul_div_cancel₀ _ h.ne',← mul_assoc, mul_div_cancel₀ _ h.ne'] at ht

theorem product (h : 0 < Q) (hx : Holds Q a b x) (hy : Holds Q c d y)
    (ha : 0 ≤ a) (hc : 0 ≤ c) :
    Holds Q ⌊(a:ℝ)*c/Q⌋ ⌈(b:ℝ)*d/Q⌉ (x*y) := by
  have hp : 0 ≤ (a:ℝ)/Q := by positivity
  have hp' : 0 ≤ (c:ℝ)/Q := by positivity
  have ht := rounded h (mul_le_mul hx.lo hy.lo hp' (hp.trans hx.lo))
    (mul_le_mul hx.hi hy.hi (hp'.trans hy.lo) ((hp.trans hx.lo).trans hx.hi))
  rwa [show Q*((a:ℝ)/Q*(c/Q)) = a*c/Q by field_simp,
    show Q*((b:ℝ)/Q*(d/Q)) = b*d/Q by field_simp] at ht

theorem quotient (h : 0 < Q) (hx : Holds Q a b x) (hy : Holds Q c d y)
    (ha : 0 ≤ a) (hc : 0 < c) :
    Holds Q ⌊Q*a/d⌋ ⌈Q*b/c⌉ (x/y) := by
  have hp : 0 ≤ (a:ℝ)/Q := by positivity
  have hp' : 0 < (c:ℝ)/Q := by positivity
  have ht := rounded h (div_le_div₀ (hp.trans hx.lo) hx.lo (hp'.trans_le hy.lo) hy.hi)
    (div_le_div₀ ((hp.trans hx.lo).trans hx.hi) hx.hi hp' hy.lo)
  rwa [div_div_div_cancel_right₀ h.ne',div_div_div_cancel_right₀ h.ne',
    ← mul_div_assoc,← mul_div_assoc] at ht

/-- The update at a prime, including the divisibility needed for exact division. -/
theorem update {n p : ℕ} (hn : 0 < n) (hp : p.Prime) :
    let g := geom p (n.factorization p)
    g ∣ sigma 1 n ∧ sigma 1 n / g * (p*g+1) = sigma 1 (n*p) ∧
      geom p ((n*p).factorization p) = p*g+1 := by
  dsimp only
  refine ⟨?_,sigma_update hn hp rfl,?_⟩
  · refine ⟨sigma 1 (ordCompl[p] n),?_⟩
    rw [geom_eq hp,← isMultiplicative_sigma.map_mul_of_coprime
      ((Nat.coprime_ordCompl hp hn.ne').pow_left _),Nat.ordProj_mul_ordCompl_eq_self]
  · rw [Nat.factorization_mul hn.ne' hp.ne_zero,Finsupp.add_apply,hp.factorization]
    simp [geom]

theorem strict_test {n p : ℕ} (hn : 0 < n) (hp : 0 < p)
    (hu : D n / n ≤ x) (hl : y ≤ D (n*p) / ((n*p:ℕ):ℝ))
    (h : 0 < y - x/p) : D n < D (n*p) := by
  have hh := (div_le_div_of_nonneg_right hu (by positivity : (0:ℝ) ≤ p)).trans_lt
    ((sub_pos.mp h).trans_le hl)
  rw [div_div, Nat.cast_mul] at hh
  exact (div_lt_div_iff_of_pos_right (by positivity)).mp hh

theorem fallback {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hu : D n / n ≤ x) (hl : y ≤ D m / m) (h : ⌊(n:ℝ)*x⌋ ≤ ⌊(m:ℝ)*y⌋) : F n ≤ F m := by
  rw [floor_realGap,floor_realGap]
  rw [mul_comm, mul_comm (m:ℝ)] at h
  exact (Int.floor_mono ((div_le_iff₀ (Nat.cast_pos.mpr hn)).mp hu)).trans
    (h.trans (Int.floor_mono ((le_div_iff₀ (Nat.cast_pos.mpr hm)).mp hl)))


theorem log_split {a b : ℕ} (hb : 0 < b) {j : ℕ}
    (hl : b * 2^j ≤ a) (hu : a < b * 2^(j+1)) :
    let w := (a:ℝ) / (b * 2^j)
    1 ≤ w ∧ w ≤ 2 ∧ 0 ≤ (w-1)/(w+1) ∧ (w-1)/(w+1) ≤ 1/3 ∧
    log ((a:ℝ)/b) = j * log 2 + log w := by
  have ha : 0 < a := lt_of_lt_of_le (by positivity) hl
  let w := (a:ℝ) / (b * 2^j)
  have h₁ : 1 ≤ w := (one_le_div (by positivity)).mpr (by exact_mod_cast hl)
  have h₂ : w ≤ 2 := by
    apply (div_le_iff₀ (by positivity)).mpr
    rw [pow_succ,← mul_assoc,mul_comm _ 2] at hu
    exact_mod_cast hu.le
  refine ⟨h₁,h₂,div_nonneg (by linarith) (by linarith),
    (div_le_iff₀ (by linarith)).mpr (by linarith),?_⟩
  rw [log_div (by positivity) (by positivity),log_div (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_pow]
  ring

theorem exp_four_squares (x : ℝ) : ((((exp (x/16))^2)^2)^2)^2 = exp x := by
  rw [← pow_mul,← pow_mul,← pow_mul,← exp_nat_mul]
  norm_num
  ring_nf

end A279609Rounding
#print axioms A279609Rounding.quotient
#print axioms A279609Rounding.update
#print axioms A279609Rounding.strict_test
#print axioms A279609Rounding.fallback
