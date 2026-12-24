module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.NumberTheory.OEISA279609.Numbers

@[expose] public section

/-! # The analytic enclosures of Section 7 -/
namespace A279609Intervals
open Real Finset A279609Numbers A279609Certificate

/-- Keep the denominator of the first omitted term in the geometric tail. -/
theorem log_remainder {z : ℝ} (hz : 0 ≤ z) (hz1 : z < 1) (n : ℕ) :
    0 ≤ log ((1+z)/(1-z)) - L n z ∧
    log ((1+z)/(1-z)) - L n z ≤
      2*z^(2*n+1)/((2*(n:ℝ)+1)*(1-z^2)) := by
  have ht := hasSum_log_sub_log_of_abs_lt_one (by rwa [abs_of_nonneg hz])
  have hd : 0 < 1-z := by linarith
  rw [← log_div (by positivity) hd.ne'] at ht
  have hf := (hasSum_nat_add_iff' n).mpr ht
  have hid : (∑ k ∈ range n, 2 * (1/(2*(k:ℝ)+1)) * z^(2*k+1)) = L n z := by
    unfold L
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hid] at hf
  constructor
  · exact sub_nonneg.mpr (by unfold L; linarith only [sum_range_le_log_div hz hz1 n])
  · have hg := (hasSum_geometric_of_lt_one (sq_nonneg z)
      (by nlinarith : z^2 < 1)).mul_left (2*z^(2*n+1)/(2*(n:ℝ)+1))
    rw [div_mul_eq_div_div, div_eq_mul_inv _ (1-z^2)]
    refine hasSum_le ?_ hf hg
    intro i
    simp only [Nat.cast_add]
    rw [show 2*(i+n)+1 = 2*n+1+2*i by omega, pow_add, pow_mul]
    calc
      _ = 2*z^(2*n+1)/(2*((i:ℝ)+n)+1) * (z^2)^i := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact div_le_div_of_nonneg_left (by positivity) (by positivity)
          (by linarith only [Nat.cast_nonneg (α:=ℝ) i])

theorem equation16 {z : ℝ} (hz : 0 ≤ z) (hu : z ≤ 1/3) :
    0 ≤ log ((1+z)/(1-z)) - L 40 z ∧
    log ((1+z)/(1-z)) - L 40 z ≤ 2*z^81/(81*(1-z^2)) ∧
    2*z^81/(81*(1-z^2)) ≤ 9/(4*81*3^81) ∧
    (9:ℝ)/(4*81*3^81) < 1/2^96 := by
  have h := log_remainder hz (by linarith) 40
  norm_num only [Nat.cast_ofNat, Nat.reduceMul, Nat.reduceAdd, show (2:ℝ)*40+1 = 81 by norm_num] at h
  refine ⟨h.1,h.2,?_,by norm_num⟩
  have h₂ := pow_le_pow_left₀ hz hu 2
  calc
    _ ≤ 2*(1/3:ℝ)^81/(81*(1-(1/3:ℝ)^2)) := by
      exact div_le_div₀ (by positivity) (by gcongr) (by norm_num) (by linarith)
    _ = _ := by norm_num

theorem exponential_remainder {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 16) :
    let t := x/16
    let S := ∑ i ∈ range 33, t^i / i.factorial
    0 ≤ exp t - S ∧ exp t - S ≤ (1/(33:ℕ).factorial)/(1-1/34) ∧
    (1/(33:ℕ).factorial)/(1-1/34:ℝ) < 2/(33:ℕ).factorial ∧
    (2:ℝ)/(33:ℕ).factorial < 1/2^96 := by
  let t := x/16
  have ht : 0 ≤ t := by unfold t; positivity
  have ht1 : t ≤ 1 := by unfold t; linarith
  have h := exp_bound' ht ht1 (show 0 < 33 by decide)
  have hp : t^33 ≤ 1 := by simpa using pow_le_pow_left₀ ht ht1 33
  refine ⟨sub_nonneg.mpr (sum_le_exp_of_nonneg ht 33),?_,by norm_num [Nat.factorial],
    by norm_num [Nat.factorial]⟩
  change exp t - ∑ i ∈ range 33, t^i / i.factorial ≤ _
  norm_num [Nat.factorial] at h ⊢
  linarith only [h,hp]

theorem equation6 {k : ℕ} (hk : 0 < k) :
    ∃ ρ : ℝ, (harmonic k:ℝ) = log k + eulerMascheroniConstant + ρ ∧ 0 ≤ ρ ∧
      ρ ≤ log (1+1/(k:ℝ)) ∧ log (1+1/(k:ℝ)) ≤ exp (-log k) := by
  have hp : (0:ℝ)<k := by exact_mod_cast hk
  obtain ⟨hl,hu⟩ := gamma_between_harmonics hk
  refine ⟨(harmonic k:ℝ)-log k-eulerMascheroniConstant, by ring, sub_nonneg.mpr hu, ?_,?_⟩
  · rw [show 1+1/(k:ℝ) = (k+1:ℝ)/k by field_simp, log_div (by positivity) hp.ne']
    linarith
  · rw [exp_neg, exp_log hp]
    simpa [one_div] using log_le_sub_one_of_pos (by positivity : (0:ℝ) < 1+1/(k:ℝ))

/-- Rational numerical estimates used on the first page of the derivative proof. -/
theorem constants :
    (4058:ℝ)/1000 < harmonic 32 ∧
    33 < ∑ i ∈ range 13, (3497/1000:ℝ)^i/i.factorial ∧
    (56:ℝ)/100 < eulerMascheroniConstant ∧ eulerMascheroniConstant < 1 ∧
    (56:ℝ)/81 < log 2 ∧
    log 2 ≤ 56/81 + 2/(5*3^5*(1-1/9)) ∧
    (56:ℝ)/81 + 2/(5*3^5*(1-1/9)) < 695/1000 := by
  obtain ⟨hl,hu⟩ := A279609Replay.gamma_bounds
  exact ⟨by norm_num,by norm_num [sum_range_succ,Nat.factorial],by linarith,by linarith,
    by linarith [ln2.1], by linarith [ln2.2], by norm_num⟩

theorem elementary_bounds {s : ℝ} (h : 10 ≤ s) :
    s+1+log s+1/s ≤ 4*s ∧ 4*s^2 ≤ s^4/24 ∧ s^4/24 ≤ exp s ∧
    (100 ≤ s → 100*s^2 ≤ s^4/24) := by
  have hp : 0 < s := by linarith
  have hinv : 1/s ≤ 1 := (div_le_one hp).mpr (by linarith)
  have hsum := sum_le_exp_of_nonneg hp.le 5
  have hterm : s^4 / (4 : ℕ).factorial ≤ exp s := by
    refine le_trans ?_ hsum
    exact Finset.single_le_sum (f := fun i : ℕ => s^i / i.factorial)
      (fun _ _ => by positivity) (show 4 ∈ range 5 by decide)
  have hsq : 100 ≤ s^2 := by nlinarith
  refine ⟨by linarith [log_le_sub_one_of_pos hp],
    by nlinarith [mul_nonneg (sub_nonneg.mpr hsq) (sq_nonneg s)],
    by simpa [Nat.factorial] using hterm,?_⟩
  intro hl
  have hsq' : 10000 ≤ s^2 := by nlinarith
  nlinarith [mul_nonneg (sub_nonneg.mpr hsq') (sq_nonneg s)]

end A279609Intervals

#print axioms A279609Intervals.equation16
#print axioms A279609Intervals.exponential_remainder
#print axioms A279609Intervals.equation6
