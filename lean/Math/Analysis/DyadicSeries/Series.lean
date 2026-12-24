module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Analysis.DyadicSeries.ProfileSpec

-- Reorganized for Lean 4.35.0. See NOTICE for sources and credits.

@[expose] public section

/-!
# An explicit lower bound for MathOverflow 94143

Question by Hedonist, https://mathoverflow.net/questions/94143
For all positive natural s, the series converges and is at least log₂ s + 1/2.
The proof uses four consecutive terms near the dyadic scale of s and
ten certified intervals. No external calculation is required.
-/

noncomputable section
open Finset Real
namespace MO94143

lemma defect_unit (s l : ℕ) : 0 ≤ defect s l ∧ defect s l ≤ 1 := by
  have h₁ : (2 : ℝ)⁻¹ ^ l ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h₂ : 0 ≤ (2 : ℝ)⁻¹ ^ l := by positivity
  exact ⟨pow_nonneg (sub_nonneg.mpr h₁) s, pow_le_one₀ (sub_nonneg.mpr h₁)
    (sub_le_self _ h₂)⟩

lemma term_unit (s k : ℕ) : 0 ≤ term s k ∧ term s k ≤ 1 := by
  have h (l : ℕ) (_ : l ∈ Icc 1 k) : 0 ≤ 1 - defect s l :=
    sub_nonneg.mpr (defect_unit s l).2
  exact ⟨prod_nonneg h, prod_le_one₀ h (fun l _ => sub_le_self _ (defect_unit s l).1)⟩

@[simp] lemma term_zero (s : ℕ) : term s 0 = 1 := by simp [term]
lemma term_next (s k : ℕ) : term s (k+1) = term s k * (1 - defect s (k+1)) := by
  exact Finset.prod_Icc_succ_top (by omega : 1 ≤ k+1) (fun l => 1 - defect s l)

lemma defect_exp (s l : ℕ) : defect s l ≤ exp (-(s : ℝ)/2^l) := by
  have hu : (2 : ℝ)⁻¹ ^ l ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hh : 1 - (2 : ℝ)⁻¹ ^ l ≤ exp (-((2 : ℝ)⁻¹ ^ l)) := by
    linarith [Real.add_one_le_exp (-((2 : ℝ)⁻¹ ^ l))]
  unfold defect
  refine (pow_le_pow_left₀ (sub_nonneg.mpr hu) hh s).trans_eq ?_
  rw [← Real.exp_nat_mul, inv_pow]
  congr 1
  ring

lemma summable_terms {s : ℕ} (hs : 1 ≤ s) : Summable (term s) := by
  apply Summable.of_nonneg_of_le (fun k => (term_unit s k).1) _
    ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ (2 : ℝ)⁻¹) (by norm_num)).mul_left (s:ℝ))
  intro k
  cases k with
  | zero => simpa using (show (1:ℝ) ≤ s by exact_mod_cast hs)
  | succ k =>
    have h₁ : (2 : ℝ)⁻¹ ^ (k+1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h₂ := one_add_mul_le_pow (show -2 ≤ -((2:ℝ)⁻¹ ^ (k+1)) by linarith) s
    rw [term_next]
    refine (mul_le_of_le_one_left (sub_nonneg.mpr (defect_unit s (k+1)).2)
      (term_unit s k).2).trans ?_
    unfold defect
    rw [sub_eq_add_neg 1 ((2 : ℝ)⁻¹ ^ (k+1))]
    linarith

lemma two_mul_le_pow (j : ℕ) : 2*j ≤ 2^j := by
  cases j with
  | zero => norm_num
  | succ i =>
    have h := Nat.lt_two_pow_self (n := i)
    rw [pow_succ]
    omega

lemma gap_bound {s n k : ℕ} (hkn : k ≤ n) {q : ℝ}
    (hq : exp (-((s:ℝ)/2^n)/8) ≤ q) (hqu : q ≤ 1) :
    defect s k ≤ (q^16)^(n-k) := by
  have hn := (exp_pos _).le.trans hq
  have he : (-(s:ℝ) / 2^k) = (↑(8 * 2^(n-k) : ℕ) : ℝ) * (-((s:ℝ)/2^n)/8) := by
    push_cast
    have h : (2:ℝ)^n = 2^(n-k) * 2^k := by rw [← pow_add, Nat.sub_add_cancel hkn]
    rw [h]
    field_simp
  refine (defect_exp s k).trans ?_
  rw [he, exp_nat_mul]
  refine (pow_le_pow_left₀ (exp_pos _).le hq _).trans ?_
  rw [← pow_mul]
  exact pow_le_pow_of_le_one hn hqu (by have := two_mul_le_pow (n-k); omega)

lemma before (s n : ℕ) {a : ℝ} (ha : 0 ≤ a) (hau : a < 1)
    (h : ∀ i ≤ n, defect s i ≤ a^(n-i)) (k : ℕ) (hk : k ≤ n) :
    1 - a^(n-k)/(1-a) ≤ term s k := by
  induction k with
  | zero =>
    rw [term_zero]
    exact sub_le_self _ (div_nonneg (pow_nonneg ha _) (by linarith))
  | succ k ih =>
    have h₁ := ih (by omega)
    have ht := h (k+1) hk
    have he : n-k = (n-(k+1))+1 := by omega
    calc
      _ = 1 - a^(n-k)/(1-a) - a^(n-(k+1)) := by
        rw [he, pow_succ]
        have hpos : 0 < 1-a := by linarith
        field_simp
        ring
      _ ≤ term s k - defect s (k+1) := sub_le_sub h₁ ht
      _ ≤ _ := by
        rw [term_next]
        nlinarith [(term_unit s k).2, (defect_unit s (k+1)).1]

lemma geom_before {a : ℝ} (ha : 0 ≤ a) (hau : a < 1)
    {n k : ℕ} (hk : k ≤ n) :
    (∑ i ∈ range k, a^(n-i)) ≤ a^(n-k+1)/(1-a) := by
  induction k with
  | zero =>
    rw [sum_range_zero]
    exact div_nonneg (pow_nonneg ha _) (by linarith)
  | succ k ih =>
    rw [sum_range_succ, show n-(k+1)+1=n-k by omega]
    calc
      _ ≤ a^(n-k+1)/(1-a) + a^(n-k) := add_le_add_left (ih (by omega)) _
      _ = _ := by
        rw [pow_succ]
        have hpos : 0 < 1-a := by linarith
        field_simp; ring

lemma prefix_lower (s n : ℕ) {a : ℝ} (ha : 0 ≤ a) (hau : a < 1)
    (h : ∀ i ≤ n, defect s i ≤ a^(n-i)) :
    n - a/(1-a)^2 ≤ ∑ i ∈ range n, term s i := by
  have hg := geom_before ha hau (n := n) (k := n) le_rfl
  rw [Nat.sub_self, zero_add, pow_one] at hg
  refine le_trans ?_ (Finset.sum_le_sum (s := range n)
    (fun i hi => before s n ha hau h i (mem_range.mp hi).le))
  rw [Finset.sum_sub_distrib, Finset.sum_const, card_range, nsmul_eq_mul, mul_one]
  refine sub_le_sub le_rfl ?_
  calc
    _ = (∑ i ∈ range n, a^(n-i))/(1-a) := by simp only [div_eq_mul_inv, Finset.sum_mul]
    _ ≤ a/(1-a)/(1-a) := div_le_div_of_nonneg_right hg (by linarith)
    _ = _ := by
      have hpos : 0 < 1-a := by linarith
      field_simp

def four (q : ℝ) : ℝ :=
  (1 - q^16/(1-q^16)) * (1-q^8) * (1+(1-q^4)*(1+(1-q^2)*(1+(1-q)))) -
    q^16/(1-q^16)^2

lemma bridge {s k : ℕ} {p u : ℝ}
    (hp : p ≤ term s k) (hu : defect s (k+1) ≤ u) (hu1 : u ≤ 1) :
    p * (1-u) ≤ term s (k+1) := by
  rw [term_next]
  exact mul_le_mul hp (by linarith) (by linarith) (term_unit s k).1

lemma four_terms {s n : ℕ} (hs : 1 ≤ s) {q : ℝ} (hqn : 0 ≤ q) (hqu : q < 1)
    (hq : exp (-((s:ℝ)/2^n)/8) ≤ q) :
    (n:ℝ) + four q ≤ series s := by
  have ha : 0 ≤ q^16 := by positivity
  have hau : q^16 < 1 := pow_lt_one₀ hqn hqu (by decide)
  have hd (k : ℕ) (hk : k ≤ n) : defect s k ≤ (q^16)^(n-k) :=
    gap_bound hk hq hqu.le
  have hb := prefix_lower s n ha hau hd
  have hx (i d : ℕ) (hi : d * 2^i = 8) : defect s (n+i) ≤ q^d := by
    have he : -(s:ℝ)/2^(n+i) = (d:ℝ) * (-((s:ℝ)/2^n)/8) := by
      have hi' : (d:ℝ)*2^i = 8 := by exact_mod_cast hi
      rw [pow_add]
      field_simp
      linarith [congrArg (fun z : ℝ => z * (s : ℝ)) hi']
    refine (defect_exp s (n+i)).trans ?_
    rw [he, exp_nat_mul]
    exact pow_le_pow_left₀ (exp_pos _).le hq d
  have hn : (1 - q^16/(1-q^16)) * (1-q^8) ≤ term s n := by
    have hum : q^8 ≤ 1 := pow_le_one₀ hqn hqu.le
    have h₀ : defect s n ≤ q^8 := hx 0 8 (by decide)
    cases n with
    | zero =>
      rw [term_zero]
      exact (mul_le_of_le_one_left (sub_nonneg.mpr hum)
        (sub_le_self 1 (div_nonneg ha (by linarith)))).trans (sub_le_self _ (by positivity))
    | succ k =>
      apply bridge _ h₀ hum
      simpa using before s (k+1) ha hau hd k (by omega)
  have hn₁ := bridge hn (hx 1 4 (by decide)) (pow_le_one₀ hqn hqu.le)
  have hn₂ := bridge hn₁ (hx 2 2 (by decide)) (pow_le_one₀ hqn hqu.le)
  have hx₃ : defect s (n+3) ≤ q := by simpa using hx 3 1 (by decide)
  have hn₃ := bridge hn₂ hx₃ hqu.le
  refine le_trans ?_ ((summable_terms hs).sum_le_tsum (range (n+4))
    (fun i _ => (term_unit s i).1))
  rw [sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ]
  unfold four
  exact le_trans (le_of_eq (by ring))
    (add_le_add (add_le_add (add_le_add (add_le_add hb hn) hn₁) hn₂) hn₃)

lemma exp_cert {x a q : ℝ} (ha : 0 ≤ a) (hax : a ≤ x)
    (hc : (1+(a/128))⁻¹ ^ 16 ≤ q) : exp (-x/8) ≤ q := by
  refine le_trans ?_ hc
  have hh : (1+a/128) ≤ exp (a/128) := by
    linarith [Real.add_one_le_exp (a/128)]
  have hi : exp (-(a/128)) ≤ (1+a/128)⁻¹ := by
    rw [exp_neg]
    simpa only [one_div] using one_div_le_one_div_of_le (by positivity) hh
  refine le_trans ?_ (pow_le_pow_left₀ (exp_pos _).le hi 16)
  rw [← exp_nat_mul, exp_le_exp]
  norm_num
  linarith

lemma log_cert {s n : ℕ} (hs : 1 ≤ s) {b : ℝ} (k : ℕ)
    (hx : (s:ℝ)/2^n ≤ b) (hb : b^10 ≤ (2:ℝ)^k) :
    log s / log 2 ≤ (n:ℝ) + k/10 := by
  have hs' : (0:ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have h₀ : 0 < (s:ℝ)/2^n := by positivity
  have h := Real.log_le_log (pow_pos h₀ 10)
    ((pow_le_pow_left₀ h₀.le hx 10).trans hb)
  rw [Real.log_pow, Real.log_pow, Real.log_div hs'.ne' (by positivity), Real.log_pow] at h
  apply (div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))).mpr
  norm_num at h
  linarith

lemma on_interval {s n : ℕ} (hs : 1 ≤ s) (a b q : ℝ) (k : ℕ)
    (hL : a ≤ (s:ℝ)/2^n) (hR : (s:ℝ)/2^n ≤ b)
    (h₀ : 0 ≤ a) (h₁ : 0 ≤ q) (h₂ : q < 1)
    (he : (1+(a/128))⁻¹ ^ 16 ≤ q)
    (hb : b^10 ≤ (2:ℝ)^k) (hf : (k:ℝ)/10 + 1/2 ≤ four q) :
    log s / log 2 + 1/2 ≤ series s := by
  have hx := exp_cert h₀ hL he
  have hy := four_terms (n := n) hs h₁ h₂ hx
  have hz := log_cert hs k hR hb
  linarith

set_option maxHeartbeats 1800000 in
/-- A quantitative bound for every positive integer parameter in MO 94143. -/
theorem all_positive (s : ℕ) (hs : 1 ≤ s) :
    log s / log 2 + 1/2 ≤ series s := by
  let n := Nat.log 2 s
  let x := (s:ℝ)/2^n
  have h0 : 1 ≤ x := by
    apply (one_le_div (by positivity : (0:ℝ)<2^n)).mpr
    exact_mod_cast (Nat.pow_log_le_self 2 (show s ≠ 0 by omega))
  have hu : x ≤ 2 := by
    apply (div_le_iff₀ (by positivity : (0:ℝ)<2^n)).mpr
    rw [mul_comm, ← pow_succ]
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) s).le
  by_cases h1 : x ≤ 1071/1000
  · apply on_interval (n := n) hs (1) (1071/1000) (8830/10000) 1
      h0 h1 <;> norm_num [four]
  by_cases h2 : x ≤ 1148/1000
  · apply on_interval (n := n) hs (1071/1000) (1148/1000) (8752/10000) 2
      (le_of_not_ge h1) h2 <;> norm_num [four]
  by_cases h3 : x ≤ 1231/1000
  · apply on_interval (n := n) hs (1148/1000) (1231/1000) (8669/10000) 3
      (le_of_not_ge h2) h3 <;> norm_num [four]
  by_cases h4 : x ≤ 1319/1000
  · apply on_interval (n := n) hs (1231/1000) (1319/1000) (8581/10000) 4
      (le_of_not_ge h3) h4 <;> norm_num [four]
  by_cases h5 : x ≤ 1414/1000
  · apply on_interval (n := n) hs (1319/1000) (1414/1000) (8488/10000) 5
      (le_of_not_ge h4) h5 <;> norm_num [four]
  by_cases h6 : x ≤ 1515/1000
  · apply on_interval (n := n) hs (1414/1000) (1515/1000) (8389/10000) 6
      (le_of_not_ge h5) h6 <;> norm_num [four]
  by_cases h7 : x ≤ 1624/1000
  · apply on_interval (n := n) hs (1515/1000) (1624/1000) (8284/10000) 7
      (le_of_not_ge h6) h7 <;> norm_num [four]
  by_cases h8 : x ≤ 1741/1000
  · apply on_interval (n := n) hs (1624/1000) (1741/1000) (8174/10000) 8
      (le_of_not_ge h7) h8 <;> norm_num [four]
  by_cases h9 : x ≤ 1866/1000
  · apply on_interval (n := n) hs (1741/1000) (1866/1000) (8057/10000) 9
      (le_of_not_ge h8) h9 <;> norm_num [four]
  apply on_interval (n := n) hs (1866/1000) (2) (7933/10000) 10
    (le_of_not_ge h9) hu <;> norm_num [four]

/-- Statement in the original product notation. -/
theorem mo94143 (s : ℕ) (hs : 1 ≤ s) :
    Summable (fun k : ℕ => ∏ l ∈ Finset.Icc 1 k, (1 - (1 - (2:ℝ)⁻¹ ^ l)^s)) ∧
    Real.log s / Real.log 2 + 1/2 ≤
      ∑' k : ℕ, ∏ l ∈ Finset.Icc 1 k, (1 - (1 - (2:ℝ)⁻¹ ^ l)^s) :=
  ⟨summable_terms hs, all_positive s hs⟩

end MO94143
end
