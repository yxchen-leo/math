module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.NumberTheory.OEISA279609.Enumeration
public import Math.NumberTheory.OEISA279609.ReverseEndpoints

@[expose] public section

/-! # Prime layers, maximizers and ties -/
namespace A279609Layers
open Real Set Filter Finset OMA.S_oeis_a279609 A279609Converse
open CA279609 A279609Certificate A279609StepProof A279609Enumeration
open ArithmeticFunction (sigma sigma_one_apply_prime_pow)

/-- The paper numbers the first layer 1, whereas rate starts at 0. -/
theorem equation7 {p : ℕ} (hp : p.Prime) (a : ℕ) :
    rate p a = log (1 + 1 / ∑ j ∈ range (a+1), (p:ℝ)^(j+1)) / log p := by
  rw [rate_formula hp, sigma_one_apply_prime_pow hp]
  push_cast
  simp_rw [pow_succ',← Finset.mul_sum]

private theorem expand {n : ℕ} (hn : n ≠ 0) (e : ℝ) :
    score e n = ∑ p ∈ n.primeFactors, score e (p^n.factorization p) := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => contradiction
  | one => simp [score,height]
  | prime_pow p a hp ha =>
    rw [Nat.primeFactors_prime_pow ha.ne' hp,Finset.sum_singleton,hp.factorization_pow]
    simp
  | coprime u v hu hv hc ih jh =>
    have hu0 : 0 < u := by omega
    have hv0 : 0 < v := by omega
    have hprod : score e (u*v) = score e u + score e v := by
      unfold score
      rw [height_mul hu0 hv0 hc,Nat.cast_mul,log_mul (by positivity) (by positivity)]
      ring
    rw [hprod,ih hu0.ne',jh hv0.ne',Nat.primeFactors_mul hu0.ne' hv0.ne',
      Finset.sum_union hc.disjoint_primeFactors,Nat.factorization_mul_of_coprime hc]
    congr 1
    · apply Finset.sum_congr rfl
      intro p hp
      have h : p ∉ v.factorization.support := Finset.disjoint_left.mp hc.disjoint_primeFactors hp
      rw [Finsupp.add_apply,Finsupp.notMem_support_iff.mp h,add_zero]
    · apply Finset.sum_congr rfl
      intro p hp
      have h : p ∉ u.factorization.support := Finset.disjoint_right.mp hc.disjoint_primeFactors hp
      rw [Finsupp.add_apply,Finsupp.notMem_support_iff.mp h,zero_add]

theorem layer_sum {p : ℕ} (hp : p.Prime) (a : ℕ) (e : ℝ) :
    score e (p^a) = ∑ j ∈ range a, (rate p j-e)*log p := by
  have h (j : ℕ) : (rate p j-e)*log p = score e (p^(j+1))-score e (p^j) := by
    simpa only [mul_one] using (score_step hp (by decide : 0 < 1) (Nat.coprime_one_right _) e j).symm
  simp_rw [h]
  rw [Finset.sum_range_sub (fun i => score e (p^i))]
  simp [score,height]

theorem equation8 {n : ℕ} (hn : 1 < n) (e : ℝ) :
    log ((sigma 1 n:ℝ)/n) - e*log n =
      ∑ p ∈ n.primeFactors, ∑ j ∈ range (n.factorization p), (rate p j-e)*log p := by
  have hp : 0 < n := by omega
  rw [log_div (by positivity) (by positivity)]
  change score e n = _
  rw [expand hp.ne']
  apply Finset.sum_congr rfl
  intro p h
  exact layer_sum (Nat.mem_primeFactors.mp h).1 _ _

theorem rate_strict {p : ℕ} (hp : p.Prime) : StrictAnti (rate p) := by
  apply strictAnti_nat_of_succ_lt
  intro a
  rw [rate_formula hp,rate_formula hp]
  apply div_lt_div_of_pos_right _ (log_pos (by exact_mod_cast hp.one_lt))
  have hp0 := hp.pos
  apply log_lt_log (by positivity)
  apply add_lt_add_right
  apply one_div_lt_one_div_of_lt (by positivity)
  apply mul_lt_mul_of_pos_left _ (by positivity)
  have h : sigma 1 (p^a) < sigma 1 (p^(a+1)) := by
    rw [sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hp, Finset.sum_range_succ _ (a+1)]
    exact Nat.lt_add_of_pos_right (by positivity)
  exact_mod_cast h

theorem rate_first {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    rate q 0 < rate p 0 := by
  have h : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have hl : (p:ℝ) < q := by exact_mod_cast hpq
  have hp0 := zero_lt_one.trans h
  have hh := log_lt_log hp0 hl
  have htop := log_lt_log (by positivity : (0:ℝ)<1+1/(q:ℝ))
    (add_lt_add_right (one_div_lt_one_div_of_lt hp0 hl) 1)
  simp only [rate_formula hp,rate_formula hq,pow_zero,ArithmeticFunction.sigma_one,Nat.cast_one,mul_one]
  exact (div_lt_div_of_pos_right htop ((log_pos h).trans hh)).trans_le
    (div_le_div_of_nonneg_left (log_nonneg (by have := one_div_pos.mpr hp0; linarith)) (log_pos h) hh.le)

theorem rate_limit {p : ℕ} (hp : p.Prime) :
    Tendsto (rate p) atTop (nhds 0) := by
  have hp0 := hp.pos
  have h₀ : Tendsto (fun a : ℕ => (p:ℝ) * sigma 1 (p^a)) atTop atTop := by
    refine tendsto_atTop_mono ?_ (tendsto_pow_atTop_atTop_of_one_lt
      (show (1:ℝ) < p by exact_mod_cast hp.one_lt))
    intro a
    have h : p^a ≤ sigma 1 (p^a) := by
      rw [sigma_one_apply_prime_pow hp, Finset.sum_range_succ]
      omega
    exact (show (p:ℝ)^a ≤ (sigma 1 (p^a):ℝ) by exact_mod_cast h).trans
      (le_mul_of_one_le_left (by positivity) (by exact_mod_cast hp.one_le))
  have h := (tendsto_const_nhds (x := (1:ℝ))).add (h₀.const_div_atTop 1)
  have hlog := (h.log (by norm_num)).div_const (log p)
  simpa [funext (rate_formula hp)] using hlog

/-- At a given positive parameter there are finitely many nonnegative contributions. -/
theorem finite_layers {e : ℝ} (he : 0 < e) :
    Set.Finite {x : ℕ × ℕ | x.1.Prime ∧ e ≤ rate x.1 x.2} := by
  have ht : 0 < log 2 := log_pos (by norm_num)
  obtain ⟨N,hN⟩ := exists_nat_gt (1/(e*log 2))
  apply ((Set.finite_Iic N).prod (Set.finite_Iic N)).subset
  rintro ⟨p,a⟩ ⟨hp,hpa⟩
  change Nat.Prime p at hp
  change e ≤ rate p a at hpa
  have hp0 := hp.pos
  have hl := log_le_log (by norm_num : (0:ℝ)<2) (show (2:ℝ) ≤ p by exact_mod_cast hp.two_le)
  rw [rate_formula hp, le_div_iff₀ (ht.trans_le hl)] at hpa
  have hx := log_le_sub_one_of_pos (by positivity : (0:ℝ) < 1+1/((p:ℝ)*sigma 1 (p^a)))
  have h : e*log 2 ≤ 1/((p:ℝ)*sigma 1 (p^a)) :=
    (mul_le_mul_of_nonneg_left hl he.le).trans (hpa.trans (by linarith only [hx]))
  have hu : (p:ℝ)*sigma 1 (p^a) ≤ 1/(e*log 2) := by
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact (le_div_iff₀ (by positivity)).mp h
  have hk : p*sigma 1 (p^a) < N := by exact_mod_cast hu.trans_lt hN
  have ha : p^a ≤ sigma 1 (p^a) := by
    rw [sigma_one_apply_prime_pow hp,Finset.sum_range_succ]
    omega
  have hv : 0 < sigma 1 (p^a) := (pow_pos hp0 _).trans_le ha
  exact ⟨(Nat.le_mul_of_pos_right p hv).trans hk.le,
    (Nat.lt_pow_self hp.one_lt).le.trans (ha.trans ((Nat.le_mul_of_pos_left _ hp0).trans hk.le))⟩

theorem large_parameter {e : ℝ} (he : 0 < e) (ht : rate 2 0 ≤ e) :
    ∀ n : ℕ, 1 < n → (Supports e n ↔ n = 2) := by
  have unique (n : ℕ) (hn : 1 < n) (hs : Supports e n) : n = 2 := by
    by_contra h
    have hd := divides_of_ceiling (by decide : 0 < 2) (by omega : 2 < n) he hs
      (fun q hq => by
        by_cases hq2 : q = 2
        · subst q
          unfold nextRate
          rw [Nat.prime_two.factorization_self]
          exact (rate_strict Nat.prime_two (by decide : 0 < 1)).trans_le ht
        · exact (rate_antitone hq (Nat.zero_le _)).trans_lt
            ((rate_first Nat.prime_two hq (by have := hq.two_le; omega)).trans_le ht))
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega
  intro n hn
  refine ⟨unique n hn,?_⟩
  rintro rfl
  obtain ⟨m,hm,hs⟩ := maximizers e he
  rwa [← unique m hm hs]

private theorem expand_on {n : ℕ} (hn : 1 < n) (e : ℝ) (s : Finset ℕ)
    (hs : n.primeFactors ⊆ s) :
    score e n = ∑ p ∈ s, ∑ j ∈ range (n.factorization p), (rate p j - e)*log p := by
  have hn' : 0 < n := by omega
  have h := equation8 hn e
  rw [log_div (by positivity) (by positivity)] at h
  refine h.trans (Finset.sum_subset hs ?_)
  intro p _ hp
  have h0 := Finsupp.notMem_support_iff.mp (show p ∉ n.factorization.support from hp)
  simp [h0]

/-- Precisely the positive layers are compulsory. At a zero contribution
the choice is free, subject to the prime powers forming an initial segment. -/
theorem layer_criterion {e : ℝ} {n : ℕ} (he : 0 < e) (he2 : e < rate 2 0) (hn : 1 < n) :
    Supports e n ↔ ∀ p : ℕ, p.Prime →
      (∀ j, j < n.factorization p → e ≤ rate p j) ∧
      (∀ j, n.factorization p ≤ j → rate p j ≤ e) := by
  constructor
  · intro hs p hp
    refine ⟨?_,fun j hj => (rate_antitone hp hj).trans (next_rate_le hn hs hp)⟩
    intro j hj
    by_cases ht : 2 < n
    · exact occupied_rate_ge ht he hs hp hj
    have h2 : n = 2 := by omega
    subst n
    have hd := (hp.dvd_iff_one_le_factorization (by decide : (2:ℕ) ≠ 0)).mpr (by omega)
    have hp2 := ((Nat.dvd_prime Nat.prime_two).mp hd).resolve_left hp.ne_one
    subst p
    rw [Nat.prime_two.factorization_self] at hj
    rw [show j = 0 by omega]
    exact he2.le
  · intro H k hk
    let s := k.primeFactors ∪ n.primeFactors
    rw [expand_on hk e s Finset.subset_union_left, expand_on hn e s Finset.subset_union_right]
    apply Finset.sum_le_sum
    intro p hp
    have hp' : p.Prime := (Finset.mem_union.mp hp).elim
      (fun h => (Nat.mem_primeFactors.mp h).1) (fun h => (Nat.mem_primeFactors.mp h).1)
    have hl := (log_pos (show (1:ℝ) < p by exact_mod_cast hp'.one_lt)).le
    rcases le_total (k.factorization p) (n.factorization p) with h | h
    · apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr h)
      intro j hj _
      exact mul_nonneg (sub_nonneg.mpr ((H p hp').1 j (Finset.mem_range.mp hj))) hl
    · obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le h
      rw [hd, Finset.sum_range_add]
      apply add_le_of_nonpos_right
      apply Finset.sum_nonpos
      intro j _
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ((H p hp').2 _ (by omega))) hl

theorem figure_slope :
    (height 60-height 12)/(log 60-log 12) = log (6/5)/log 5 := by
  have h60 : sigma 1 60 = 168 := by decide
  have h12 : sigma 1 12 = 28 := by decide
  rw [height,height,h60,h12]
  push_cast
  rw [← log_div (by norm_num : (168:ℝ) ≠ 0) (by norm_num),
      ← log_div (by norm_num : (28:ℝ) ≠ 0) (by norm_num),
      ← log_div (by norm_num) (by norm_num),
      ← log_div (by norm_num) (by norm_num)]
  norm_num

end A279609Layers

#print axioms A279609Layers.equation8
#print axioms A279609Layers.layer_criterion
#print axioms A279609Layers.large_parameter
