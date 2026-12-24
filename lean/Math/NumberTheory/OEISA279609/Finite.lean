module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.NumberTheory.OEISA279609.Enumeration
public import Math.NumberTheory.OEISA279609.Numbers
public import Math.NumberTheory.OEISA279609.ReverseEndpoints
public import Math.NumberTheory.OEISA279609.Extended
public import Math.NumberTheory.OEISA279609.Growth
public import Math.External.Robin1984.Equivalence.LargeHeightRobin

@[expose] public section

/-! # Lemma 10 and the exceptional step in the unfloored sequence -/
namespace A279609Finite
open Real OMA.S_oeis_a279609 A279609Converse A279609Numbers
open A279609Enumeration A279609Replay A279609Trace A279609Product
open A279609Terminal A279609Certificate A279609StepProof A279609FirstSteps
open ArithmeticFunction (sigma)

private theorem first : nextRate 2 3 < 1 := by
  rw [nextRate, rate_formula Nat.prime_three, Nat.cast_ofNat, div_lt_one (log_pos (by norm_num : (1:ℝ) < 3))]
  apply log_lt_log (by positivity)
  norm_num [Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 2), ArithmeticFunction.sigma_one]

private theorem second : nextRate 6 2 < nextRate 2 3 := by
  have h := best_two.2 2 Nat.prime_two (by decide)
  have he := other_rate (u := 2) (q := 2) (by decide) Nat.prime_three (by decide)
  exact he.trans_lt h

private theorem complete {ps : List ℕ} (ho : Ordered 12 (nextRate 6 2) ps)
    (hs : Steps 12 ps) (hr : StrictRows 12 ps) :
    Exhausted 2 (12 * ps.prod) (ps.length + 2) := by
  have ord : Ordered 2 1 (3::2::ps) := ⟨first,second,ho⟩
  have steps : Steps 2 (3::2::ps) :=
    ⟨best_two, first_floor_step, best_six, exceptional_floors.1.le.trans exceptional_floors.2.ge,hs⟩
  have rows : StrictRows 2 (3::2::ps) :=
    ⟨Or.inl first_increase,Or.inr ⟨rfl,rfl⟩,hr⟩
  have h := exhaust maximizers (start_two maximizers (below ord steps)) ord steps rows
  simpa only [List.length_cons,List.prod_cons,← Nat.mul_assoc] using h

theorem order : Ordered 2 1 multipliers := by
  have hp : ∀ q ∈ multipliers.drop 2, Nat.Prime q :=
    fun _ hq => trace_primes (List.mem_of_mem_drop hq)
  have h := verify_spec start (multipliers.drop 2) codes sound_start hp checked
  apply order_of_adjacent
  rw [show multipliers = 3 :: 2 :: multipliers.drop 2 from rfl]
  refine ⟨first,second,?_⟩
  change Adjacent 12 (nextRate 6 2) (multipliers.drop 2)
  rw [initial_rate]
  exact h.1

theorem steps : Steps 2 multipliers := by
  have hp : ∀ q ∈ multipliers.drop 2, Nat.Prime q :=
    fun _ hq => trace_primes (List.mem_of_mem_drop hq)
  have h := (verify_spec start (multipliers.drop 2) codes sound_start hp checked).2
  have ho := order
  rw [show multipliers = 3 :: 2 :: multipliers.drop 2 from rfl] at ho ⊢
  have tail := (steps_of_checks (multipliers.drop 2) (by decide : 0 < 12) hp ho.2.2 h).2
  exact ⟨best_two,first_floor_step,best_six,exceptional_floors.1.le.trans exceptional_floors.2.ge,tail⟩

theorem prefix_exhausted : Exhausted 2 endpoint 6663 := by
  have hp : ∀ q ∈ multipliers.drop 2, Nat.Prime q :=
    fun _ hq => trace_primes (List.mem_of_mem_drop hq)
  have hr : StrictRows 12 (multipliers.drop 2) :=
    strict_rows start (multipliers.drop 2) codes sound_start hp checked
  have rows : StrictRows 2 multipliers := by
    rw [show multipliers = 3 :: 2 :: multipliers.drop 2 from rfl]
    exact ⟨Or.inl first_increase, Or.inr ⟨rfl,rfl⟩,hr⟩
  rw [← transition_count]
  exact exhaust maximizers (start_two maximizers (below order steps)) order steps rows

theorem initial_pairs :
    Next 2 6 ∧ Next 6 12 ∧ Next 12 60 ∧ Next 60 120 ∧ Next 120 360 := by
  have hu := start_two maximizers (below order steps)
  have ho := order
  have hs := steps
  rw [show multipliers = 3::2::5::2::3::multipliers.drop 5 from rfl] at ho hs
  have a := advance_reached maximizers hu ho hs
  have b := advance_reached maximizers a.2 ho.2 hs.2.2
  have c := advance_reached maximizers b.2 ho.2.2 hs.2.2.2.2
  have d := advance_reached maximizers c.2 ho.2.2.2 hs.2.2.2.2.2.2
  have e := advance_reached maximizers d.2 ho.2.2.2.2 hs.2.2.2.2.2.2.2.2
  exact ⟨a.1,b.1,c.1,d.1,e.1⟩

/-- Lemma 10. All clauses use the same endpoint and the full set of CA numbers. -/
theorem lemma10 :
    ∃ v : ℕ, IsCA v ∧
      (655878090:ℝ)/10000 < log v ∧ log v < (655878091:ℝ)/10000 ∧
      65588 < log (2 * (v:ℝ)) ∧ (segment 2 v).card = 6664 ∧
      (∀ n, v < n → IsCA n → v ∣ n) ∧
      (∀ m n, Next m n → n ≤ v → (m ≠ 6 ∨ n ≠ 12) → D m < D n) ∧
      Next 6 12 ∧ 12 ≤ v ∧ D 12 < D 6 ∧ F 6 = 0 ∧ F 12 = 0 := by
  have h := prefix_exhausted
  refine ⟨endpoint,h.last,endpoint_log.1,endpoint_log.2,endpoint_cutoff,
    h.count,h.later,?_,initial_pairs.2.1,?_,A279609Numbers.drop,exceptional_floors⟩
  · intro m n hmn hn he
    exact (h.rises hmn.1.1 hn hmn).resolve_right (fun hh => he.elim (fun h => h hh.1) (fun h => h hh.2))
  · exact le_trans (show 12 ≤ (2:ℕ)^94623 by
      rw [← Nat.one_shiftLeft]; decide +kernel) endpoint_ge

theorem extended_exhausted :
    Exhausted 2 A279609Extended.v (A279609Extended.factors.length + 2) := by
  have h := strict_rows start A279609Extended.factors A279609Extended.records sound_start
    (fun _ h => A279609Extended.trace_primes h) A279609Extended.replay
  exact complete A279609Extended.ordered.1 A279609Extended.steps h

theorem extension_length : A279609Extended.factors.length + 2 = 6663 + 857 := by
  decide +kernel

/-- The stronger, real-valued assertion from the introduction. -/
theorem unique_drop (rh : RiemannHypothesis) {m n : ℕ} (h : Next m n) :
    D n ≤ D m ↔ m = 6 ∧ n = 12 := by
  constructor
  · intro hle
    by_cases hv : n ≤ A279609Extended.v
    · exact (extended_exhausted.rises h.1.1 hv h).resolve_left hle.not_gt
    have hm : A279609Extended.v ≤ m := le_of_not_gt
      (fun hh => h.2.2.2 _ hh (lt_of_not_ge hv) extended_exhausted.last)
    have hm' : 74500 ≤ log m := A279609Extended.v_log.trans
      (log_le_log (Nat.cast_pos.mpr A279609Extended.v_pos) (Nat.cast_le.mpr hm))
    have hn' : 74500 ≤ log n := hm'.trans (log_le_log (Nat.cast_pos.mpr (Nat.zero_lt_of_lt h.1.1))
      (Nat.cast_le.mpr h.2.2.1.le))
    have rob (k : ℕ) (hk : 74500 ≤ log k) (hp : 0 < k) :
        (sigma 1 k : ℝ) / k ≤ exp eulerMascheroniConstant * log (log k) := by
      apply (div_le_iff₀ (by exact_mod_cast hp : (0:ℝ) < k)).mpr
      rw [mul_right_comm]
      exact (Robin1984.nativeRobinInequality_of_RH_large_log rh hk).le
    have hD := A279609Growth.growth_of_endpoints h.1 h.2.1 h.2.2.1 h.2.2.2
      (by linarith) (by linarith) (rob m hm' (Nat.zero_lt_of_lt h.1.1))
      (rob n hn' (Nat.zero_lt_of_lt h.2.1.1))
    have hdiff : 0 < (n:ℝ) - m := sub_pos.mpr (by exact_mod_cast h.2.2.1)
    have hlog : 0 < log n := by linarith
    exact False.elim ((sub_nonpos.mpr hle).not_gt (lt_trans (by positivity) hD))
  · rintro ⟨rfl,rfl⟩
    exact A279609Numbers.drop.le

end A279609Finite

#print axioms A279609Finite.lemma10
#print axioms A279609Finite.unique_drop
#print axioms A279609Finite.extension_length
