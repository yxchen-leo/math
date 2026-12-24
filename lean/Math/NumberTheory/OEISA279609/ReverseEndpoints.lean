module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.NumberTheory.OEISA279609.ReverseBound
public import Math.External.Robin1984.ColossallyAbundant.CAProfile
public import Math.External.Robin1984.Lagarias.Upper

@[expose] public section

/-!
# Instantiation of the elementary estimates
Uses the CA existence and Lagarias upper bound formalized in Robin1984.
-/

namespace A279609Converse

open Real Filter CA279609 OMA.S_oeis_a279609
open ArithmeticFunction (sigma)

theorem maximizers : HaveMax := by
  intro e he
  obtain ⟨m,_,hm,hobj⟩ := Robin1984.exists_colossallyAbundantWith he
  have hlog {j : ℕ} (hj : 1 < j) :
      log ((sigma 1 j : ℝ) / (j : ℝ) ^ (1+e)) = score e j := by
    have h : 0 < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
    rw [log_div (by positivity) (by positivity), log_rpow h]
    unfold score height
    ring
  refine ⟨m,hm,fun k hk => ?_⟩
  rw [← hlog hk, ← hlog hm]
  have hk0 : 0 < k := by omega
  exact log_le_log (by positivity) (hobj k hk)

theorem lagarias : LagariasBound := by
  intro n hn
  exact Robin1984.lagarias_upper_bound hn

theorem bounded_of_eventual_monotonicity : EventuallyNondecreasing → BoundedBelow :=
  bounded_of_eventually maximizers

theorem bound_on_all_integers (h : BoundedBelow) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, (sigma 1 n : ℝ) / n ≤
      exp eulerMascheroniConstant * log (log n) + C / log n :=
  uniform_upper maximizers lagarias h

end A279609Converse

#print axioms A279609Converse.bounded_of_eventual_monotonicity
#print axioms A279609Converse.bound_on_all_integers
