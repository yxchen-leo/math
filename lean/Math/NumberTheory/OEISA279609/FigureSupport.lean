module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.NumberTheory.OEISA279609.SupportPath

@[expose] public section

/-! Figure 1 of A279609-RH. The proof uses the exact prime-layer chart. -/

namespace A279609Figure
open Real CA279609 A279609Certificate A279609Path A279609StepProof

/-- The first multipliers after 2 are 3, 2, 5. The third crossing is 12 to 60. -/
private theorem crossing (n : ℕ) (hn : 1 < n) :
    Supports (nextRate 12 5) n ↔ n = 12 ∨ n = 60 :=
  prefix_chart.2.2.2.2.2.1 n hn

private theorem line_rate : nextRate 12 5 = log (6 / 5) / log 5 := by
  norm_num [nextRate, rate_formula Nat.prime_five,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ 5 ∣ (12 : ℕ) from of_decide_eq_true rfl),
    ArithmeticFunction.sigma_one]

noncomputable def slope : ℝ := log (6 / 5) / log 5

/-- At this slope the only maximizing integers greater than 1 are 12 and 60. -/
theorem contacts (n : ℕ) (hn : 1 < n) :
    Supports slope n ↔ n = 12 ∨ n = 60 :=
  (congrArg (fun r => Supports r n) line_rate).symm.to_iff.trans (crossing n hn)

/-- Height minus slope times log is at most the intercept, with exact equality cases. -/
theorem intercept (n : ℕ) (hn : 1 < n) :
    score slope n ≤ score slope 12 ∧
      (score slope n = score slope 12 ↔ n = 12 ∨ n = 60) :=
  let h := (contacts 12 (of_decide_eq_true rfl)).mpr (Or.inl rfl)
  ⟨h n hn, fun e => (contacts n hn).mp (fun k hk => (h k hk).trans_eq e.symm),
    fun c => le_antisymm (h n hn) ((contacts n hn).mpr c 12 (of_decide_eq_true rfl))⟩

/-- Figure 1, extended from the 119 plotted points to every integer n ≥ 2. -/
theorem strict_below (n : ℕ) (hn : 1 < n) (h12 : n ≠ 12) (h60 : n ≠ 60) :
    height n < height 12 + slope * (log n - log (12 : ℕ)) :=
  let h := intercept n hn
  let hs : height n - slope * log n < height 12 - slope * log (12 : ℕ) :=
    lt_of_le_of_ne h.1 (fun he => ((h.2.mp he).elim h12 h60))
  (sub_lt_iff_lt_add.mp hs).trans_eq (by ring)

end A279609Figure

#print axioms A279609Figure.contacts
#print axioms A279609Figure.intercept
#print axioms A279609Figure.strict_below
