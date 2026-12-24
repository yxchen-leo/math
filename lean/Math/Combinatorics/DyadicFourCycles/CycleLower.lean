module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Combinatorics.DyadicFourCycles.CycleStatements

@[expose] public section
open ArithmeticProofFramework Filter
open OAI.NumberTheory.Transcendence.Tensor.Diagonal
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open scoped BigOperators
noncomputable section
namespace CycleComparison
variable {N J : ℕ}

/-- The exponent is capped only for discarded terms, whose first table is zero. -/
def lower (t : DyadicFourCycleTable N) (m : ℕ) : Term N where
  u := t.p
  v := N-t.p
  width := by have := t.hp; omega
  e := (m : ℤ) - (min t.h (2*m + 3*N) : ℕ)
  t₁ := fun x i a => if t.h ≤ 2*m + 3*N then (t.table 0 x i a : ℤ) else 0
  t₂ := fun x i a => (t.table 1 x i a : ℤ)
  t₃ := fun x i a => (t.table 2 x i a : ℤ)
  t₄ := fun x i a => (t.table 3 x i a : ℤ)

def corners (x y z w : Label N) : Fin 4 → Fin (2^N) := ![x,y,z,w]

lemma signInt (s : SignType) : |(s : ℤ)| ≤ 1 := by cases s <;> simp
lemma signReal (s : SignType) : |(s : ℝ)| ≤ 1 := by cases s <;> simp

theorem lower_small (t : DyadicFourCycleTable N) (C : ℕ) :
    (lower t (C*N)).Small (2*C+3) := by
  have h : (1 : ℤ) ≤ 2 ^ ((2*C+3)*N) := one_le_pow₀ (by norm_num)
  unfold Term.Small
  refine ⟨?_,?_,?_,?_,?_⟩
  · simp only [lower,abs_le]
    rw [show (2*C+3)*N = 2*(C*N)+3*N by ring]
    omega
  · intro x i a
    change |if _ then _ else (0:ℤ)| ≤ _
    split
    · exact (signInt _).trans h
    · rw [abs_zero]; positivity
  all_goals intro x i a; exact (signInt _).trans h

private lemma four_le {a b c d : SignType} :
    |(a:ℝ)*b*c*d| ≤ 1 := by
  rw [abs_mul,abs_mul,abs_mul]
  simpa using mul_le_mul
    (mul_le_mul (mul_le_mul (signReal a) (signReal b) (abs_nonneg _) (by norm_num))
      (signReal c) (abs_nonneg _) (by norm_num))
    (signReal d) (abs_nonneg _) (by norm_num)

lemma entryBound (t : DyadicFourCycleTable N) (x : Fin 4 → Fin (2^N)) :
    |t.contract x| ≤ (2 : ℝ)^(2*N) / 2^t.h := by
  unfold DyadicFourCycleTable.contract
  rw [abs_div, abs_of_pos (by positivity : (0:ℝ)< 2^t.h)]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have h : (2 : ℝ)^(2*N) =
      ∑ _i : Fin (2^t.p), ∑ _j : Fin (2^t.p), ∑ _a : Fin (2^(N-t.p)),
        ∑ _b : Fin (2^(N-t.p)), (1:ℝ) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_pow, Nat.cast_ofNat, mul_one]
    rw [← pow_add, ← pow_add, ← pow_add]
    congr 1
    have := t.hp
    omega
  rw [h]
  iterate 4
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  exact four_le

theorem lower_close (t : DyadicFourCycleTable N) (m : ℕ) (x y z w : Label N) :
    |(2 : ℝ)^m * t.contract (corners x y z w) -
      (2 : ℝ)^(lower t m).e * ((lower t m).contract x y z w : ℤ)| ≤
        (2 : ℝ)^(2*N) * 2^m / 2^(2*m+3*N) := by
  by_cases h : t.h ≤ 2*m+3*N
  · have hid : (2:ℝ)^(lower t m).e = (2:ℝ)^m / 2^t.h := by
      simp [lower, min_eq_left h, zpow_sub₀ (by norm_num : (2:ℝ) ≠ 0)]
    rw [hid]
    have inst : (2:ℝ)^m * t.contract (corners x y z w) =
        (2:ℝ)^m / 2^t.h * ((lower t m).contract x y z w : ℤ) := by
      simp [DyadicFourCycleTable.contract, corners, Term.contract, lower, h]
      rw [← mul_div_assoc, div_mul_eq_mul_div]
      congr 2
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      exact Finset.sum_comm
    rw [inst, sub_self, abs_zero]
    positivity
  · have hz : (lower t m).contract x y z w = 0 := by simp [Term.contract,lower,h]
    rw [hz, Int.cast_zero, mul_zero, sub_zero, abs_mul, abs_of_pos (by positivity : (0:ℝ)<2^m)]
    calc
      _ ≤ (2:ℝ)^m * (2^(2*N)/2^t.h) :=
        mul_le_mul_of_nonneg_left (entryBound _ _) (by positivity)
      _ ≤ 2^m * (2^(2*N)/2^(2*m+3*N)) := by
        gcongr
        · norm_num
        · omega
      _ = _ := by ring

/-- Discard high denominator exponents at a total pointwise cost of at most 2⁻ᵐ. -/
theorem sum_lower_close (t : Fin J → DyadicFourCycleTable N) (m : ℕ) (hJ : J ≤ 2^N)
    (x y z w : Label N) :
    |(2:ℝ)^m * (∑ i, (t i).contract (corners x y z w)) -
      (∑ i, (2:ℝ)^(lower (t i) m).e * ((lower (t i) m).contract x y z w : ℤ))| ≤
      (2^m : ℝ)⁻¹ := by
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have b := Finset.sum_le_sum (s := Finset.univ) fun i _ => lower_close (t i) m x y z w
  refine b.trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have H : (J:ℝ) ≤ (2:ℝ)^N := by exact_mod_cast hJ
  refine (mul_le_mul_of_nonneg_right H (by positivity)).trans ?_
  rw [show 2*m+3*N = m + (N + (2*N+m)) by omega, pow_add, pow_add, pow_add]
  exact le_of_eq (by field_simp)

lemma scale_error {M K : ℕ} (hKM : K+1 ≤ M) (b u v z : ℝ)
    (h : |1/(2:ℝ)^M * b - u - z| ≤ 1/2^(2*M))
    (hd : |(2:ℝ)^M * u - v| ≤ (2^M:ℝ)⁻¹) :
    |b-v-2^M*z| ≤ (2^K:ℝ)⁻¹ := by
  have hl : |b-2^M*u-2^M*z| ≤ (2^M:ℝ)⁻¹ := by
    have e := mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ 2^M)
    rw [← abs_of_pos (by positivity : (0:ℝ)<2^M), ← abs_mul, abs_of_pos (by positivity : (0:ℝ)<2^M)] at e
    rw [show (2:ℝ)^M * (1/2^M*b-u-z) = b-2^M*u-2^M*z by field_simp] at e
    rw [two_mul, pow_add] at e
    exact e.trans_eq (by field_simp)
  rw [show b-v-2^M*z=(b-2^M*u-2^M*z)+(2^M*u-v) by ring]
  refine (abs_add_le _ _).trans ((add_le_add hl hd).trans ?_)
  have H := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hKM
  rw [pow_succ] at H
  rw [← two_mul, mul_inv_le_iff₀ (by positivity)]
  exact (le_inv_mul_iff₀ (by positivity : (0:ℝ)<2^K)).mpr H

lemma exp_bound {D N J : ℕ} (hd : 0 < D) (hn : 2*D ≤ N)
    (hj : (J:ℝ) ≤ (2:ℝ)^((1/(2*(D:ℝ)))*N)) :
    J ≤ 2^(N/D) := by
  have hn' : N ≤ 2*D*(N/D) := by
    have ht := Nat.mod_add_div N D
    have hu := Nat.mod_lt N hd
    rw [mul_assoc]
    omega
  have real : 1/(2*(D:ℝ)) * N ≤ ((N/D:ℕ):ℝ) := by
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity), mul_comm]
    exact_mod_cast hn'
  have H := hj.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) real)
  rw [Real.rpow_natCast] at H
  exact_mod_cast H

theorem crossing_of_not_lower (bad : ¬ DyadicCycleLowerBound) : CrossingRule := by
  intro A D hD
  let C := A+1
  refine ⟨2*C+3, ?_⟩
  unfold DyadicCycleLowerBound at bad
  push Not at bad
  have frequentlyFails := bad (1/(2*(D:ℝ))) C (by positivity)
  filter_upwards [frequentlyFails, eventually_ge_atTop (2*D)] with N h hN
  obtain ⟨J,bj,t,Z,h⟩ := h
  have hj := exp_bound hD hN bj
  have hj' := hj.trans (Nat.pow_le_pow_right (by decide) (Nat.div_le_self N D))
  refine ⟨J, fun i => lower (t i) (C*N), hj, fun i => lower_small _ _, ?_⟩
  intro x y z w
  let a := corners x y z w
  refine ⟨(2:ℤ)^N * Z a, ?_⟩
  have b : (oppositePairIndicator N a : ℝ) =
      (if x=z ∧ y=w then (1:ℝ) else 0) := by simp [oppositePairIndicator,a,corners]
  have ha := h a
  rw [b, mul_assoc 2 C N] at ha
  have g := scale_error (M:=C*N) (K:=A*N)
    (by dsimp [C]; rw [add_mul]; omega) _ _ _ _ ha (sum_lower_close t (C*N) hj' x y z w)
  have he : (2:ℝ)^(A*N)*((2:ℤ)^N * Z a : ℤ) = 2^(C*N)*(Z a:ℝ) := by
    simp only [C,add_mul,one_mul,pow_add,Int.cast_mul,Int.cast_pow,Int.cast_ofNat]
    ring
  rw [he]
  exact g

theorem lower_of_no_crossing (h : ¬ CrossingRule) : DyadicCycleLowerBound :=
  Classical.byContradiction (fun bad => h (crossing_of_not_lower bad))

end CycleComparison
