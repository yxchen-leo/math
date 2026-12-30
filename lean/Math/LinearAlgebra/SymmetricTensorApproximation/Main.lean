module

public import Math.Library.LinearAlgebra.SymmetricPowerSums

/-!
# One centering projection for all target ranks

This strengthens the formal statement of MathOverflow 256897-C2.
The projection is fixed before the competitor rank and the tensor order.
-/

@[expose] public section
noncomputable section

namespace SymmetricTensorClaim

open SymmetricPowerSums Finset Matrix

variable {n k l : ℕ}

-- Take l orthonormal vectors in the zero-sum hyperplane in k dimensions.
lemma centred (a : l < k) :
    ∃ U : Fin l → Fin k → ℝ, (∀ j, ∑ i, U j i = 0) ∧
      ∀ i j, ∑ r, U i r * U j r = if i = j then 1 else 0 := by
  let f : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] ℝ := ∑ i : Fin k, (EuclideanSpace.proj i).toLinearMap
  have d : Module.finrank ℝ f.range + Module.finrank ℝ f.ker = k := by
    simpa using f.finrank_range_add_finrank_ker
  have h : Module.finrank ℝ f.range ≤ 1 := f.range.finrank_le.trans_eq (Module.finrank_self ℝ)
  let e : Fin l ↪ Fin (Module.finrank ℝ f.ker) := Fin.castLEEmb (by omega)
  let b := stdOrthonormalBasis ℝ f.ker
  refine ⟨fun j i => (b (e j)).val i, fun j => ?_, fun i j => ?_⟩
  · simpa only [f, LinearMap.sum_apply] using! LinearMap.mem_ker.mp (b (e j)).property
  · simpa only [Submodule.coe_inner, PiLp.inner_apply, Real.inner_apply, e.injective.eq_iff]
      using b.inner_eq_ite (e i) (e j)

-- Use the spare coordinate to certify independence. Centering contracts the norm.
def centeredColumns (b : k < n) : A n k :=
  of fun r i => (if Fin.castLEEmb b.le i = r then 1 else 0) - (n : ℝ)⁻¹

lemma witness (a : l < k) (b : k < n) :
    let M := centeredColumns b
    let q := 1 - (2 * (n : ℝ))⁻¹
    ∃ P : A n l, LinearIndependent ℝ M.col ∧ Frame P ∧
      overlap 2 M P = l ∧ (∀ (N : A n l) j, ∑ i, ((Mᵀ * N) i j) ^ 2 ≤ (Nᵀ * N) j j) ∧
      0 < q ∧ q < 1 ∧ ∀ i, ∑ r, M r i ^ 2 ≤ q ^ 2 := by
  obtain ⟨U, z, u⟩ := centred a
  let e := Fin.castLEEmb b.le
  let M : A n k := of fun r i => (if e i = r then 1 else 0) - (n : ℝ)⁻¹
  let P : A n l := of fun r j => ∑ i, if e i = r then U j i else 0
  have d : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
  have h : 0 < (n : ℝ) := by linarith
  have E (N : A n l) i j : (Mᵀ * N) i j = N (e i) j - (n : ℝ)⁻¹ * ∑ r, N r j := by
    simp [M, mul_apply, sub_mul, sum_sub_distrib, ite_mul, ← mul_sum]
  have p (i j) : P (e i) j = U j i := by simp [P, e.injective.eq_iff]
  have s (j) : ∑ r, P r j = 0 := by simpa [P, sum_comm (γ := Fin n) (α := Fin k)] using z j
  change let q := 1 - (2 * (n : ℝ))⁻¹
    ∃ P : A n l, LinearIndependent ℝ M.col ∧ Frame P ∧
      overlap 2 M P = l ∧ (∀ (N : A n l) j, ∑ i, ((Mᵀ * N) i j) ^ 2 ≤ (Nᵀ * N) j j) ∧
      0 < q ∧ q < 1 ∧ ∀ i, ∑ r, M r i ^ 2 ≤ q ^ 2
  dsimp only
  refine ⟨P, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine Fintype.linearIndependent_iff.mpr fun f hf i => ?_
    have x (j) : e j ≠ ⟨k, b⟩ := fun hh => j.isLt.ne (congrArg Fin.val hh)
    have t := congrFun hf (e i)
    have v := congrFun hf ⟨k, b⟩
    simp [M, Matrix.col, Finset.sum_apply, x, e.injective.eq_iff, mul_sub, mul_ite, sum_sub_distrib] at t v
    linarith
  · ext i j
    simp [P, mul_apply, sum_mul, ite_mul, sum_comm (γ := Fin n) (α := Fin k), e.injective.eq_iff, u, one_apply]
  · simp [overlap, E, p, s, sq, u]
  · intro N j
    simp_rw [E]
    rw [← sum_map univ e (fun r => (N r j - (n : ℝ)⁻¹ * ∑ r, N r j) ^ 2)]
    refine (sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)).trans ?_
    simp only [mul_apply, transpose_apply, ← sq, sub_sq, sum_add_distrib, sum_sub_distrib,
      ← sum_mul, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    nlinarith [sq_nonneg (∑ r, N r j)]
  · field_simp
    linarith
  · exact sub_lt_self _ (by positivity)
  · intro i
    simp [M, sub_sq, sum_sub_distrib, sum_add_distrib, ite_pow, mul_ite, ite_mul]
    field_simp
    linarith

/-- One example for all smaller positive ranks, with an explicit separation. -/
theorem uniform (n k : ℕ) (hk : 1 < k) (b : k < n) :
    ∃ M : Matrix (Fin n) (Fin k) ℝ, LinearIndependent ℝ M.col ∧
      ∀ l : ℕ, 1 ≤ l → l < k →
        (∃ N : Matrix (Fin n) (Fin l) ℝ, IsMinimizer 2 M N) ∧
        ∀ N : Matrix (Fin n) (Fin l) ℝ, IsMinimizer 2 M N → Nᵀ * N = 1 ∧
          ∀ h : ℕ, 2 < h → ∃ R : Matrix (Fin n) (Fin l) ℝ, R.rank = l ∧
            frobDist h M R ^ 2 + l * ((2 * (n : ℝ))⁻¹) ^ 2 ≤ frobDist h M N ^ 2 := by
  obtain ⟨_, i, _⟩ := witness hk b
  refine ⟨centeredColumns b, i, ?_⟩
  intro l _ a
  obtain ⟨P, _, p, e, c, u, v, w⟩ := witness a b
  obtain ⟨r, t⟩ := quadratic p e c
  refine ⟨⟨P, r⟩, fun N hn => ⟨t N hn, ?_⟩⟩
  intro h hh
  simpa only [sub_sub_cancel] using improve c u v w (t N hn) hh

/-- The full quantifiers of the corrected Left to Solve question. -/
theorem counterexample : ∀ n k l : ℕ, 1 ≤ l → l < k → k < n →
    ∃ M : Matrix (Fin n) (Fin k) ℝ, LinearIndependent ℝ (fun i : Fin k => fun r : Fin n => M r i) ∧
      (∃ N : Matrix (Fin n) (Fin l) ℝ, IsMinimizer 2 M N) ∧
      ∀ N : Matrix (Fin n) (Fin l) ℝ, IsMinimizer 2 M N → ∀ h : ℕ, 2 < h → ¬ IsMinimizer h M N := by
  intro n k l hl a b
  obtain ⟨M, i, t⟩ := uniform n k (hl.trans_lt a) b
  obtain ⟨P, d⟩ := t l hl a
  refine ⟨M, i, P, ?_⟩
  intro N hn h hh hm
  obtain ⟨R, hr, g⟩ := (d N hn).2 h hh
  have m := pow_le_pow_left₀ (show 0 ≤ frobDist h M N from Real.sqrt_nonneg _) (hm.2 R hr) 2
  have L : 0 < (l : ℝ) := by exact_mod_cast (show 0 < l from hl)
  have T : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have z : 0 < (l : ℝ) * ((2 * (n : ℝ))⁻¹) ^ 2 := by positivity
  linarith only [m, g, z]

end SymmetricTensorClaim
end
