module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Combinatorics.DyadicFourCycles.CycleDigits

@[expose] public section
open ArithmeticProofFramework Filter
open OAI.NumberTheory.Transcendence.Tensor.Diagonal
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
noncomputable section
namespace CycleComparison
variable {N J C : ℕ}

def digitTables (t : Term N) {k : ℕ} (d : Pick k) : Signs N t.u t.v :=
  ![fun x i b => digit k (t.t₁ x i b) d.1,
    fun y i l => digit k (t.t₂ y i l) d.2.1,
    fun z j l => digit k (t.t₃ z j l) d.2.2.1,
    fun w j b => digit k (t.t₄ w j b) d.2.2.2]

theorem expand (t : Term N) (h : t.Small C) (x : Fin 4 → Label N) :
    t.contract (x 0) (x 1) (x 2) (x 3) =
      ∑ d : Pick (C*N), 2^(weight d) * evalSigns (digitTables t d) x := by
  obtain ⟨_,h1,h2,h3,h4⟩ := h
  simp only [Term.contract, evalSigns, Finset.mul_sum]
  symm
  iterate 4
    rw [Finset.sum_comm]
    refine Fintype.sum_congr _ _ fun i => ?_
  exact (product_digits (h1 _ _ _) (h2 _ _ _) (h3 _ _ _) (h4 _ _ _)).symm

def fragments (t : Term N) {k : ℕ} (d : Pick k) (m : ℕ) : DyadicFourCycleTable N :=
  signTerm (digitTables t d) t.width (t.e - (m:ℤ) + (weight d : ℤ))

private lemma split_div {I : Type} [Fintype I] (f : I → ℝ) (r : ℝ) :
    (∑ i, f i)/r = ∑ i, f i/r := by
  simp only [div_eq_mul_inv, Finset.sum_mul]

lemma split_scaled (t : Term N) (h : t.Small C) (m : ℕ) (x : Fin 4 → Label N) :
    ∃ z : ℤ, (2:ℝ)^t.e * (t.contract (x 0) (x 1) (x 2) (x 3) : ℝ) / 2^m =
      (∑ d : Pick (C*N), (fragments t d m).contract x) + z := by
  choose z hz using fun d : Pick (C*N) =>
    mod_sign (digitTables t d) t.width (t.e - (m:ℤ) + (weight d : ℤ)) x
  refine ⟨∑ d, z d, ?_⟩
  rw [expand t h, Int.cast_sum, Int.cast_sum, ← Finset.sum_add_distrib,
    Finset.mul_sum, split_div]
  refine Fintype.sum_congr _ _ fun d => ?_
  refine Eq.trans ?_ (hz d)
  rw [zpow_add₀ (by norm_num : (2:ℝ) ≠ 0), zpow_sub₀ (by norm_num : (2:ℝ) ≠ 0),
    zpow_natCast,zpow_natCast,Int.cast_mul,Int.cast_pow,Int.cast_ofNat]
  ring

abbrev Pieces (N J C : ℕ) := Fin J × Pick (C*N)
lemma pieces (N J C : ℕ) : Fintype.card (Pieces N J C) = J * (C*N+1)^4 := by
  unfold Pieces
  rw [Fintype.card_prod, Fintype.card_fin, pick_card]

lemma scale_approx (m : ℕ) (T : Fin J → Term N) (ht : ∀ j, (T j).Small C)
    (h : ∀ a b c d : Label N, ∃ z : ℤ,
      |(if a=c ∧ b=d then (1:ℝ) else 0) -
        (∑ i, (2:ℝ)^(T i).e * ((T i).contract a b c d : ℝ)) - 2^m*z| ≤
          (2^m : ℝ)⁻¹) :
    HasDyadicCycleApproximation N (Fintype.card (Pieces N J C)) (1/2^m) (1/2^(2*m)) := by
  let e := (Fintype.equivFin (Pieces N J C)).symm
  let v (i : Pieces N J C) := fragments (T i.1) i.2 m
  suffices H : ∀ x : Fin 4 → Label N, ∃ z : ℤ,
      |1/(2:ℝ)^m * oppositePairIndicator N x -
        (∑ i, (v (e i)).contract x) - z| ≤ 1/2^(2*m) by
    choose z hz using H
    exact ⟨v ∘ e, z, hz⟩
  intro x
  obtain ⟨z,hz⟩ := h (x 0) (x 1) (x 2) (x 3)
  choose a ha using fun i => split_scaled (T i) (ht i) m x
  have hp : (∑ i, (v (e i)).contract x) =
      (∑ i, (2:ℝ)^(T i).e * ((T i).contract (x 0) (x 1) (x 2) (x 3) : ℝ)) / 2^m
      - (∑ i, a i : ℤ) := by
    rw [e.sum_comp (fun j => (v j).contract x), Fintype.sum_prod_type, split_div]
    simp_rw [ha]
    rw [Finset.sum_add_distrib,Int.cast_sum,add_sub_cancel_right]
  refine ⟨z + ∑ i, a i, ?_⟩
  have hf : (oppositePairIndicator N x : ℝ) =
      (if x 0=x 2 ∧ x 1=x 3 then (1:ℝ) else 0) := by simp [oppositePairIndicator]
  rw [hf,hp,Int.cast_add]
  have H := div_le_div_of_nonneg_right hz (by positivity : (0:ℝ) ≤ 2^m)
  rw [← abs_of_pos (by positivity : (0:ℝ) < 2^m), ←abs_div,
    abs_of_pos (by positivity : (0:ℝ) < 2^m)] at H
  rw [show 2*m=m+m by omega, pow_add, ← div_div]
  convert H using 2
  · field_simp
    ring
  · ring

end CycleComparison
end
