module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Geometry.RecordTriangles.PrimeBounds
public import Math.Geometry.RecordTriangles.WindowSums

/-!
# The product bound in the marked-point discrepancy estimate

For each prime divisor of the input there is a local sum of absolute
weights. The exceptional factors are used at most once per prime.
-/

@[expose] public section
namespace LatticeTriangles.ErrorSum
open Real Finset
set_option autoImplicit false

noncomputable def productBound (d : ℕ) : ℝ :=
  ∏ p ∈ d.primeFactors, cost (parameter p) (d.factorization p)

theorem prime_range {p : ℕ} (hp : p.Prime) : parameter p ≤ 9 / 20 := by
  by_cases h : p % 4 = 1
  · have hp' := hp.two_le
    have h5 : (5:ℝ) ≤ p := by exact_mod_cast (show 5 ≤ p by omega)
    exact parameter_upper hp.pos (by norm_num) (by linarith only [h5])
  · norm_num [parameter,h]

theorem margin_product (s : Finset ℕ) : (∏ p ∈ s, margin p) ≤ 9 := by
  let t : Finset ℕ := {2,3,5,7,13,17}
  have he : (∏ p ∈ t, margin p) = ∏ p ∈ s ∪ t, margin p := by
    refine prod_subset subset_union_right ?_
    intro p _ hp
    simp only [t,mem_insert,mem_singleton,not_or] at hp
    simp [margin,hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.1,hp.2.2.2.2.1,hp.2.2.2.2.2]
  calc
    _ ≤ ∏ p ∈ s ∪ t, margin p :=
      prod_le_prod_of_subset_of_one_le₀ subset_union_left
        (fun p _ => le_trans zero_le_one (margin_one p)) (fun p _ _ => margin_one p)
    _ ≤ 9 := by rw [← he]; norm_num [t,margin,prod_insert]

theorem base_product {d : ℕ} (hd : 0 < d) :
    (∏ p ∈ d.primeFactors, base p ^ d.factorization p) = base d := by
  have hc : (∏ p ∈ d.primeFactors, base p ^ d.factorization p) ^ 3 = (d:ℝ) := by
    rw [← prod_pow]
    calc
      _ = ∏ p ∈ d.primeFactors, (p:ℝ) ^ d.factorization p := by
        apply prod_congr rfl
        intro p _
        rw [← pow_mul, mul_comm, pow_mul, base_cube]
      _ = (d:ℝ) := by exact_mod_cast (Nat.prod_primeFactors_pow_factorization hd.ne').symm
  apply le_antisymm
  · exact base_ge hc.le
  · apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0)
    · exact prod_nonneg fun p hp =>
        pow_nonneg (base_pos (Nat.prime_of_mem_primeFactors hp).pos).le _
    · rw [base_cube,hc]

theorem product_bound {d : ℕ} (hd : 0 < d) : productBound d ≤ 9 * base d := by
  unfold productBound
  calc
    _ ≤ ∏ p ∈ d.primeFactors, margin p * base p ^ d.factorization p := by
      apply prod_le_prod₀
      · intro p hp
        exact le_trans (by positivity)
          (cost_lower (parameter_nonneg p) (prime_range (Nat.prime_of_mem_primeFactors hp)) _)
      · exact fun p hp => prime_bound (Nat.prime_of_mem_primeFactors hp) _
    _ ≤ 9 * base d := by
      rw [prod_mul_distrib,base_product hd]
      exact mul_le_mul_of_nonneg_right (margin_product _) (base_pos hd).le

end LatticeTriangles.ErrorSum

namespace LatticeTriangles.Squares
open ErrorSum Weight
open OMA.S_oeis_a372916
open OMA.R_oeis_a372916_R1_H2_R1
set_option autoImplicit false

theorem product_error {ι : Type*} {n : ℕ} (s : Finset ι) (w : ι → WindowTerm)
    (hn : 0 < n) (hw : ∀ i ∈ s, (w i).Valid n)
    (hc : (∑ i ∈ s, (w i).cost) ≤ productBound (2*n)) :
    |(∑ i ∈ s, (w i).count n) - (n:ℝ)^2 * ∑ i ∈ s, (w i).center| ≤ discrepancy n := by
  apply global_error s w hn hw
  have he := product_bound (d := 2*n) (by omega)
  simpa only [base,Nat.cast_mul,Nat.cast_ofNat] using hc.trans he

/-- An expansion is required for each input. The three identities or
bounds concern the same signed family, including its multiplicities. -/
def HasExpansion (n : ℕ) : Prop :=
  ∃ (s : Finset ℕ) (w : ℕ → WindowTerm),
    (∀ i ∈ s, (w i).Valid n) ∧
    (∑ i ∈ s, (w i).count n) = (adjusted n:ℝ) ∧
    (∑ i ∈ s, (w i).center) = mainWeight splitArea zetaTwo n ∧
    (∑ i ∈ s, (w i).cost) ≤ productBound (2*n)

theorem marked_of_expansion (h : ∀ n, 3 ≤ n → HasExpansion n) :
    MarkedEstimate splitArea := by
  intro n hn
  obtain ⟨s,w,hw,hi,hm,hc⟩ := h n hn
  rw [← hi,← hm]
  exact product_error s w (by omega) hw hc

end LatticeTriangles.Squares
end
