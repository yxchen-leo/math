module

public import Math.Library.NumberTheory.SignedDigits

/-!
A four-factor product as a sum of signed digits.
Extracted from CycleDigits.lean in dyadic-four-cycles. See NOTICE and notices/sources.json.
-/

@[expose] public section

noncomputable section
namespace CycleComparison

abbrev Pick (k : ℕ) := Fin (k+1) × Fin (k+1) × Fin (k+1) × Fin (k+1)
def weight {k : ℕ} (d : Pick k) : ℕ := d.1.val + d.2.1.val + d.2.2.1.val + d.2.2.2.val

lemma pick_card (k : ℕ) : Fintype.card (Pick k) = (k+1)^4 := by
  simp only [Pick, Fintype.card_prod, Fintype.card_fin]
  ring

theorem product_digits {k : ℕ} {A B C D : ℤ}
    (ha : |A| ≤ 2^k) (hb : |B| ≤ 2^k) (hc : |C| ≤ 2^k) (hd : |D| ≤ 2^k) :
    A * B * C * D =
      ∑ d : Pick k, 2^(weight d) *
      ((digit k A d.1:ℤ) * (digit k B d.2.1:ℤ) *
       (digit k C d.2.2.1:ℤ) * (digit k D d.2.2.2:ℤ)) := by
  calc
    _ = (∑ i, 2^i.val * (digit k A i : ℤ)) *
        ((∑ i, 2^i.val * (digit k B i : ℤ)) *
        ((∑ i, 2^i.val * (digit k C i : ℤ)) *
         (∑ i, 2^i.val * (digit k D i : ℤ)))) := by
          rw [← digit_eq k A ha, ← digit_eq k B hb, ← digit_eq k C hc, ← digit_eq k D hd]
          ring
    _ = _ := by
      simp only [Pick, Fintype.sum_prod_type, Finset.sum_mul]
      simp only [Finset.mul_sum]
      iterate 4
        refine Fintype.sum_congr _ _ fun i => ?_
      simp only [weight, pow_add]
      ring

end CycleComparison
end
