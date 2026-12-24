module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Combinatorics.DyadicFourCycles.RealRounding

@[expose] public section
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Tensor.Diagonal
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open ArithmeticProofFramework Filter
noncomputable section
namespace CycleComparison.Diamond

/-- Four real local arrays. A scalar weight can be included in the first array. -/
structure RealTerm (n : ℕ) where
  u : ℕ
  v : ℕ
  width : u + v ≤ n
  table : Fin 4 → Label n → Label u → Label v → ℝ

namespace RealTerm
variable {n j : ℕ}

section
open scoped CycleComparison.Numerals

def raw (t : RealTerm n) (x y z w : Label n) : ℝ :=
  ∑ i, ∑ k, ∑ r, ∑ l,
    t.table 0 x i l * t.table 1 y i r * t.table 2 z k r * t.table 3 w k l

def Bounded (t : RealTerm n) (B : ℕ) : Prop :=
  ∀ a x i r, |t.table a x i r| ≤ 2^(B*n)

end

/-- Integer local tables with the normalization 2^(q−4H). -/
def trunc (t : RealTerm n) (q H : ℕ) : Term n where
  u := t.u
  v := t.v
  width := t.width
  t₁ x i r := Round.num H (t.table 0 x i r)
  t₂ x i r := Round.num H (t.table 1 x i r)
  t₃ x i r := Round.num H (t.table 2 x i r)
  t₄ x i r := Round.num H (t.table 3 x i r)
  e := (q:ℤ) - ((4*H:ℕ):ℤ)

def approx (t : RealTerm n) (H : ℕ) (x y z w : Label n) : ℝ :=
  ∑ i, ∑ k, ∑ r, ∑ l,
    Round.val H (t.table 0 x i l) * Round.val H (t.table 1 y i r) *
    Round.val H (t.table 2 z k r) * Round.val H (t.table 3 w k l)

lemma trunc_price_identity (t : RealTerm n) (q H : ℕ) (x y z w : Label n) :
    (2:ℝ)^(t.trunc q H).e * ((t.trunc q H).contract x y z w : ℤ) =
    2^q * t.approx H x y z w := by
  simp only [trunc,Term.contract,approx,Round.val,Int.cast_sum,Int.cast_mul,
    zpow_sub₀ (by norm_num : (2:ℝ) ≠ 0),zpow_natCast,Finset.mul_sum]
  iterate 4
    refine Fintype.sum_congr _ _ fun i => ?_
  rw [Nat.mul_comm 4 H, pow_mul]
  ring

lemma approx_bound {B : ℕ} (t : RealTerm n) (ht : t.Bounded B)
    (H : ℕ) (x y z w : Label n) :
    |t.raw x y z w - t.approx H x y z w| ≤
      (2:ℝ)^(2*n)*(4*(2^(B*n))^3*(1/2^H)) := by
  let err := 4*((2:ℝ)^(B*n))^3*(1/2^H)
  have h : (∑ _i : Label t.u, ∑ _k : Label t.u, ∑ _r : Label t.v,
      ∑ _l : Label t.v, err) ≤ (2:ℝ)^(2*n)*err := by
    simp only [Label,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      Nat.cast_pow,Nat.cast_ofNat]
    rw [← mul_assoc,← mul_assoc,← mul_assoc,← pow_add,← pow_add,← pow_add]
    have hp : 0 ≤ err := by dsimp [err]; positivity
    have := t.width
    gcongr
    · norm_num
    · omega
  refine le_trans ?_ h
  simp only [raw,approx,← Finset.sum_sub_distrib]
  iterate 4
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  exact Round.prod_bound H (by positivity : (0:ℝ) ≤ 2^(B*n))
    (ht _ _ _ _) (ht _ _ _ _) (ht _ _ _ _) (ht _ _ _ _)

def budget (C B : ℕ) := C + 3*B + 11

lemma all_errors {C B : ℕ} (hn : 1 ≤ n) (hj : j ≤ 2^n) (t : Fin j → RealTerm n)
    (hb : ∀ i, (t i).Bounded B) (x y z w : Label n) :
    let q := C*n
    let H := budget C B*n
    let f := fun i => (t i).trunc q H
    |(2:ℝ)^q * (∑ i, (t i).raw x y z w) -
      (∑ i, (2:ℝ)^(f i).e * ((f i).contract x y z w : ℤ))| ≤
        (2^(6*n):ℝ)⁻¹ := by
  dsimp only
  simp only [trunc_price_identity,← Finset.mul_sum,← mul_sub,abs_mul,
    abs_of_pos (by positivity : (0:ℝ)<2^(C*n)),← Finset.sum_sub_distrib]
  have h := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    approx_bound (t i) (hb i) (budget C B*n) x y z w
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  refine (mul_le_mul_of_nonneg_left
    ((Finset.abs_sum_le_sum_abs _ _).trans h) (by positivity : (0:ℝ) ≤ 2^(C*n))).trans ?_
  have hj' : (j:ℝ) ≤ (2:ℝ)^n := by exact_mod_cast hj
  have hm : (4:ℝ) ≤ 2^(2*n) := by
    exact (by norm_num : (4:ℝ) ≤ 2^2).trans
      (pow_le_pow_right₀ (by norm_num) (by omega))
  refine le_trans ?_ (le_of_eq (show (2:ℝ)^(C*n) * (2^n *
      (2^(2*n)*(2^(2*n)*(2^(B*n))^3*(1/2^(budget C B*n))))) = (2^(6*n):ℝ)⁻¹ by
    rw [show budget C B*n=C*n+(n+(2*n+(2*n+(B*n*3+6*n)))) by unfold budget; ring]
    simp only [pow_add, pow_mul (2:ℝ) (B*n) 3]
    field_simp))
  gcongr

end RealTerm
end CycleComparison.Diamond
end
