module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.LinearAlgebra.ConstantMargins.CoverMass

@[expose] public section
namespace Margin
open Finset
set_option autoImplicit false

variable {k m n : ℕ}

variable {B : Fin k → Fin k → ℕ}

theorem legal_iff (A : Fin k → Fin k → Fin (m+1)) :
    A ∈ lowerMatrices m B ↔ hasMargins m (entries A) ∧ ∀ i j, (A i j).val ≤ B i j :=
  by simp only [lowerMatrices, mem_filter, mem_univ, true_and]
     rfl

theorem bound (h : hasMargins n B) (i j : Fin k) : B i j ≤ n :=
  (single_le_sum (f := B i) (fun _ _ => Nat.zero_le _) (mem_univ j)).trans_eq (h.1 i)

theorem complement (h : hasMargins n B) {A : Fin k → Fin k → Fin (m+1)}
    (ha : A ∈ lowerMatrices m B) :
    hasMargins (n-m) (fun i j => B i j - (A i j).val) :=
  let ⟨a, ab⟩ := (legal_iff A).mp ha
  ⟨fun i => (sum_tsub_distrib univ (fun j _ => ab i j)).trans
      (congrArg₂ Nat.sub (h.1 i) (a.1 i)),
    fun j => (sum_tsub_distrib univ (fun i _ => ab i j)).trans
      (congrArg₂ Nat.sub (h.2 j) (a.2 j))⟩

theorem room (hm : m ≤ n) (h : hasMargins n B) {A : Fin k → Fin k → Fin (m+1)}
    (ha : A ∈ lowerMatrices m B) (i j : Fin k) :
    m - (A i j).val ≤ n - B i j := by
  have he := bound (complement h ha) i j
  omega

theorem positiveDenom (hm : m ≤ n) (h : hasMargins n B) {A : Fin k → Fin k → Fin (m+1)}
    (ha : A ∈ lowerMatrices m B) (i j : Fin k) :
    0 < (n - B i j).choose (m - (A i j).val) :=
  Nat.choose_pos (room hm h ha i j)

theorem coeff_pos (n : ℕ) (B : Fin k → Fin k → ℕ) : 0 < coeff n B :=
  mul_pos (zpow_pos (Nat.cast_pos.mpr (Nat.factorial_pos n)) _)
    (prod_pos fun _ _ => div_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))
      (Nat.cast_pos.mpr (Nat.factorial_pos _)))

theorem ratio (hm : m ≤ n) (h : hasMargins n B) {A : Fin k → Fin k → Fin (m+1)}
    (ha : A ∈ lowerMatrices m B) :
    coeff m (entries A) * coeff (n-m) (fun i j => B i j - (A i j).val) / coeff n B =
      (n.choose m : ℚ) ^ ((k : ℤ)^2 - 2*(k : ℤ)) * weight m n B A :=
  (CoverMass.profile k m n (fun ij : Fin k × Fin k => (A ij.1 ij.2).val)
    (fun ij => B ij.1 ij.2) hm (fun ij => ((legal_iff A).mp ha).2 ij.1 ij.2)
    (fun ij => Nat.le_of_lt_succ (A ij.1 ij.2).isLt)
    (fun ij => room hm h ha ij.1 ij.2)).trans
    (congrArg (_ * ·) (Fintype.prod_prod_type _))

/-- Equation (1.4), now summed over the entire fibre. -/
theorem profileSum (hm : m ≤ n) (h : hasMargins n B) :
    convolution m n B / coeff n B =
      (n.choose m : ℚ) ^ ((k : ℤ)^2 - 2*(k : ℤ)) * total m n B :=
  (sum_div _ _ _).trans ((sum_congr rfl (fun _ ha => ratio hm h ha)).trans
    (mul_sum _ _ _).symm)

/-- Coefficient form of the constant-margin problem, with the signed exponent. -/
theorem comparison (hm : m ≤ n) (h : hasMargins n B) :
    (n.choose m : ℚ) ^ (2*(k : ℤ) - (k : ℤ)^2) ≤ total m n B ↔
    coeff n B ≤ convolution m n B := by
  rw [← one_le_div (coeff_pos n B), profileSum hm h, mul_comm _ (total m n B),
      show 2*(k : ℤ) - (k : ℤ)^2 = -((k : ℤ)^2 - 2*(k : ℤ)) by ring,
      zpow_neg, inv_le_iff_one_le_mul₀ (zpow_pos (Nat.cast_pos.mpr (Nat.choose_pos hm)) _)]

/-- Reconcile the finite encoding with arbitrary matrices over the naturals. -/
theorem unique_matrix (A : Fin k → Fin k → ℕ) (ha : hasMargins m A) (hab : ∀ i j, A i j ≤ B i j) :
    ∃! U : Fin k → Fin k → Fin (m+1), U ∈ lowerMatrices m B ∧ entries U = A :=
  ⟨fun i j => ⟨A i j, Nat.lt_succ_of_le (bound ha i j)⟩, ⟨(legal_iff _).mpr ⟨ha,hab⟩, rfl⟩,
    fun _ h => funext fun i => funext fun j => Fin.ext (congrFun (congrFun h.2 i) j)⟩

variable {l : ℕ}

/-- Membership in the unrestricted fibre. -/
theorem mem_matrices (A : Fin k → Fin k → Fin (m+1)) :
    A ∈ matrices k m ↔ hasMargins m (entries A) :=
  (legal_iff A).trans (and_iff_left (fun i j => Nat.le_of_lt_succ (A i j).isLt))

/-- Add two bounded matrices, including their upper bounds. -/
def combine (A : Fin k → Fin k → Fin (m+1)) (C : Fin k → Fin k → Fin (l+1)) :
    Fin k → Fin k → Fin (m+l+1) :=
  fun i j => ⟨(A i j).val + (C i j).val, Nat.lt_succ_of_le
    (Nat.add_le_add (Nat.le_of_lt_succ (A i j).isLt) (Nat.le_of_lt_succ (C i j).isLt))⟩

theorem combine_mem {A : Fin k → Fin k → Fin (m+1)} {C : Fin k → Fin k → Fin (l+1)}
    (ha : A ∈ matrices k m) (hc : C ∈ matrices k l) :
    combine A C ∈ matrices k (m+l) :=
  let a := (mem_matrices _).mp ha
  let c := (mem_matrices _).mp hc
  (mem_matrices _).mpr ⟨fun i => (sum_add_distrib (f := entries A i) (g := entries C i)).trans
      (congrArg₂ Nat.add (a.1 i) (c.1 i)),
    fun j => (sum_add_distrib (f := fun i => entries A i j)
      (g := fun i => entries C i j)).trans (congrArg₂ Nat.add (a.2 j) (c.2 j))⟩

private abbrev Box (k m : ℕ) := Fin k → Fin k → Fin (m+1)

private noncomputable def splitPairs (k m l : ℕ) :
    Finset (Σ _ : Box k (m+l), Box k m) :=
  (matrices k (m+l)).sigma fun B => lowerMatrices m (entries B)

private def groupPair (p : Box k m × Box k l) : (Σ _ : Box k (m+l), Box k m) :=
  ⟨combine p.1 p.2, p.1⟩

private theorem pair_mem (p : Box k m × Box k l)
    (hp : p ∈ (matrices k m) ×ˢ (matrices k l)) :
    groupPair p ∈ splitPairs k m l :=
  let h := mem_product.mp hp
  mem_sigma.mpr ⟨combine_mem h.1 h.2,
    (legal_iff p.1).mpr ⟨(mem_matrices _).mp h.1, fun _ _ => Nat.le_add_right _ _⟩⟩

private theorem left_of {p q : Box k m × Box k l} (e : groupPair p = groupPair q) :
    p.1 = q.1 :=
  congrArg (fun u : (Σ _ : Box k (m+l), Box k m) => u.2) e

private theorem groupPair_injective : Function.Injective (@groupPair k m l) :=
  fun p _ e => Prod.ext (left_of e)
    (funext fun i => funext fun j => Fin.ext
      (Nat.add_left_cancel
        ((congrArg (fun a : Box k m => (a i j).val + (p.2 i j).val) (left_of e).symm).trans
          (congrArg (fun u : (Σ _ : Box k (m+l), Box k m) => (u.1 i j).val) e))))

private theorem pair_surj (p : (Σ _ : Box k (m+l), Box k m)) (hp : p ∈ splitPairs k m l) :
    ∃ a, ∃ _ : a ∈ (matrices k m) ×ˢ (matrices k l), groupPair a = p := by
  obtain ⟨hb, ha⟩ := mem_sigma.mp hp
  have hc : hasMargins l (fun i j => (p.1 i j).val - (p.2 i j).val) :=
    (congrArg (fun z => hasMargins z (fun i j => (p.1 i j).val - (p.2 i j).val))
      (Nat.add_sub_cancel_left m l)).mp (complement ((mem_matrices _).mp hb) ha)
  let C : Box k l := fun i j => ⟨_, Nat.lt_succ_of_le (bound hc i j)⟩
  have he : combine p.2 C = p.1 :=
    funext fun i => funext fun j => Fin.ext (Nat.add_sub_of_le (((legal_iff _).mp ha).2 i j))
  exact ⟨(p.2,C), mem_product.mpr ⟨(mem_matrices _).mpr ((legal_iff _).mp ha).1,
    (mem_matrices _).mpr hc⟩,
    congrArg (fun z => (⟨z,p.2⟩ : Σ _ : Box k (m+l), Box k m)) he⟩

/-- Regroup pairs of matrices by their sum. -/
theorem regroup {R : Type} [AddCommMonoid R] (m l : ℕ)
    (F : (Fin k → Fin k → ℕ) → (Fin k → Fin k → ℕ) → R) :
    (∑ A ∈ matrices k m, ∑ C ∈ matrices k l, F (entries A) (entries C)) =
      ∑ B ∈ matrices k (m+l), ∑ A ∈ lowerMatrices m (entries B),
        F (entries A) (fun i j => (B i j).val - (A i j).val) := by
  rw [← sum_product', sum_sigma']
  exact sum_bij (fun p _ => groupPair p) pair_mem
    (fun _ _ _ _ e => groupPair_injective e) pair_surj
    (fun p _ => congrArg (F (entries p.1)) (funext fun i => funext fun j =>
      (Nat.add_sub_cancel_left (p.1 i j).val (p.2 i j).val).symm))

private theorem monomial_sum (X : Fin k → Fin k → ℝ)
    (A C : Fin k → Fin k → ℕ) :
    monomial X (fun i j => A i j + C i j) = monomial X A * monomial X C :=
  (prod_congr rfl fun i _ =>
    (prod_congr rfl fun j _ => pow_add (X i j) (A i j) (C i j)).trans
      prod_mul_distrib).trans prod_mul_distrib

/-- The evaluated coefficient convolution. -/
theorem expansion (m l : ℕ) (X : Fin k → Fin k → ℝ) :
    evaluate m X * evaluate l X =
    ∑ B ∈ matrices k (m+l), (convolution m (m+l) (entries B) : ℝ) *
      monomial X (entries B) := by
  refine (sum_mul_sum _ _ _ _).trans ((regroup m l
    (fun A C => ((coeff m A : ℝ) * monomial X A) *
      ((coeff l C : ℝ) * monomial X C))).trans (sum_congr rfl fun B _ => ?_))
  rw [convolution, Rat.cast_sum, sum_mul, Nat.add_sub_cancel_left]
  refine sum_congr rfl fun A ha => ?_
  have hm : (fun i j => entries A i j + ((B i j).val - (A i j).val)) = entries B :=
    funext fun i => funext fun j => Nat.add_sub_of_le (((legal_iff _).mp ha).2 i j)
  rw [mul_mul_mul_comm, ← monomial_sum, hm, Rat.cast_mul]
  rfl

private theorem compare_terms {a b : ℚ} (X : Fin k → Fin k → ℝ) (C : Fin k → Fin k → ℕ)
    (hx : ∀ i j, 0 ≤ X i j) (h : monomial X C ≠ 0 → a ≤ b) :
    (a : ℝ) * monomial X C ≤ (b : ℝ) * monomial X C :=
  (eq_or_ne (monomial X C) 0).elim
    (fun e => by rw [e, mul_zero, mul_zero])
    (fun hn => mul_le_mul_of_nonneg_right (Rat.cast_le.mpr (h hn))
      (Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j _ => pow_nonneg (hx i j) _))

/-- Transfer any bounds on the supported coefficients to the numerical comparison. -/
theorem pointwise (m l : ℕ) (X : Fin k → Fin k → ℝ) (hx : ∀ i j, 0 ≤ X i j)
    (h : ∀ B : Fin k → Fin k → ℕ, hasMargins (m+l) B → monomial X B ≠ 0 →
      ((m+l).choose m : ℚ) ^ (2*(k : ℤ) - (k : ℤ)^2) ≤ total m (m+l) B) :
    evaluate (m+l) X ≤ evaluate m X * evaluate l X :=
  le_trans (sum_le_sum (s := matrices k (m+l)) fun B hb =>
    have eq := (mem_matrices B).mp hb
    compare_terms X (entries B) hx (fun hn =>
      (comparison (Nat.le_add_right _ _) eq).mp (h _ eq hn))) (expansion m l X).symm.le

private theorem mate (hm : n-m = l) (hb : hasMargins n B)
    (A : Fin k → Fin k → Fin (m+1)) (ha : A ∈ lowerMatrices m B) :
    ∃ U, U ∈ lowerMatrices l B ∧ entries U = fun i j => B i j - (A i j).val :=
  (unique_matrix _ (hm ▸ complement hb ha) (fun _ _ => Nat.sub_le _ _)).exists

private theorem twice {A V : Fin k → Fin k → Fin (m+1)}
    {U : Fin k → Fin k → Fin (l+1)} (ha : A ∈ lowerMatrices m B)
    (e : entries U = fun i j => B i j - (A i j).val)
    (f : entries V = fun i j => B i j - (U i j).val) : V = A :=
  funext fun i => funext fun j => Fin.ext
    (((congrFun (congrFun f i) j).trans
      (congrArg (B i j - ·) (congrFun (congrFun e i) j))).trans
      (Nat.sub_sub_self (((legal_iff _).mp ha).2 i j)))

private theorem mate_weight (hm : m ≤ n) (hb : hasMargins n B)
    {A : Fin k → Fin k → Fin (m+1)} {U : Fin k → Fin k → Fin (n-m+1)}
    (ha : A ∈ lowerMatrices m B)
    (e : entries U = fun i j => B i j - (A i j).val) :
    weight m n B A = weight (n-m) n B U :=
  prod_congr rfl fun i _ => prod_congr rfl fun j _ =>
    have ea : (A i j).val ≤ B i j := ((legal_iff _).mp ha).2 i j
    have eb := bound hb i j
    have eu : (U i j).val = B i j - (A i j).val := congrFun (congrFun e i) j
    have ea' := Nat.le_of_lt_succ (A i j).isLt
    have en : n-m-(U i j).val = n-B i j-(m-(A i j).val) := by omega
    by rw [en, Nat.choose_symm (room hm hb ha i j), eu, Nat.choose_symm ea]

/-- Complementation is a weight-preserving bijection of the two fibres. -/
theorem symmetric (hm : m ≤ n) (hb : hasMargins n B) :
    total m n B = total (n-m) n B :=
  have f := mate (show n-m = n-m from rfl) hb
  have g := mate (Nat.sub_sub_self hm) hb
  sum_bij' (fun a h => (f a h).choose) (fun b h => (g b h).choose)
    (fun a h => (f a h).choose_spec.1) (fun b h => (g b h).choose_spec.1)
    (fun a h => twice h (f a h).choose_spec.2 (g _ (f a h).choose_spec.1).choose_spec.2)
    (fun b h => twice h (g b h).choose_spec.2 (f _ (g b h).choose_spec.1).choose_spec.2)
    (fun a h => mate_weight hm hb h (f a h).choose_spec.2)

end Margin
