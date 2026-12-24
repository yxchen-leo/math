module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.LinearAlgebra.ConstantMargins.MatrixBridge

@[expose] public section
namespace Margin
open Finset
set_option autoImplicit false

variable {k m n l : ℕ}

theorem scaled_mem (p : Equiv.Perm (Fin k)) (n : ℕ) : hasMargins n (scaled p n) :=
  ⟨fun i => by simp [scaled], fun j => by simp [scaled, ← Equiv.symm_apply_eq]⟩

theorem scaled_only (p : Equiv.Perm (Fin k)) {A : Fin k → Fin k → Fin (m+1)}
    (ha : A ∈ lowerMatrices m (scaled p n)) : entries A = scaled p m :=
  let ⟨a, ab⟩ := (legal_iff A).mp ha
  have hz : ∀ i j, j ≠ p i → entries A i j = 0 := fun i j ne =>
    Nat.eq_zero_of_le_zero ((ab i j).trans_eq (ite_eq_right ne))
  funext fun i => funext fun j =>
    if he : j = p i then he.symm ▸
      ((sum_eq_single_of_mem (p i) (mem_univ _) (fun b _ => hz i b)).symm.trans
        (a.1 i)).trans (ite_eq_left rfl).symm
    else (hz i j he).trans (ite_eq_right he).symm

private theorem scaled_entry (p : Equiv.Perm (Fin k)) (hm : m ≤ n) (i j : Fin k) :
    ((scaled p n i j).choose (scaled p m i j) : ℚ) /
      ((n-scaled p n i j).choose (m-scaled p m i j) : ℚ) =
    (n.choose m : ℚ)⁻¹ * (if j = p i then (n.choose m : ℚ)^2 else 1) :=
  if he : j = p i then
    have hb : (n.choose m : ℚ) ≠ 0 := (Nat.cast_pos.mpr (Nat.choose_pos hm)).ne'
    by simp [scaled, he, sq, ← mul_assoc, inv_mul_cancel₀ hb]
  else by simp [scaled, he]

private theorem split_power (k : ℕ) {c : ℚ} (hc : c ≠ 0) :
    ((c⁻¹)^k * c^2)^k = c^(2*(k : ℤ) - (k : ℤ)^2) := by
  rw [inv_pow, ← zpow_natCast c k, ← zpow_neg, ← zpow_natCast c 2, ← zpow_add₀ hc,
    ← zpow_natCast _ k, ← zpow_mul]
  exact congrArg (c ^ ·) (by push_cast; ring)

/-- All scaled permutation matrices attain equality, in every order. -/
theorem perm_equality (p : Equiv.Perm (Fin k)) (hm : m ≤ n) :
    total m n (scaled p n) = (n.choose m : ℚ) ^ (2*(k : ℤ) - (k : ℤ)^2) := by
  obtain ⟨A, ⟨ha, hv⟩, hu⟩ := unique_matrix (scaled p m) (scaled_mem p m)
    (B := scaled p n) (fun i j => by grind [scaled])
  rw [total, eq_singleton_iff_unique_mem.mpr ⟨ha, fun U h => hu U ⟨h, scaled_only p h⟩⟩,
    sum_singleton, weight]
  simp only [show ∀ i j, (A i j).val = scaled p m i j from
    fun i j => congrFun (congrFun hv i) j, scaled_entry p hm, prod_mul_distrib, prod_const,
    prod_ite_eq', mem_univ, ↓reduceIte, card_univ, Fintype.card_fin]
  rw [← mul_pow, split_power k (Nat.cast_pos.mpr (Nat.choose_pos hm)).ne']

theorem one_scaled {C : Fin 1 → Fin 1 → ℕ} (hc : hasMargins n C) :
    C = scaled (Equiv.refl _) n :=
  funext fun i => funext fun j =>
    ((sum_eq_single_of_mem j (mem_univ _) (fun b _ ne =>
      False.elim (ne (Subsingleton.elim b j)))).symm.trans (hc.1 i)).trans
      (ite_eq_left (Subsingleton.elim _ _)).symm

/-- In order one there is only a scaled identity matrix. -/
theorem one_eq (hm : m ≤ n) {C : Fin 1 → Fin 1 → ℕ} (hc : hasMargins n C) :
    total m n C = (n.choose m : ℚ) ^ (2*(1 : ℤ) - (1 : ℤ)^2) :=
  (one_scaled hc).symm ▸ by simpa using perm_equality (Equiv.refl (Fin 1)) hm

theorem entries_two {C : Fin 2 → Fin 2 → ℕ} (hc : hasMargins n C) :
    C 0 1 = n - C 0 0 ∧ C 1 0 = n - C 0 0 ∧ C 1 1 = C 0 0 := by
  have s := (Fin.sum_univ_two (C 0)).symm.trans (hc.1 0)
  have t := (Fin.sum_univ_two (fun i => C i 0)).symm.trans (hc.2 0)
  have u := (Fin.sum_univ_two (C 1)).symm.trans (hc.1 1)
  omega

theorem weightTwo {C : Fin 2 → Fin 2 → ℕ} (hc : hasMargins n C)
    {A : Fin 2 → Fin 2 → Fin (m+1)} (ha : A ∈ lowerMatrices m C) :
    weight m n C A = 1 := by
  refine prod_eq_one fun i _ => ?_
  have sa : (A i 0).val + (A i 1).val = m :=
    (Fin.sum_univ_two (entries A i)).symm.trans (((legal_iff _).mp ha).1.1 i)
  have sb := (Fin.sum_univ_two (C i)).symm.trans (hc.1 i)
  rw [Fin.prod_univ_two, Nat.sub_eq_of_eq_add' sa.symm, Nat.sub_eq_of_eq_add sa.symm,
      Nat.sub_eq_of_eq_add' sb.symm, Nat.sub_eq_of_eq_add sb.symm]
  have hn (j : Fin 2) : ((C i j).choose (A i j).val : ℚ) ≠ 0 :=
    (Nat.cast_pos.mpr (Nat.choose_pos (((legal_iff _).mp ha).2 i j))).ne'
  rw [div_mul_div_cancel₀ (hn 1), div_self (hn 0)]

private def square (m a : ℕ) (ha : a ≤ m) (i j : Fin 2) : Fin (m+1) :=
  if i = j then ⟨a,Nat.lt_succ_of_le ha⟩ else ⟨m-a,Nat.lt_succ_of_le (Nat.sub_le _ _)⟩

private theorem square_mem {C : Fin 2 → Fin 2 → ℕ} (hc : hasMargins n C) {a : ℕ} (ha : a ≤ m)
    (h₀ : a ≤ C 0 0) (h₁ : m-a ≤ n-C 0 0) : square m a ha ∈ lowerMatrices m C := by
  obtain ⟨h01,h10,h11⟩ := entries_two hc
  simp [legal_iff, entries, hasMargins, Fin.sum_univ_two, Fin.forall_fin_two, square,
    h01, h10, h11, h₀, h₁, Nat.add_sub_of_le ha, Nat.sub_add_cancel ha]

private theorem square_ext {A D : Fin 2 → Fin 2 → Fin (m+1)}
    (ha : hasMargins m (entries A)) (hd : hasMargins m (entries D))
    (e : (A 0 0).val = (D 0 0).val) : A = D :=
  let ⟨a,b,c⟩ := entries_two ha
  let ⟨x,y,z⟩ := entries_two hd
  funext fun i => funext fun j => Fin.ext
    (have h : ∀ u v, entries A u v = entries D u v :=
      Fin.forall_fin_two.mpr
        ⟨Fin.forall_fin_two.mpr ⟨e, a.trans ((congrArg (m - ·) e).trans x.symm)⟩,
         Fin.forall_fin_two.mpr
           ⟨b.trans ((congrArg (m - ·) e).trans y.symm), c.trans (e.trans z.symm)⟩⟩
     h i j)

theorem twoCount (m : ℕ) {C : Fin 2 → Fin 2 → ℕ} (hc : hasMargins n C) :
    (lowerMatrices m C).card = min m (C 0 0) + 1 - (m-(n-C 0 0)) := by
  refine (card_bij (fun A _ => (A 0 0).val) ?_ ?_ ?_).trans (Nat.card_Icc _ _)
  · exact fun A h =>
      let ⟨ha,ab⟩ := (legal_iff _).mp h
      have h1 : m-(A 0 0).val ≤ n-C 0 0 :=
        (entries_two ha).1.symm.le.trans ((ab 0 1).trans_eq (entries_two hc).1)
      mem_Icc.mpr ⟨tsub_le_iff_tsub_le.mp h1, le_min (Nat.le_of_lt_succ (A 0 0).isLt) (ab 0 0)⟩
  · exact fun _ h _ g => square_ext ((legal_iff _).mp h).1 ((legal_iff _).mp g).1
  · exact fun b h =>
      let t := mem_Icc.mp h
      let ⟨h₁,h₂⟩ := le_min_iff.mp t.2
      ⟨square m b h₁, square_mem hc h₁ h₂ (tsub_le_iff_tsub_le.mp t.1), rfl⟩

/-- Exact order-two evaluation by counting possible upper-left entries. -/
theorem totalTwo (hm : m ≤ n) {C : Fin 2 → Fin 2 → ℕ} (hc : hasMargins n C) :
    total m n C = (min (min m (n-m)) (min (C 0 0) (n-C 0 0)) : ℕ) + (1 : ℚ) := by
  have cnt : (lowerMatrices m C).card =
      min (min m (n-m)) (min (C 0 0) (n-C 0 0)) + 1 := by
    rw [twoCount m hc]
    have := bound hc 0 0
    omega
  rw [total, sum_congr rfl (fun _ ha => weightTwo hc ha), sum_const, cnt, nsmul_eq_mul, mul_one,
      Nat.cast_add, Nat.cast_one]

/-- The lower bound and both equality cases in order two. -/
theorem orderTwo (hp : 0 < m) (hm : m < n) {C : Fin 2 → Fin 2 → ℕ} (hc : hasMargins n C) :
    1 ≤ total m n C ∧ (total m n C = 1 ↔ C 0 0 = 0 ∨ C 0 0 = n) :=
  have he : min (min m (n-m)) (min (C 0 0) (n-C 0 0)) = 0 ↔ C 0 0 = 0 ∨ C 0 0 = n :=
    have b := bound hc 0 0
    by omega
  (totalTwo hm.le hc).symm ▸
    And.intro (le_add_of_nonneg_left (Nat.cast_nonneg _))
      (add_eq_right.trans (Nat.cast_eq_zero.trans he))

/-- The catalogue statement restricted solely by the order bound k ≤ 2. -/
theorem smallOrders : ∀ k M N : ℕ, 0 < k → k ≤ 2 → 0 < M → M < N →
    ∀ B : Fin k → Fin k → ℕ, hasMargins N B →
    (N.choose M : ℚ) ^ (2 * (k : ℤ) - (k : ℤ) ^ 2) ≤
      ∑ A ∈ lowerMatrices M B, ∏ i, ∏ j,
        ((B i j).choose (A i j).val : ℚ) / ((N - B i j).choose (M - (A i j).val) : ℚ) := by
  intro k M N hk hb hp hm B h
  change _ ≤ total M N B
  rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl
  · simpa using (one_eq hm.le h).symm.le
  · exact le_trans (by norm_num) (orderTwo hp hm h).1

/-- The evaluated inequality for every nonnegative matrix of order one or two. -/
theorem numericalSmall (hk : 0 < k) (hb : k ≤ 2) (hp : 0 < m) (hl : 0 < l)
    (X : Fin k → Fin k → ℝ) (hx : ∀ i j, 0 ≤ X i j) :
    evaluate (m+l) X ≤ evaluate m X * evaluate l X :=
  pointwise m l X hx fun _ h _ =>
    smallOrders k m (m+l) hk hb hp (Nat.lt_add_of_pos_right hl) _ h

end Margin
