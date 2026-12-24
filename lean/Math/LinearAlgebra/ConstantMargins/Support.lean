module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.LinearAlgebra.ConstantMargins.SmallOrders
public import Mathlib.Combinatorics.Hall.Basic

@[expose] public section
namespace Margin
open Finset
set_option autoImplicit false

variable {k m n l : ℕ}
variable {B : Fin k → Fin k → ℕ}

/-- The mass of a set of rows fits in the columns it meets. -/
theorem hall (hn : 0 < n) (hb : hasMargins n B) (s : Finset (Fin k)) :
    s.card ≤ (s.biUnion (fun i => univ.filter fun j => 0 < B i j)).card :=
  let t := s.biUnion (fun i => univ.filter fun j => 0 < B i j)
  have rows : ∀ i ∈ s, ∑ j ∈ t, B i j = n := fun i hi =>
    (sum_subset (subset_univ t) fun j _ h => Nat.eq_zero_of_not_pos
      (fun hp => h (mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨mem_univ _, hp⟩⟩))).trans (hb.1 i)
  have cols : ∀ j : Fin k, ∑ i ∈ s, B i j ≤ n := fun j =>
    (sum_le_sum_of_subset (subset_univ s)).trans_eq (hb.2 j)
  have le : s.card * n ≤ t.card * n :=
    calc
      _ = ∑ i ∈ s, ∑ j ∈ t, B i j := by simp [sum_congr rfl rows]
      _ = ∑ j ∈ t, ∑ i ∈ s, B i j := sum_comm
      _ ≤ ∑ _j ∈ t, n := sum_le_sum fun j _ => cols j
      _ = _ := by simp
  Nat.le_of_mul_le_mul_right le hn

/-- A positive common margin forces a perfect matching in the support. -/
theorem has_match (hn : 0 < n) (hb : hasMargins n B) :
    ∃ p : Equiv.Perm (Fin k), ∀ i, 0 < B i (p i) :=
  let ⟨g, inj, hg⟩ := (all_card_le_biUnion_card_iff_exists_injective
    (fun i => univ.filter fun j => 0 < B i j)).mp (hall hn hb)
  ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp inj), fun i =>
    (mem_filter.mp (hg i)).2⟩

private theorem subtract_match {p : Equiv.Perm (Fin k)} (hb : hasMargins (n+1) B)
    (hp : ∀ i, 0 < B i (p i)) :
    hasMargins n (fun i j => B i j - scaled p 1 i j) ∧ ∀ i j, scaled p 1 i j ≤ B i j :=
  have le : ∀ i j, scaled p 1 i j ≤ B i j := fun i j => by grind [scaled]
  ⟨⟨fun i => (sum_tsub_distrib univ (fun j _ => le i j)).trans
      (congrArg₂ Nat.sub (hb.1 i) ((scaled_mem p 1).1 i)),
    fun j => (sum_tsub_distrib univ (fun i _ => le i j)).trans
      (congrArg₂ Nat.sub (hb.2 j) ((scaled_mem p 1).2 j))⟩, le⟩

/-- A decomposition into n supported permutation matrices. -/
theorem decompose (hb : hasMargins n B) :
    ∃ P : Fin n → Equiv.Perm (Fin k),
      (∀ t i, 0 < B i (P t i)) ∧ ∀ i j, B i j = ∑ t, scaled (P t) 1 i j := by
  induction n generalizing B
  case succ n ih =>
    obtain ⟨p, hp⟩ := has_match (Nat.succ_pos n) hb
    obtain ⟨P, hP, eq⟩ := ih (subtract_match hb hp).1
    exact ⟨Fin.cons p P, Fin.cases hp (fun t i => (hP t i).trans_le (Nat.sub_le _ _)),
      fun i j => by simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
        ← eq i j, Nat.add_sub_of_le ((subtract_match hb hp).2 i j)]⟩
  case zero => exact ⟨Fin.elim0, fun t => Fin.elim0 t, fun i j =>
    by simp [Nat.eq_zero_of_le_zero (bound hb i j)]⟩

variable {X : Fin k → Fin k → ℝ}

/-- The exact support of a monomial, including zero entries of X. -/
theorem mono_ne : monomial X B ≠ 0 ↔ ∀ i j, 0 < B i j → X i j ≠ 0 :=
  ⟨fun h i j hp e =>
    prod_ne_zero_iff.mp (prod_ne_zero_iff.mp h i (mem_univ _)) j (mem_univ _)
      (by rw [e, zero_pow hp.ne']),
    fun h => prod_ne_zero_iff.mpr fun i _ => prod_ne_zero_iff.mpr fun j _ =>
      if he : B i j = 0 then by simp [he]
      else pow_ne_zero _ (h i j (Nat.pos_of_ne_zero he))⟩

theorem mono_scaled (p : Equiv.Perm (Fin k)) (n : ℕ) (X : Fin k → Fin k → ℝ) :
    monomial X (scaled p n) = (∏ i, X i (p i)) ^ n := by
  simp [monomial, scaled, prod_pow]

theorem scaled_of_unique (hn : 0 < n) (hb : hasMargins n B) (hs : monomial X B ≠ 0)
    (hu : ∀ p q, supports X p → supports X q → p = q) :
    ∃ p, B = scaled p n :=
  let ⟨P,hP,eq⟩ := decompose hb
  have h : ∀ t, supports X (P t) := fun t i => mono_ne.mp hs i _ (hP t i)
  let p := P ⟨0,hn⟩
  have same : ∀ t, P t = p := fun t => hu _ _ (h t) (h ⟨0,hn⟩)
  ⟨p, funext fun i => funext fun j =>
    (eq i j).trans (by simp [same, scaled])⟩

/-- If there is no perfect matching, every positive degree vanishes. -/
theorem zero_eval (hn : 0 < n) (h : ¬∃ p, supports X p) : evaluate n X = 0 :=
  sum_eq_zero fun A ha =>
    have hz : monomial X (entries A) = 0 := Classical.byContradiction fun ne =>
      h (let ⟨p,hp⟩ := has_match hn ((mem_matrices _).mp ha)
         ⟨p, fun i => mono_ne.mp ne i _ (hp i)⟩)
    mul_eq_zero_of_right _ hz

private theorem two_match (hm : 0 < m) (hl : 0 < l)
    {p q : Equiv.Perm (Fin k)} (hp : supports X p) (hq : supports X q) (hne : p ≠ q) :
    ∃ B, hasMargins (m+l) B ∧ monomial X B ≠ 0 ∧ ¬∃ r, B = scaled r (m+l) :=
  let C := fun i j => scaled p m i j + scaled q l i j
  have hc : hasMargins (m+l) C :=
    ⟨fun i => sum_add_distrib.trans (congrArg₂ (·+·) ((scaled_mem p m).1 i)
        ((scaled_mem q l).1 i)),
      fun j => sum_add_distrib.trans (congrArg₂ (·+·) ((scaled_mem p m).2 j)
        ((scaled_mem q l).2 j))⟩
  have hx : monomial X C ≠ 0 := mono_ne.mpr fun i j pos =>
    if ep : j = p i then ep.symm ▸ hp i
    else if eq : j = q i then eq.symm ▸ hq i
    else False.elim (by simp [C,scaled,ep,eq] at pos)
  ⟨C,hc,hx,fun ⟨r,e⟩ => hne (Equiv.ext fun i =>
    have eh := congrFun (congrFun e i) (p i)
    by grind [scaled])⟩

private theorem compared (hx : ∀ i j, 0 ≤ X i j) (h : sharp m n X)
    (hb : hasMargins n B) :
    (coeff n B : ℝ) * monomial X B ≤ (convolution m n B : ℝ) * monomial X B :=
  (eq_or_ne (monomial X B) 0).elim (fun e => by rw [e,mul_zero,mul_zero])
    (fun ne => mul_le_mul_of_nonneg_right (Rat.cast_le.mpr (h _ hb ne).1)
      (prod_nonneg fun i _ => prod_nonneg fun j _ => pow_nonneg (hx i j) _))

private theorem strict_compared (hx : ∀ i j, 0 ≤ X i j) (h : sharp m n X)
    (hb : hasMargins n B) (hs : monomial X B ≠ 0) (hn : ¬∃ p, B = scaled p n) :
    (coeff n B : ℝ) * monomial X B < (convolution m n B : ℝ) * monomial X B :=
  have ha := h B hb hs
  have he : coeff n B ≠ convolution m n B := mt ha.2.mp hn
  mul_lt_mul_of_pos_right (Rat.cast_lt.mpr (ha.1.lt_of_ne he))
    (lt_of_le_of_ne (prod_nonneg fun i _ => prod_nonneg fun j _ => pow_nonneg (hx i j) _)
      hs.symm)

private theorem realize (hb : hasMargins n B) : ∃ A, A ∈ matrices k n ∧ entries A = B :=
  (unique_matrix B hb (B:=fun _ _ => n) (bound hb)).exists

/-- Corollary 8.1 from the sharp coefficient statement on the support. -/
theorem evaluated_sharp (hm : 0 < m) (hl : 0 < l) (hx : ∀ i j, 0 ≤ X i j)
    (h : sharp m (m+l) X) :
    evaluate (m+l) X ≤ evaluate m X * evaluate l X ∧
      (evaluate (m+l) X = evaluate m X * evaluate l X ↔
        ∀ p q, supports X p → supports X q → p = q) :=
  have ht := expansion m l X
  have le := fun A ha => compared hx h ((mem_matrices A).mp ha)
  ⟨(sum_le_sum le).trans_eq ht.symm,
   fun e p q hp hq => Classical.byContradiction fun ne =>
     let ⟨C, hc, hs, hn⟩ := two_match hm hl hp hq ne
     let ⟨A, ha, ea⟩ := realize hc
     have hs' : (coeff (m+l) (entries A) : ℝ) * monomial X (entries A) <
         (convolution m (m+l) (entries A) : ℝ) * monomial X (entries A) :=
       ea.symm ▸ strict_compared hx h hc hs hn
     (sum_lt_sum le ⟨A,ha,hs'⟩).ne (e.trans ht),
   fun hu => (sum_congr rfl fun A ha =>
     have hb := (mem_matrices _).mp ha
     (eq_or_ne (monomial X (entries A)) 0).elim
       (fun e => by rw [e,mul_zero,mul_zero])
       (fun ne => congrArg (fun t : ℚ => (t : ℝ) * monomial X (entries A))
         ((h _ hb ne).2.mpr (scaled_of_unique (Nat.add_pos_left hm l) hb ne hu)))).trans ht.symm⟩

/-- Express equality of coefficients in the unnormalized form. -/
theorem coef_equal (hm : m ≤ n) (hb : hasMargins n B) :
    coeff n B = convolution m n B ↔
      total m n B = (n.choose m : ℚ) ^ (2*(k : ℤ) - (k : ℤ)^2) := by
  rw [eq_comm, ← div_eq_one_iff_eq (coeff_pos n B).ne', profileSum hm hb,
    mul_comm _ (total m n B), mul_eq_one_iff_eq_inv₀
      (zpow_ne_zero _ (Nat.cast_pos.mpr (Nat.choose_pos hm)).ne'),
    ← zpow_neg, neg_sub]

private theorem two_ext {A C : Fin 2 → Fin 2 → ℕ} (ha : hasMargins n A)
    (hc : hasMargins n C) (h : A 0 0 = C 0 0) : A = C :=
  let ⟨a,b,c⟩ := entries_two ha
  let ⟨d,e,f⟩ := entries_two hc
  funext fun i => funext fun j => by fin_cases i <;> fin_cases j <;> simp [a,b,c,d,e,f,h]

private theorem exact_perm (hk : 0 < k) (hk' : k ≤ 2) (hp : 0 < m) (hm : m < n)
    (hb : hasMargins n B)
    (he : total m n B = (n.choose m : ℚ) ^ (2*(k : ℤ) - (k : ℤ)^2)) :
    ∃ p, B = scaled p n := by
  rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl
  case inr =>
    exact ((orderTwo hp hm hb).2.mp (he.trans (by norm_num))).elim
      (fun e => ⟨Equiv.swap 0 1, two_ext hb (scaled_mem _ n) (e.trans (by simp [scaled]))⟩)
      (fun e => ⟨Equiv.refl _, two_ext hb (scaled_mem _ n) (e.trans (by simp [scaled]))⟩)
  case inl => exact ⟨_,one_scaled hb⟩
/-- The full sharp coefficient statement in orders one and two. -/
theorem sharpSmall (hk : 0 < k) (hk' : k ≤ 2) (hp : 0 < m) (hm : m < n)
    (X : Fin k → Fin k → ℝ) : sharp m n X :=
  fun B hb _ =>
    ⟨(comparison hm.le hb).mp (smallOrders _ _ _ hk hk' hp hm B hb),
     (coef_equal hm.le hb).trans
       ⟨exact_perm hk hk' hp hm hb, fun ⟨p,e⟩ => e.symm ▸ perm_equality p hm.le⟩⟩

/-- Corollary 8.1 without a coefficient hypothesis in orders one and two. -/
theorem evaluated_small (hk : 0 < k) (hk' : k ≤ 2) (hm : 0 < m) (hl : 0 < l)
    (hx : ∀ i j, 0 ≤ X i j) :
    evaluate (m+l) X ≤ evaluate m X * evaluate l X ∧
      (evaluate (m+l) X = evaluate m X * evaluate l X ↔
        ∀ p q, supports X p → supports X q → p = q) :=
  evaluated_sharp hm hl hx (sharpSmall hk hk' hm (Nat.lt_add_of_pos_right hl) X)

private theorem factor_perm (p : Equiv.Perm (Fin k)) (n : ℕ) (i j : Fin k) :
    CoverMass.factor n (scaled p n i j) =
    (n.factorial : ℚ) * (if j = p i then ((n.factorial : ℚ)⁻¹)^2 else 1) :=
  if e : j = p i then
    have h : (n.factorial : ℚ) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos n)).ne'
    by simp [CoverMass.factor, scaled, e, sq, ← mul_assoc, mul_inv_cancel₀ h]
  else by simp [CoverMass.factor, scaled, e]

/-- Every scaled permutation has coefficient one. -/
theorem scaled_coeff (p : Equiv.Perm (Fin k)) (n : ℕ) : coeff n (scaled p n) = 1 := by
  simp only [coeff, CoverMass.coeff, Fintype.prod_prod_type, factor_perm, prod_mul_distrib,
    prod_const, prod_ite_eq', mem_univ, ↓reduceIte, card_univ, Fintype.card_fin]
  have h : (n.factorial : ℚ) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos n)).ne'
  rw [Fintype.card_prod, Fintype.card_fin, ← pow_mul, inv_pow,
    ← zpow_natCast _ (k*k), ← zpow_natCast _ (2*k), ← zpow_neg,
    ← zpow_add₀ h, ← zpow_add₀ h]
  rw [show 2*(k : ℤ) - (k : ℤ)^2 + (↑(k*k) + -↑(2*k)) = 0 by
    simp [sq, sub_eq_add_neg, add_comm, add_left_comm, add_assoc], zpow_zero]

/-- A single matching supplies the exponential lower bound in the limit proof. -/
theorem matching_bound (hx : ∀ i j, 0 ≤ X i j) (p : Equiv.Perm (Fin k)) (n : ℕ) :
    (∏ i, X i (p i)) ^ n ≤ evaluate n X :=
  let ⟨A,ha,e⟩ := realize (scaled_mem p n)
  have lower : (∏ i, X i (p i)) ^ n = (coeff n (entries A) : ℝ) * monomial X (entries A) :=
    by rw [e, scaled_coeff, Rat.cast_one, one_mul, mono_scaled]
  lower.le.trans (single_le_sum (f := fun U => (coeff n (entries U) : ℝ) * monomial X (entries U))
    (fun U _ => mul_nonneg (Rat.cast_nonneg.mpr (coeff_pos _ _).le)
      (prod_nonneg fun i _ => prod_nonneg fun j _ => pow_nonneg (hx i j) _)) ha)

theorem positive_iff (hn : 0 < n) (hx : ∀ i j, 0 ≤ X i j) :
    0 < evaluate n X ↔ ∃ p, supports X p :=
  ⟨fun h => Classical.byContradiction fun ne => h.ne' (zero_eval hn ne),
   fun ⟨p,hp⟩ => (pow_pos (prod_pos fun i _ => (hx i _).lt_of_ne (hp i).symm) n).trans_le
     (matching_bound hx p n)⟩

end Margin
