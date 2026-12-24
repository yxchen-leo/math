module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.InformationTheory.CirculantEntropy.ConditionalEntropy

-- Adapted and reorganized for Lean 4.35.0. See NOTICE for attribution.

@[expose] public section

/-!
# Binary Toeplitz matrices of high output entropy

Corollary of the conditional entropy estimate for MathOverflow 176987.
Reference: R. Clifford, M. Jalsenius and B. Sach, "The complexity of
computation in bit streams", arXiv:1504.00834, Conjecture 1 on page 16.
This file proves the matrix existence assertion with alpha = 1 and
gamma = 1/300 and floor rounding (see that paper, page 6).
The downstream cell-probe reduction is outside the scope of the file.

Developed under yxchen-leo with OpenAI Codex (GPT-6).
The earlier work used for the conditional bound is credited in Gaussian.lean, Binary.lean
and ConditionalEntropy.lean. Only these standalone sources and Mathlib are needed.
-/

noncomputable section
namespace BinaryToeplitz
open Finset Circulant Circulant.Conditional OMA.S_mo_176987

section Entropy
variable {Ω A B : Type} [Fintype Ω] [Nonempty Ω] [DecidableEq A] [DecidableEq B]

/-- Entropy subadditivity. The comparison measure in the information
inequality is the product of the two empirical marginal distributions. -/
lemma pair_le (x : Ω → A) (y : Ω → B) :
    entropy (fun w => (x w, y w)) ≤ entropy x + entropy y := by
  let z : Ω → A × B := fun w => (x w, y w)
  let p : A → ℝ := fun a => (fibre x a : ℝ) / Fintype.card Ω
  let q : B → ℝ := fun b => (fibre y b : ℝ) / Fintype.card Ω
  have hp (w : Ω) : 0 < p (x w) := div_pos (by exact_mod_cast fibpos x w) (by positivity)
  have hq (w : Ω) : 0 < q (y w) := div_pos (by exact_mod_cast fibpos y w) (by positivity)
  have hs : univ.image z ⊆ (univ.image x) ×ˢ (univ.image y) := by
    intro a ha
    obtain ⟨w,hw,rfl⟩ := mem_image.mp ha
    exact mem_product.mpr ⟨mem_image_of_mem x hw,mem_image_of_mem y hw⟩
  have hb : ∑ a ∈ univ.image z, p a.1 * q a.2 ≤ 1 := by
    apply (sum_le_sum_of_subset_of_nonneg hs (f := fun a => p a.1 * q a.2)
      (by intro a _ _; unfold p q; positivity)).trans
    rw [Finset.sum_product]
    simp only [← Finset.mul_sum, ← Finset.sum_mul]
    unfold p q
    rw [← sum_div, ← sum_div, sum_fib, sum_fib, div_self (by positivity), one_mul]
  have h := info_sum z (fun a => p a.1 * q a.2)
    (fun w => mul_pos (hp w) (hq w)) hb
  have hs' : (∑ w, Real.log (p (x w))) + (∑ w, Real.log (q (y w))) ≤
      ∑ w, Real.log ((fibre z (z w):ℝ) / Fintype.card Ω) := by
    rw [← sum_add_distrib]
    apply le_trans _ h
    apply le_of_eq
    exact sum_congr rfl (fun w _ => (Real.log_mul (hp w).ne' (hq w).ne').symm)
  change entropy z ≤ entropy x + entropy y
  simp only [entropy_eq_average_information, sum_neg_distrib, ← sum_div]
  rw [← add_div, ← neg_add, ← add_div]
  exact div_le_div_of_nonneg_right
    (neg_le_neg (div_le_div_of_nonneg_right hs' (Real.log_nonneg (by norm_num)))) (by positivity)

def block (f : Ω → ℕ → ℤ) (start len : ℕ) (w : Ω) (i : Fin len) : ℤ :=
  f w (start+i.val)

omit [Nonempty Ω] in
lemma prefix_le (f : Ω → ℕ → ℤ) {m n : ℕ} (hm : m ≤ n) :
    entropy (block f 0 m) ≤ entropy (block f 0 n) := by
  apply entropy_le_of_fibre_le
  intro w
  apply fibre_le_of_eq_imp
  intro u hu
  funext i
  exact congrFun hu (⟨i.val,i.isLt.trans_le hm⟩ : Fin n)

lemma split_le (f : Ω → ℕ → ℤ) (m h : ℕ) :
    entropy (block f 0 (m+h)) ≤ entropy (block f 0 m) + entropy (block f m h) := by
  apply le_trans _ (pair_le (block f 0 m) (block f m h))
  apply entropy_le_of_fibre_le
  intro w
  apply fibre_le_of_eq_imp
  intro u hu
  have e : block f 0 m u = block f 0 m w ∧ block f m h u = block f m h w :=
    Prod.mk.inj hu
  funext i
  by_cases hm : i.val < m
  · exact congrFun e.1 ⟨i.val,hm⟩
  · have he := congrFun e.2 ⟨i.val-m,by omega⟩
    simpa only [block, Nat.zero_add, Nat.add_sub_of_le (le_of_not_gt hm)] using he

lemma many_le (f : Ω → ℕ → ℤ) (h k : ℕ) :
    entropy (block f 0 (k*h)) ≤ ∑ i ∈ range k, entropy (block f (i*h) h) := by
  induction k with
  | zero =>
    have hf (w : Ω) : fibre (block f 0 0) (block f 0 0 w) = Fintype.card Ω := by
      have he (u : Ω) : block f 0 0 u = block f 0 0 w := by funext j; exact Fin.elim0 j
      simp [fibre, he]
    rw [Nat.zero_mul]
    simp [entropy_eq_average_information, hf]
  | succ k ih =>
    rw [Nat.succ_mul, Finset.sum_range_succ]
    exact (split_le f (k*h) h).trans (add_le_add_left ih _)

end Entropy

section Dimensions

def width (h : ℕ) := ⌊(h:ℝ) * (Real.log h / Real.log 2)⌋₊

lemma sizes {h : ℕ} (hh : 2 ≤ h) :
    2 ≤ width h ∧ rows (width h) ≤ 15*h ∧
      (h:ℝ)*(Real.log h / Real.log 2)/300 ≤ ((width h : ℝ)/10)/15 := by
  have ha : (2:ℝ) ≤ h := by exact_mod_cast hh
  have hb : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc : Real.log 2 ≤ Real.log h := Real.log_le_log (by norm_num) ha
  have hp : (0:ℝ) < h := by linarith
  have h1 : (h:ℝ) ≤ (h:ℝ)*(Real.log h / Real.log 2) :=
    le_mul_of_one_le_right hp.le ((one_le_div hb).2 hc)
  have hn : h ≤ width h := Nat.le_floor h1
  have hn' : (h:ℝ) ≤ width h := by exact_mod_cast hn
  have hw : (width h:ℝ) ≤ (h:ℝ)*(Real.log h / Real.log 2) :=
    Nat.floor_le (hp.le.trans h1)
  have hlog : Real.log h ≤ Real.log (width h) := Real.log_le_log hp hn'
  have hlog' : 0 < Real.log (width h) := lt_of_lt_of_le hb (hc.trans hlog)
  refine ⟨hh.trans hn, ?_, ?_⟩
  · have hdiv : (10:ℝ)*width h / Real.log (width h) ≤ 15*h := by
      apply (div_le_iff₀ hlog').2
      calc
        _ ≤ 10*((h:ℝ)*(Real.log h / Real.log 2)) := by gcongr
        _ = (10/Real.log 2)*((h:ℝ)*Real.log h) := by ring
        _ ≤ 15*((h:ℝ)*Real.log h) := by
          have h10 : (10:ℝ)/Real.log 2 ≤ 15 :=
            (div_le_iff₀ hb).2 (by linarith [Real.log_two_gt_d9])
          exact mul_le_mul_of_nonneg_right h10
            (mul_nonneg hp.le (hb.le.trans hc))
        _ ≤ 15*((h:ℝ)*Real.log (width h)) := by gcongr
        _ = 15*(h:ℝ)*Real.log (width h) := by ring
    have hh' : (rows (width h):ℝ) ≤ 15*h :=
      (Nat.floor_le (show 0 ≤ (10:ℝ)*width h / Real.log (width h) by positivity)).trans hdiv
    exact_mod_cast hh'
  · have he : (h:ℝ)*(Real.log h / Real.log 2) < (width h:ℝ)+1 := Nat.lt_floor_add_one _
    linarith

end Dimensions

section Matrices

/-- Descending diagonals are constant. No wrap-around assumption in the conclusion. -/
def IsToeplitz {h n : ℕ} (M : Matrix (Fin h) (Fin n) ℤ) : Prop :=
  ∀ i k : Fin h, ∀ j l : Fin n, i.val+l.val = k.val+j.val → M i j = M k l

def Binary {h n : ℕ} (M : Matrix (Fin h) (Fin n) ℤ) : Prop :=
  ∀ i j, M i j = 0 ∨ M i j = 1

def outputs {h n : ℕ} (M : Matrix (Fin h) (Fin n) ℤ) (v : Fin n → Bool) :=
  M.mulVec (fun j => bit (v j))

variable {n : ℕ}

lemma mod_shift (hn : 0 < n) (i : ℕ) (j : Fin n) :
    Nat.ModEq n ((shiftIdx n hn i j).val+i) j.val := by
  have hx := Nat.mod_lt i hn
  change ((j.val+n-i%n)%n+i)%n = _
  rw [Nat.mod_add_mod, ← Nat.add_mod_mod, Nat.sub_add_cancel (by omega), Nat.add_mod_right]

def selected (hn : 0 < n) (r : Bits n) (a h : ℕ) : Matrix (Fin h) (Fin n) ℤ :=
  Matrix.of (fun i j => bit (r (shiftIdx n hn (a+i.val) j)))

lemma diagonals (hn : 0 < n) (r : Bits n) (a h : ℕ) : IsToeplitz (selected hn r a h) := by
  intro i k j l hdiag
  have hs : shiftIdx n hn (a+i.val) j = shiftIdx n hn (a+k.val) l := by
    have ha := (mod_shift hn (a+i.val) j).add_right l.val
    have hb := (mod_shift hn (a+k.val) l).add_right j.val
    rw [Nat.add_assoc, Nat.add_assoc a, hdiag, ← Nat.add_assoc a, Nat.add_comm j.val l.val] at ha
    rw [Nat.add_assoc] at hb
    have e := Nat.ModEq.add_right_cancel' _ (ha.trans hb.symm)
    apply Fin.ext
    unfold Nat.ModEq at e
    rwa [Nat.mod_eq_of_lt (Fin.isLt _), Nat.mod_eq_of_lt (Fin.isLt _)] at e
  simp only [selected,Matrix.of_apply,hs]

def stream (hn : 0 < n) (r v : Bits n) (i : ℕ) : ℤ :=
  ∑ j, bit (r (shiftIdx n hn i j)) * bit (v j)

lemma selected_block (hn : 0 < n) (r : Bits n) (a h : ℕ) :
    outputs (selected hn r a h) = block (stream hn r) a h := by
  funext v i
  rfl

def rotate (hn : 0 < n) (a : ℕ) : Fin n ≃ Fin n where
  toFun j := shiftIdx n hn a j
  invFun j := (shiftIdx n hn a j.rev).rev
  left_inv j := reflect_twice hn a j
  right_inv j := by
    simpa only [Fin.rev_rev] using congrArg Fin.rev (reflect_twice hn a j.rev)

def cycleBits (hn : 0 < n) (a : ℕ) : Bits n ≃ Bits n where
  toFun v j := v ((rotate hn a).symm j)
  invFun v j := v (rotate hn a j)
  left_inv v := by funext j; simp
  right_inv v := by funext j; simp

lemma rotate_twice (hn : 0 < n) (a i : ℕ) (j : Fin n) :
    shiftIdx n hn i (rotate hn a j) = shiftIdx n hn (a+i) j := by
  have he := ((mod_shift hn i (rotate hn a j)).add_right a).trans (mod_shift hn a j)
  rw [Nat.add_assoc, Nat.add_comm i a] at he
  have h := Nat.ModEq.add_right_cancel' _ (he.trans (mod_shift hn (a+i) j).symm)
  apply Fin.ext
  unfold Nat.ModEq at h
  rwa [Nat.mod_eq_of_lt (Fin.isLt _), Nat.mod_eq_of_lt (Fin.isLt _)] at h

/-- Stationarity holds separately for each fixed row. It does not require
independence of successive outputs. -/
lemma stationary (hn : 0 < n) (r : Bits n) (a h : ℕ) :
    entropy (block (stream hn r) a h) = entropy (block (stream hn r) 0 h) := by
  rw [← change_input (cycleBits hn a) (block (stream hn r) 0 h)]
  apply congrArg entropy
  funext v i
  simp only [Function.comp_apply,block,stream,Nat.zero_add]
  symm
  rw [← (rotate hn a).sum_comp]
  apply sum_congr rfl
  intro j _
  simp only [rotate_twice,cycleBits,Equiv.coe_fn_mk,Equiv.symm_apply_apply]

lemma projected (hn : 0 < n) (r : Bits n) (m h : ℕ) (hm : m ≤ 15*h) :
    entropy (block (stream hn r) 0 m) ≤ 15 * entropy (outputs (selected hn r 0 h)) := by
  apply le_trans (prefix_le (stream hn r) hm)
  apply le_trans (many_le (stream hn r) h 15)
  simp only [selected_block, stationary hn r, sum_const, card_range, nsmul_eq_mul,
    Nat.cast_ofNat, le_refl]

lemma long_average (hn : 2 ≤ n) :
    (n:ℝ)/10 ≤ (∑ r : Bits n, entropy (block (stream (by omega : 0 < n) r) 0 (rows n))) /
      Fintype.card (Bits n) := by
  have hn0 : 0 < n := by omega
  have h := (Circulant.Conditional.all_n n hn).1
  rw [interchange hn0] at h
  have e (r : Bits n) : block (stream hn0 r) 0 (rows n) =
      (fun v => bitsOut n (rows n) hn0 (r,v)) := by
    funext v i
    simp only [block,Nat.zero_add]
    rfl
  simp_rw [e]
  exact h

/-- A lower bound on the mean for a uniform first row. -/
theorem average {h : ℕ} (hn : 2 ≤ n) (hm : rows n ≤ 15*h) :
    (n:ℝ)/150 ≤ (∑ r : Bits n, entropy (outputs (selected (by omega : 0 < n) r 0 h))) /
      Fintype.card (Bits n) := by
  have hn0 : 0 < n := by omega
  have he := (long_average hn).trans
    (div_le_div_of_nonneg_right (sum_le_sum (s := univ)
      (fun r _ => projected hn0 r (rows n) h hm)) (by positivity))
  rw [← Finset.mul_sum, mul_div_assoc] at he
  linarith only [he]

theorem fixed_row {h : ℕ} (hn : 2 ≤ n) (hm : rows n ≤ 15*h) :
    ∃ r : Bits n, (n:ℝ)/150 ≤ entropy (outputs (selected (by omega : 0 < n) r 0 h)) := by
  have hn0 : 0 < n := by omega
  have hsum : (∑ _r : Bits n, (n:ℝ)/150) ≤
      ∑ r, entropy (outputs (selected hn0 r 0 h)) := by
    rw [Finset.sum_const, card_univ, nsmul_eq_mul, mul_comm]
    exact (le_div_iff₀ (by positivity : (0:ℝ) < Fintype.card (Bits n))).mp (average hn hm)
  obtain ⟨r,_,hr⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hsum
  exact ⟨r,hr⟩

end Matrices

/-- Conjecture 1 of Clifford, Jalsenius and Sach with explicit constants.
The vector ranges over the full uniform Boolean cube in the entropy definition.
The entries and the products are in the integers. -/
theorem conjecture_one (h : ℕ) (hh : 2 ≤ h) :
    ∃ M : Matrix (Fin h) (Fin (width h)) ℤ, Binary M ∧ IsToeplitz M ∧
      (h:ℝ)*(Real.log h/Real.log 2)/300 ≤ entropy (outputs M) := by
  obtain ⟨hn,hd,hc⟩ := sizes hh
  have hn0 : 0 < width h := by omega
  obtain ⟨r,hr⟩ := fixed_row hn hd
  refine ⟨selected hn0 r 0 h, ?_, diagonals hn0 r 0 h, ?_⟩
  · intro i j
    simp only [selected, Matrix.of_apply, bit]
    split <;> simp
  · exact le_trans (by linarith only [hc]) hr

/-- The exceptional heights have zero width and require zero entropy. -/
theorem all_heights (h : ℕ) :
    ∃ M : Matrix (Fin h) (Fin (width h)) ℤ, Binary M ∧ IsToeplitz M ∧
      (h:ℝ)*(Real.log h/Real.log 2)/300 ≤ entropy (outputs M) := by
  by_cases hh : 2 ≤ h
  · exact conjecture_one h hh
  let M : Matrix (Fin h) (Fin (width h)) ℤ := 0
  refine ⟨M, fun i j => Or.inl rfl, fun _ _ _ _ _ => rfl, ?_⟩
  have h0 : (h:ℝ)*(Real.log h/Real.log 2)/300 = 0 := by
    rcases (by omega : h = 0 ∨ h = 1) with rfl|rfl <;> simp
  rw [h0]
  exact Circulant.nonneg_entropy _

end BinaryToeplitz
end
