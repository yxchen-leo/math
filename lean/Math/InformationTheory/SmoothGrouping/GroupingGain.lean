module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.InformationTheory.SmoothGrouping.GroupingRaw

@[expose] public section
open Finset
noncomputable section
namespace EntropyGrouping

variable {B n : ℕ} {d : ℝ}

/-- The maximum excess of the norm of a partial block of ones. -/
def endGain (B : ℕ) (d : ℝ) : ℝ :=
  (range (B+1)).sup' (nonempty_range_iff.mpr (Nat.succ_ne_zero B))
    (fun l => (l:ℝ)^(1/d) - factor B d * l)

private def stepBlock (s : Finset (Fin B)) (a : ℝ) (j : Fin B) : ℝ :=
  if j ∈ s then a else 0

private lemma gain_step (s : Finset (Fin B)) (hd : 1 < d) {a : ℝ} (ha : 0 ≤ a) :
    blockNorm d (stepBlock s a) ≤ factor B d * (∑ j, stepBlock s a j) + endGain B d * a := by
  have lim : s.card ≤ B := (card_le_univ s).trans_eq (Fintype.card_fin B)
  have gain : (s.card:ℝ)^(1/d) - factor B d * s.card ≤ endGain B d :=
    le_sup' (fun l : ℕ => (l:ℝ)^(1/d) - factor B d * l) (mem_range.mpr (Nat.lt_succ_of_le lim))
  have hd0 := zero_lt_one.trans hd
  simp only [blockNorm,stepBlock,ite_pow, Real.zero_rpow hd0.ne',sum_ite_mem,univ_inter,
    sum_const,nsmul_eq_mul]
  rw [Real.mul_rpow (Nat.cast_nonneg _) (Real.rpow_nonneg ha d), one_div,
    Real.rpow_rpow_inv ha hd0.ne', ← mul_assoc, ← add_mul]
  simpa only [one_div] using mul_le_mul_of_nonneg_right (sub_le_iff_le_add'.mp gain) ha

private lemma drop_top {m : ℕ} (f : Fin (m+1) → ℝ) (i : Fin m) (j : Fin (m+1)) :
    f (max j i.castSucc) =
      f (max j i.succ) + stepBlock (Iic i.castSucc) (f i.castSucc - f i.succ) j :=
  if h : j ≤ i.castSucc then
    by simp [stepBlock,h,max_eq_right (h.trans i.castSucc_le_succ)]
  else
    let h' : i.succ ≤ j := Fin.mk_le_mk.mpr (Nat.succ_le_of_lt (Fin.mk_lt_mk.mp (lt_of_not_ge h)))
    by simp [stepBlock,h,h',(lt_of_not_ge h).le]

private lemma gain_sum {f g : Fin B → ℝ} {x y : ℝ}
    (hd : 1 < d) (hf : ∀ j, 0 ≤ f j) (hg : ∀ j, 0 ≤ g j)
    (h₁ : blockNorm d f ≤ factor B d * (∑ j, f j) + endGain B d * x)
    (h₂ : blockNorm d g ≤ factor B d * (∑ j, g j) + endGain B d * y) :
    blockNorm d (fun j => f j + g j) ≤
      factor B d * (∑ j, (f j + g j)) + endGain B d * (x+y) :=
  calc
    _ ≤ blockNorm d f + blockNorm d g :=
      Real.Lp_add_le_of_nonneg univ hd.le (fun j _ => hf j) (fun j _ => hg j)
    _ ≤ _ := (add_le_add h₁ h₂).trans_eq
      (by simp only [sum_add_distrib,mul_add,add_add_add_comm])

private lemma gain_capped {m : ℕ} (hd : 1 < d) {f : Fin (m+1) → ℝ}
    (hf : ∀ i, 0 ≤ f i) (ho : Antitone f) (i : Fin (m+1)) :
    blockNorm d (fun j => f (max j i)) ≤
    factor (m+1) d * (∑ j, f (max j i)) + endGain (m+1) d * (f i - f (Fin.last m)) :=
  Fin.reverseInduction (motive := fun l =>
    blockNorm d (fun j => f (max j l)) ≤
    factor (m+1) d * (∑ j, f (max j l)) + endGain (m+1) d * (f l - f (Fin.last m)))
    (by simp [max_eq_right (Fin.le_last _),norm_const (m+1) hd (hf (Fin.last m)),factor,← mul_assoc,
      div_mul_cancel₀ _ (show 0 < (m:ℝ)+1 from Nat.cast_add_one_pos _).ne'])
    (fun l ih =>
      let t := f l.castSucc - f l.succ
      have ht : 0 ≤ t := sub_nonneg.mpr (ho l.castSucc_le_succ)
      have h := gain_sum hd (f := fun j => f (max j l.succ))
        (g := stepBlock (Iic l.castSucc) t) (fun _ => hf _)
        (fun j => ite_nonneg ht le_rfl) ih (gain_step _ hd ht)
      by simpa only [t,← drop_top,sub_add_sub_cancel'] using h) i

lemma endGain_nonneg (B : ℕ) (d : ℝ) : 0 ≤ endGain B d :=
  have h : (↑(0 : ℕ) : ℝ)^(1/d) - factor B d * ↑(0 : ℕ) ≤ endGain B d :=
    le_sup' (fun l : ℕ => (l:ℝ)^(1/d) - factor B d * l) (mem_range.mpr (Nat.succ_pos B))
  (show 0 ≤ (↑(0 : ℕ) : ℝ)^(1/d) - factor B d * ↑(0 : ℕ) from
    by simpa using Real.rpow_nonneg (le_refl (0:ℝ)) (1/d)).trans h

/-- Within a block, the excess is at most the maximum excess of a step
times the drop between the first entry and any lower bound. -/
theorem gain_block (hd : 1 < d) (hB : 0 < B) {f : Fin B → ℝ}
    (hf : ∀ i, 0 ≤ f i) (ho : Antitone f) {m : ℝ} (hm : ∀ j, m ≤ f j) :
    blockNorm d f - factor B d * (∑ j, f j) ≤ endGain B d * (f ⟨0,hB⟩ - m) := by
  cases B
  · exact (Nat.lt_irrefl _ hB).elim
  · simpa [max_eq_left (Fin.zero_le _)] using
      (sub_le_iff_le_add'.mpr (gain_capped hd hf ho 0)).trans
        (mul_le_mul_of_nonneg_left (sub_le_sub_left (hm _) _) (endGain_nonneg _ _))

theorem gain_rows (hB : 0 < B) (hd : 1 < d) {w : ℕ → Fin B → ℝ}
    (hw : Ordered n w) :
    (∑ i ∈ range n, blockNorm d (w i)) -
      factor B d * (∑ i ∈ range n, ∑ j, w i j) ≤ endGain B d * w 0 ⟨0,hB⟩ := by
  let z : Fin B := ⟨0,hB⟩
  have H := sum_le_sum (s := range n) (fun i hi =>
    gain_block hd hB (hw.1 i) (hw.2.1 i) (m := w (i+1) z)
      (fun j => hw.2.2 i (mem_range.mp hi) j z))
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, sum_range_sub' (fun i => w i z)] at H
  exact H.trans (mul_le_mul_of_nonneg_left (sub_le_self _ (hw.1 n z)) (endGain_nonneg _ _))

/-- The finite-alphabet tail estimate (3.3). -/
theorem finite_tail (hB : 0 < B) (hd : 1 < d)
    {u : ℕ → Fin B → ℝ} (hu : Ordered (n+1) u)
    (hm : (∑ i ∈ range (n+1), ∑ j, u i j) = 1)
    {m : ℝ} (hmin : ∃ j, u 0 j = m) :
    factor B d * ((∑ j, u 0 j) - blockNorm d (u 0)) - endGain B d * m ≤
      factor B d + (1-factor B d) * blockNorm d (u 0) -
        ∑ i ∈ range (n+1), blockNorm d (u i) := by
  have H := gain_rows hB hd (order_drop hu)
  have cmp : u 1 ⟨0,hB⟩ ≤ m := hmin.elim (fun j hj =>
    (hu.2.2 0 (Nat.succ_pos n) j ⟨0,hB⟩).trans_eq hj)
  have G := H.trans (mul_le_mul_of_nonneg_left cmp (endGain_nonneg _ _))
  rw [sum_range_succ'] at hm ⊢
  linarith only [G,congrArg (fun z : ℝ => factor B d * z) hm]

end EntropyGrouping
