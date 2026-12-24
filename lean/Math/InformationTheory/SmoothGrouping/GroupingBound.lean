module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.InformationTheory.SmoothGrouping.GroupingSpec
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
/-!
For every real d > 1 this gives the grouped power inequality with the
optimal coefficient. The letters q are the retained subprobabilities,
in decreasing blocks of size B, with zero padding at the end.
The limiting examples establishing optimality are in GroupingSharp and GroupingFixed.
-/
open Finset
noncomputable section
namespace EntropyGrouping

variable {B n : ℕ} {d k : ℝ}

def blockNorm (d : ℝ) (f : Fin B → ℝ) : ℝ := (∑ i, (f i)^d) ^ (1/d)

lemma factor_bounds (hB : 0 < B) (hd : 1 < d) :
    0 < factor B d ∧ factor B d ≤ 1 := by
  have hb : 1 ≤ (B:ℝ) := by exact_mod_cast hB
  have hd0 : 0 < d := by linarith
  unfold factor
  refine ⟨by positivity, (div_le_iff₀ (by positivity)).mpr ?_⟩
  rw [one_mul]
  exact (Real.rpow_le_rpow_of_exponent_le hb
      (show 1/d ≤ 1 by rw [div_le_iff₀ hd0]; linarith)).trans_eq (Real.rpow_one _)

lemma norm_nonneg {f : Fin B → ℝ} (hf : ∀ i, 0 ≤ f i) :
    0 ≤ blockNorm d f :=
  Real.rpow_nonneg (sum_nonneg fun i _ => Real.rpow_nonneg (hf i) d) _

lemma norm_sum_le {f : Fin B → ℝ} (hd : 1 < d) (hf : ∀ i, 0 ≤ f i) :
    blockNorm d f ≤ ∑ i, f i := by
  have hd0 : 0 < d := by linarith
  have aux (s : Finset (Fin B)) : (∑ i ∈ s, f i ^ d) ≤ (∑ i ∈ s, f i)^d := by
    induction s using Finset.induction_on with
    | empty => simp [Real.zero_rpow hd0.ne']
    | @insert a s ha ih =>
      rw [sum_insert ha, sum_insert ha]
      exact (add_le_add le_rfl ih).trans
        (Real.add_rpow_le_rpow_add (hf a) (sum_nonneg fun i _ => hf i) hd.le)
  have hs := sum_nonneg (s := (univ : Finset (Fin B))) fun i _ => hf i
  have h := Real.rpow_le_rpow
    (sum_nonneg fun i _ => Real.rpow_nonneg (hf i) d) (aux univ)
    (show (0:ℝ) ≤ 1/d by positivity)
  simpa only [blockNorm, one_div, Real.rpow_rpow_inv hs hd0.ne'] using h

lemma norm_const (B : ℕ) (hd : 1 < d) {m : ℝ} (hm : 0 ≤ m) :
    blockNorm d (fun _ : Fin B => m) = (B:ℝ) ^ (1/d) * m := by
  have hd0 : 0 < d := by linarith
  simp only [blockNorm, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hm d), one_div,
    Real.rpow_rpow_inv hm hd0.ne']

/-- A sorted pair of consecutive blocks supplies the cancellation. -/
theorem two_blocks (hB : 0 < B) (hd : 1 < d) {f g : Fin B → ℝ}
    (hg : ∀ i, 0 ≤ g i) {m : ℝ} (hm : 0 ≤ m)
    (hlo : ∀ i, m ≤ f i) (hhi : ∀ i, g i ≤ m) :
    blockNorm d f - factor B d * (∑ i, f i)
      ≤ (1-factor B d) * (blockNorm d f - blockNorm d g) := by
  have hd0 : 0 < d := by linarith
  have hx : ∀ i, 0 ≤ f i - m := fun i => sub_nonneg.mpr (hlo i)
  have ha : blockNorm d f ≤ blockNorm d (fun _ : Fin B => m) +
          blockNorm d (fun i => f i - m) := by
    simpa only [blockNorm, add_sub_cancel] using
      (Real.Lp_add_le_of_nonneg (s := univ) (f := fun _ : Fin B => m)
        (g := fun i => f i - m) hd.le (fun _ _ => hm) (fun i _ => hx i))
  have hgb : blockNorm d g ≤ blockNorm d (fun _ : Fin B => m) :=
    Real.rpow_le_rpow (sum_nonneg fun i _ => Real.rpow_nonneg (hg i) d)
      (sum_le_sum fun i _ => Real.rpow_le_rpow (hg i) (hhi i) hd0.le) (by positivity)
  have hsub := norm_sum_le hd hx
  simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hsub
  rw [norm_const B hd hm] at ha hgb
  obtain ⟨hp,hk⟩ := factor_bounds hB hd
  have hkB : factor B d * (B:ℝ) = (B:ℝ)^(1/d) :=
    div_mul_cancel₀ _ (by positivity)
  have scaled := mul_le_mul_of_nonneg_left (ha.trans (add_le_add le_rfl hsub)) hp.le
  have gap := mul_le_mul_of_nonneg_left hgb (sub_nonneg.mpr hk)
  have eq := congrArg (fun z : ℝ => z * m) hkB
  linarith only [scaled, gap, eq]

/-- The scalar estimate follows from the two-coordinate Hölder inequality. -/
theorem scalar_bound (hd : 1 < d) (hk : 0 < k) (hk' : k ≤ 1)
    {L a : ℝ} (hL : 0 ≤ L) (ha : 0 ≤ a) :
    (k*L + (1-k)*a) ^ d ≤ a^d + constantOf d k * L^d := by
  let e := Real.conjExponent d
  have hc : d.HolderConjugate e := Real.HolderConjugate.conjExponent hd
  have he : 0 < e := hc.right_pos
  have hk0 : 0 ≤ 1-k := sub_nonneg.mpr hk'
  have ht : 0 < 1 - (1-k)^e :=
    sub_pos.mpr (Real.rpow_lt_one hk0 (by linarith) he)
  let u := (1 - (1-k)^e) ^ (1/e)
  have hu : 0 < u := Real.rpow_pos_of_pos ht _
  have hu' : u^e = 1 - (1-k)^e := by
    unfold u
    rw [one_div, Real.rpow_inv_rpow ht.le he.ne']
  let f : Fin 2 → ℝ := ![(k/u)*L, a]
  let g : Fin 2 → ℝ := ![u, 1-k]
  have hf : ∀ i : Fin 2, 0 ≤ f i := by
    intro i
    fin_cases i <;> simp [f, ha]
    positivity
  have hg : ∀ i : Fin 2, 0 ≤ g i := by
    intro i
    fin_cases i <;> simp [g, hu.le, hk0]
  have h := Real.inner_le_Lp_mul_Lq_of_nonneg (s := univ) (f := f) (g := g)
    hc (fun i _ => hf i) (fun i _ => hg i)
  simp only [f,g,Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hu',
    sub_add_cancel, Real.one_rpow, mul_one] at h
  have eq : k/u * L * u = k*L := by field_simp
  rw [eq, mul_comm a] at h
  have hd0 : 0 < d := by linarith
  have h' := Real.rpow_le_rpow (show 0 ≤ k*L+(1-k)*a by positivity) h hd0.le
  rw [one_div, Real.rpow_inv_rpow (by positivity) hd0.ne',
    Real.mul_rpow (by positivity) hL, add_comm _ (a^d)] at h'
  exact h'

private theorem telescope (r : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ range n, (r i - r (i + 1)) = r 0 - r n := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,ih]; ring

theorem grouped_norm_linear (hB : 0 < B) (hd : 1 < d)
    (u : ℕ → Fin B → ℝ) (hu : ∀ i j, 0 ≤ u i j)
    (hs : ∀ i < n, ∃ m : ℝ, 0 ≤ m ∧ (∀ j, m ≤ u i j) ∧ ∀ j, u (i+1) j ≤ m) :
    ∑ i ∈ range n, blockNorm d (u i) ≤
      factor B d * (∑ i ∈ range n, ∑ j, u i j) + (1 - factor B d) * blockNorm d (u 0) := by
  let k := factor B d
  let r := fun i => blockNorm d (u i)
  have hr (i) : 0 ≤ r i := norm_nonneg (hu i)
  have hrow (i) (hi : i ∈ range n) :
      r i - k * (∑ j, u i j) ≤ (1-k) * (r i - r (i+1)) := by
    obtain ⟨m,h,hf,hg⟩ := hs i (mem_range.mp hi)
    exact two_blocks hB hd (hu (i+1)) h hf hg
  obtain ⟨hk,hk'⟩ := factor_bounds hB hd
  have hh := sum_le_sum hrow
  rw [← mul_sum, telescope, sum_sub_distrib, ← mul_sum] at hh
  have hfin : ∑ i ∈ range n, r i ≤
      k * (∑ i ∈ range n, ∑ j, u i j) + (1-k)*r 0 := by
    have hf := mul_le_mul_of_nonneg_left (sub_le_self (r 0) (hr n))
      (show 0 ≤ 1-k from sub_nonneg.mpr hk')
    linarith only [hf,hh]
  exact hfin

/-- The first block alone suffices in the additive term. -/
theorem grouped_norm_first (hB : 0 < B) (hd : 1 < d)
    (u : ℕ → Fin B → ℝ) (hu : ∀ i j, 0 ≤ u i j)
    (hs : ∀ i < n, ∃ m : ℝ, 0 ≤ m ∧ (∀ j, m ≤ u i j) ∧ ∀ j, u (i+1) j ≤ m) :
    (∑ i ∈ range n, blockNorm d (u i)) ^ d ≤
      (∑ j, (u 0 j)^d) +
        constantOf d (factor B d) * (∑ i ∈ range n, ∑ j, u i j)^d := by
  let k := factor B d
  let r := fun i => blockNorm d (u i)
  have hr (i) : 0 ≤ r i := norm_nonneg (hu i)
  obtain ⟨hk,hk'⟩ := factor_bounds hB hd
  have hfin := grouped_norm_linear hB hd u hu hs
  have hd0 : 0 < d := by linarith
  refine (Real.rpow_le_rpow (sum_nonneg fun i _ => hr i) hfin hd0.le).trans ?_
  refine (scalar_bound hd hk hk' (sum_nonneg fun i _ => sum_nonneg fun j _ =>
    hu i j) (hr 0)).trans (add_le_add ?_ le_rfl)
  have hpow (i) : 0 ≤ ∑ j, u i j ^ d :=
    sum_nonneg fun j _ => Real.rpow_nonneg (hu i j) _
  have heq : r 0 ^ d = ∑ j, u 0 j ^ d := by
    unfold r blockNorm
    rw [one_div, Real.rpow_inv_rpow (hpow 0) hd0.ne']
  exact heq.le

theorem grouped_norm_bound (hB : 0 < B) (hd : 1 < d) (hn : 0 < n)
    (u : ℕ → Fin B → ℝ) (hu : ∀ i j, 0 ≤ u i j)
    (hs : ∀ i < n, ∃ m : ℝ, 0 ≤ m ∧ (∀ j, m ≤ u i j) ∧ ∀ j, u (i+1) j ≤ m) :
    (∑ i ∈ range n, blockNorm d (u i)) ^ d ≤
      (∑ i ∈ range n, ∑ j, (u i j)^d) +
        constantOf d (factor B d) * (∑ i ∈ range n, ∑ j, u i j)^d := by
  have hpow (i) : 0 ≤ ∑ j, u i j ^ d :=
    sum_nonneg fun j _ => Real.rpow_nonneg (hu i j) _
  refine (grouped_norm_first hB hd u hu hs).trans (add_le_add ?_ le_rfl)
  exact single_le_sum (f := fun i => ∑ j, u i j ^ d) (fun i _ => hpow i)
    (mem_range.mpr hn)

/-- Power form of the grouped inequality, applied to subprobabilities
in consecutive blocks. The final extra row can be taken identically zero. -/
theorem grouped_first (hB : 0 < B) (hd : 1 < d)
    (p : ℕ → Fin B → ℝ) (hp : ∀ i j, 0 ≤ p i j)
    (hs : ∀ i < n, ∀ j k, p (i+1) k ≤ p i j) :
    (∑ i ∈ range n, (∑ j, p i j) ^ (1/d)) ^ d ≤
      (∑ j, p 0 j) + constantOf d (factor B d) *
        (∑ i ∈ range n, ∑ j, p i j ^ (1/d)) ^ d := by
  have hd0 : 0 < d := by linarith
  let u := fun i j => p i j ^ (1/d)
  have hu (i j) : 0 ≤ u i j := Real.rpow_nonneg (hp i j) _
  have hsort (i) (hi : i < n) :
      ∃ m : ℝ, 0 ≤ m ∧ (∀ j, m ≤ u i j) ∧ ∀ j, u (i+1) j ≤ m := by
    have hnemp : (univ : Finset (Fin B)).Nonempty :=
      ⟨⟨0,hB⟩,mem_univ _⟩
    obtain ⟨j,-,hj⟩ := exists_min_image univ (u i) hnemp
    exact ⟨u i j,hu _ _,fun k => hj k (mem_univ _),
      fun k => Real.rpow_le_rpow (hp _ _) (hs i hi j k) (by positivity)⟩
  have heq (i j) : u i j ^ d = p i j := by
    unfold u
    rw [one_div, Real.rpow_inv_rpow (hp i j) hd0.ne']
  have h := grouped_norm_first hB hd u hu hsort
  simp only [blockNorm, heq] at h
  exact h

theorem grouped_bound (hB : 0 < B) (hd : 1 < d) (hn : 0 < n)
    (p : ℕ → Fin B → ℝ) (hp : ∀ i j, 0 ≤ p i j)
    (hs : ∀ i < n, ∀ j k, p (i+1) k ≤ p i j) :
    (∑ i ∈ range n, (∑ j, p i j) ^ (1/d)) ^ d ≤
      (∑ i ∈ range n, ∑ j, p i j) + constantOf d (factor B d) *
        (∑ i ∈ range n, ∑ j, p i j ^ (1/d)) ^ d := by
  refine (grouped_first hB hd p hp hs).trans (add_le_add ?_ le_rfl)
  exact single_le_sum (f := fun i => ∑ j, p i j)
    (fun i _ => sum_nonneg fun j _ => hp i j) (mem_range.mpr hn)

end EntropyGrouping
