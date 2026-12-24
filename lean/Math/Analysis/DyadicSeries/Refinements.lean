module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Analysis.DyadicSeries.AllIntegers
public import Math.Analysis.DyadicSeries.DyadicProfile

@[expose] public section

/-! The full interval of limit points and the comparison constant 26. -/

noncomputable section
namespace MO94143.Dyadic
open Real Filter Finset
open scoped Topology

private def reserve (y : ℝ) := (18 + 18*y + 6*y^2 + 2*y^3) * exp (-y)

private lemma exp_cubic {y : ℝ} (hy : 0 ≤ y) :
    1 + y + y^2/2 + y^3/6 ≤ exp y := by
  simpa [sum_range_succ, Nat.factorial] using Real.sum_le_exp_of_nonneg hy 4

private lemma reserve_bounds {y : ℝ} (hy : 0 ≤ y) :
    0 ≤ reserve y ∧ reserve y ≤ 18 := by
  unfold reserve
  refine ⟨by positivity, ?_⟩
  rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
  linarith only [exp_cubic hy, sq_nonneg y, pow_nonneg hy 3]

private lemma reserve_gap {y : ℝ} (hy : 0 ≤ y) :
    (1+y) * (2*y^2 * exp (-y)) ≤ reserve y - reserve (2*y) := by
  have hc := exp_cubic hy
  simp only [reserve, two_mul y, exp_neg, exp_add]
  field_simp
  linarith only [hc, mul_le_mul_of_nonneg_left hc hy,
    mul_le_mul_of_nonneg_left hc (sq_nonneg y), sq_nonneg y,
    pow_nonneg hy 4, pow_nonneg hy 5]

private def budget (s k : ℕ) := reserve ((s:ℝ)/2^k)

private lemma weighted_step (s k : ℕ) :
    err s k + cost s (k+1) ≤ cost s k + budget s (k+1) - budget s k := by
  let y := (s:ℝ)/2^(k+1)
  have hy : 0 ≤ y := div_nonneg (Nat.cast_nonneg s) (pow_nonneg zero_le_two _)
  have hw := reserve_gap hy
  rw [show 2*y = (s:ℝ)/2^k by simp [y, pow_succ, div_mul_eq_div_div, mul_div_cancel₀]] at hw
  simp only [y, ← neg_div, cost, budget] at hw ⊢
  linarith only [hw, mul_le_mul_of_nonneg_left (err_succ s k) (add_nonneg zero_le_one hy),
    mul_le_mul_of_nonneg_right (step_factor s k) (err_nonneg s k)]

private lemma sum_error (s N : ℕ) : ∑ k ∈ range N, err s k ≤ 18 := by
  have acc (n : ℕ) : ∑ k ∈ range n, err s k + cost s n ≤ budget s n := by
    induction n with
    | zero =>
      simp only [sum_range_zero, zero_add, cost, err, term_zero, P, sub_self, mul_zero]
      exact (reserve_bounds (div_nonneg (Nat.cast_nonneg s) (pow_nonneg zero_le_two 0))).1
    | succ n ih =>
      rw [sum_range_succ]
      linarith only [ih, weighted_step s n]
  exact (le_add_of_nonneg_right (show 0 ≤ cost s N from
    mul_nonneg (add_nonneg zero_le_one (div_nonneg (Nat.cast_nonneg s)
      (pow_nonneg zero_le_two N))) (err_nonneg _ _))).trans
    ((acc N).trans (reserve_bounds (div_nonneg (Nat.cast_nonneg s) (pow_nonneg zero_le_two N))).2)

theorem difference_bound {s : ℕ} (hs : 1 ≤ s) :
    series s - B s ≤ 18 / s := by
  have hp : 0 < (s:ℝ) := Nat.cast_pos.mpr hs
  have he : Summable (err s) := ((summable_terms hs).sub (P_sum hp.le)).mul_left (s:ℝ)
  have hu := le_of_tendsto he.hasSum.tendsto_sum_nat (Eventually.of_forall (sum_error s))
  simpa only [err, tsum_mul_left, (summable_terms hs).tsum_sub (P_sum hp.le), series, B,
    le_div_iff₀ hp, mul_comm _ (s:ℝ)] using hu

/-- Comparison with the continuous profile, with the constant of Proposition 3.2. -/
theorem profile_gap {s : ℕ} (hs : 1 ≤ s) :
    1 / (10 * (s : ℝ)) < offset s - F s ∧ offset s - F s ≤ 26 / s := by
  have hp : 0 < (s : ℝ) := Nat.cast_pos.mpr hs
  refine ⟨lt_sub_iff_add_lt.mpr ((add_comm _ _).trans_lt (margin hs)), ?_⟩
  unfold offset F
  rw [show (26:ℝ)/s = 18/s + 8/s by ring]
  linarith only [difference_bound hs, (loss_bounds hp).2]

/-- Every value in the closed interval is the limit of a strict subsequence.
Conversely, the comparison bound excludes any further limits. -/
theorem cluster_interval (c : ℝ) :
    (∃ u : ℕ → ℕ, StrictMono u ∧ Tendsto (fun k => offset (u k)) atTop (𝓝 c)) ↔
      c ∈ Set.Icc (liminf offset atTop) (limsup offset atTop) := by
  constructor
  · rintro ⟨u, hu, hc⟩
    have hz : Tendsto (fun k => (26 : ℝ) / u k) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hu.tendsto_atTop)
    have ht := hu.tendsto_atTop.eventually (eventually_ge_atTop 1)
    exact ⟨ge_of_tendsto hc (ht.mono fun k hk =>
      (liminf_formula.2 (normalized hk)).trans (compare hk).1.le),
      (sub_zero c).symm.trans_le (le_of_tendsto (hc.sub hz) (ht.mono fun k hk =>
        (sub_le_comm.mp (profile_gap hk).2).trans (limsup_formula.2 (normalized hk))))⟩
  · intro hc
    obtain ⟨x,hx,rfl⟩ := (isPreconnected_Icc.image F F_cont).ordConnected.out
      liminf_formula.1 limsup_formula.1 hc
    exact (strictMono_subseq_of_tendsto_atTop (indices_top hx)).elim fun φ h =>
      ⟨indices x ∘ φ, h.2, (subsequence hx).comp h.1.tendsto_atTop⟩

/-- The catalogue statement records the worked example with exponent one. -/
theorem unit_example :
    (∀ k : ℕ, ∏ l ∈ Finset.Icc 1 k, (1 - (1 - (2 : ℝ)⁻¹ ^ l) ^ (1 : ℕ)) = ((2 : ℝ)⁻¹) ^ (k * (k + 1) / 2)) ∧
    Summable (fun k : ℕ => ∏ l ∈ Finset.Icc 1 k, (1 - (1 - (2 : ℝ)⁻¹ ^ l) ^ (1 : ℕ))) := by
  refine ⟨fun k => ?_, summable_terms (s := 1) le_rfl⟩
  simp only [pow_one, sub_sub_cancel, prod_pow_eq_pow_sum _ (fun i => i)]
  congr 1
  have h : ∑ i ∈ Icc 1 k, i = ∑ i ∈ range (k+1), i :=
    sum_subset (fun _ h => mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp h).2))
      (fun i hi hn => Nat.eq_zero_of_not_pos fun hnz =>
        hn (mem_Icc.mpr ⟨hnz, Nat.le_of_lt_succ (mem_range.mp hi)⟩))
  rw [h, sum_range_id, Nat.add_sub_cancel, Nat.mul_comm]

theorem B_continuousAt {x : ℝ} (hx : 0 < x) : ContinuousAt B x :=
  (B_cont (x+1) x ⟨hx.le, le_add_of_nonneg_right zero_le_one⟩).continuousAt
    (Icc_mem_nhds hx (lt_add_one x))

theorem F_continuousAt {x : ℝ} (hx : 0 < x) : ContinuousAt F x := by
  let a := x/2
  have ha : 0 < a := half_pos hx
  have hl (k : ℕ) : ContinuousOn (fun z => loss z k) (Set.Ici a) :=
    fun z hz =>
      let hc : ContinuousAt (fun u : ℝ => 2^k * u) z := continuousAt_const.mul continuousAt_id
      (hc.neg.rexp.mul ((B_continuousAt (mul_pos (pow_pos zero_lt_two k)
        (ha.trans_le hz))).comp hc)).continuousWithinAt
  have ht : ContinuousOn (fun z => ∑' k, loss z k) (Set.Ici a) :=
    continuousOn_tsum (f := fun k z => loss z k) hl (sum_geom.mul_left (4/a))
      (fun k z hz =>
        (Real.norm_of_nonneg (loss_pos (ha.trans_le hz) k).le).trans_le
          ((loss_le (ha.trans_le hz) k).trans (mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_left (Nat.ofNat_nonneg 4) ha hz)
            (pow_nonneg (inv_nonneg.mpr zero_le_two) k))))
  exact ((B_continuousAt hx).sub ((ht x (half_le_self hx.le)).continuousAt
    (Ici_mem_nhds (half_lt_self hx)))).sub ((continuousAt_log hx.ne').div_const _)

/-- Recover the profile as a limit along doublings, as in (2.2). -/
theorem doubling_limit {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n : ℕ => B (2^n*x) - n - log x/log 2) atTop (𝓝 (F x)) := by
  have hu : Tendsto (fun n : ℕ => (8 : ℝ)/(2^n*x)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Tendsto.atTop_mul_const hx
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two))
  have hz : Tendsto (fun n : ℕ => ∑' k, loss (2^n*x) k) atTop (𝓝 0) :=
    squeeze_zero (fun n => (loss_bounds (mul_pos (pow_pos zero_lt_two n) hx)).1.le)
      (fun n => (loss_bounds (mul_pos (pow_pos zero_lt_two n) hx)).2) hu
  have h := hz.const_add (F x)
  rw [add_zero] at h
  refine h.congr (fun n => ?_)
  rw [← periodic_pow hx n, F, log_mul (pow_pos zero_lt_two n).ne' hx.ne',
    log_pow, add_div, mul_div_cancel_right₀ _ (log_pos one_lt_two).ne']
  ring

theorem infimum_formula :
    sInf (offset '' Set.Ici 1) = liminf offset atTop := by
  have h : IsGLB (offset '' Set.Ici 1) (liminf offset atTop) := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨s, hs, rfl⟩
      exact (liminf_formula.2 (normalized hs)).trans (compare hs).1.le
    · obtain ⟨x, hx, hv⟩ := liminf_formula.1
      exact fun _ hl => (ge_of_tendsto (subsequence hx)
        (((indices_top hx).eventually (eventually_ge_atTop 1)).mono fun k hk =>
          hl ⟨indices x k, hk, rfl⟩)).trans_eq hv
  exact h.csInf_eq (Set.nonempty_Ici.image offset)

end MO94143.Dyadic
end
