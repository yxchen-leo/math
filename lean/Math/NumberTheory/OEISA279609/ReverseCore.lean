module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Support.NumberTheory.OEISA279609.RobinReduction

@[expose] public section

/-!
# A279609. The converse, elementary part
We use exactly the OMA definition, including all ties among CA maximizers.
The two auxiliary inputs in this module are instantiated in Reverse.lean.
-/

namespace A279609Converse

open Real Filter Set CA279609 OMA.S_oeis_a279609
open ArithmeticFunction (sigma)

noncomputable section
def B (n : ℕ) : ℝ :=
  (harmonic n : ℝ) + exp (harmonic n : ℝ) * log (harmonic n : ℝ)

def D (n : ℕ) : ℝ := B n - (sigma 1 n : ℝ)

def BoundedBelow : Prop := ∃ L : ℝ, ∀ n : ℕ, IsCA n → L ≤ D n

def EventuallyNondecreasing : Prop :=
  ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → IsCA m → IsCA n → m < n → F m ≤ F n

def HaveMax : Prop := ∀ e : ℝ, 0 < e → ∃ m : ℕ, 1 < m ∧ Supports e m

def LagariasBound : Prop :=
  ∀ n : ℕ, 20 ≤ n → B n ≤ exp eulerMascheroniConstant * (n : ℝ) * log (log n) +
    24 * (n : ℝ) / log n

theorem ca_large (hmax : HaveMax) (N : ℕ) : ∃ m : ℕ, N < m ∧ IsCA m := by
  obtain ⟨p, hpN, hp⟩ := Nat.exists_infinite_primes (N+1)
  have hlog : 0 < log p := log_pos (by exact_mod_cast hp.one_lt)
  let e : ℝ := (1 / ((p : ℝ) + 1) / 2) / log p
  have he : 0 < e := by unfold e; positivity
  obtain ⟨m, hm, h⟩ := hmax e he
  have hpm : p ∣ m := by
    by_contra hmiss
    have hi := missing_prime hm h hp hmiss
    unfold e at hi
    rw [div_mul_cancel₀ _ hlog.ne'] at hi
    linarith [show (0 : ℝ) < 1 / ((p : ℝ) + 1) by positivity]
  have := Nat.le_of_dvd (by omega : 0 < m) hpm
  exact ⟨m, by omega, (ca_iff m).2 ⟨hm, e, he, h⟩⟩

theorem floor_bound (n : ℕ) : (F n : ℝ) ≤ D n := by
  unfold F D B
  push_cast
  exact sub_le_sub (Int.floor_le _) le_rfl

theorem eventually_of_monotone (h : Monotonicity) : EventuallyNondecreasing :=
  ⟨0, fun m n _ hm hn hmn => h m n hm hn hmn⟩

theorem bounded_of_eventually (hmax : HaveMax) (h : EventuallyNondecreasing) :
    BoundedBelow := by
  classical
  obtain ⟨N, hN⟩ := h
  obtain ⟨m, hmN, hm⟩ := ca_large hmax N
  let T := (Finset.range (m+1)).image D
  have ht : T.Nonempty := ⟨D m, Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr (by omega), rfl⟩⟩
  refine ⟨min (T.min' ht) (F m : ℝ), fun n hn => ?_⟩
  rcases le_or_gt n m with hnm | hmn
  · exact (min_le_left _ _).trans (Finset.min'_le _ _ (Finset.mem_image.mpr
      ⟨n, Finset.mem_range.mpr (by omega), rfl⟩))
  · exact (min_le_right _ _).trans ((Int.cast_le.mpr
      (hN m n hmN.le hm hn hmn)).trans (floor_bound n))

/-- Neighbours are taken in the full ordered set of maximizers. -/
theorem bracket (hmax : HaveMax) {a k : ℕ} (ha : IsCA a) (hak : a ≤ k)
    (hk : ¬IsCA k) : ∃ m n : ℕ, a ≤ m ∧ m < k ∧ k < n ∧ IsCA m ∧ IsCA n ∧
      ∀ j, m < j → j < n → ¬IsCA j := by
  classical
  obtain ⟨b, hkb, hb⟩ := ca_large hmax k
  let L := (Finset.Icc a k).filter IsCA
  let R := (Finset.Icc k b).filter IsCA
  have hL : L.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hak⟩, ha⟩⟩
  have hR : R.Nonempty := ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hkb.le, le_rfl⟩, hb⟩⟩
  let m := L.max' hL
  let n := R.min' hR
  obtain ⟨hml, hm⟩ := Finset.mem_filter.mp (show m ∈ L from Finset.max'_mem L hL)
  obtain ⟨hnr, hn⟩ := Finset.mem_filter.mp (show n ∈ R from Finset.min'_mem R hR)
  obtain ⟨ham, hmk⟩ := Finset.mem_Icc.mp hml
  obtain ⟨hkn, hnb⟩ := Finset.mem_Icc.mp hnr
  refine ⟨m, n, ham, hmk.lt_of_ne (fun he => hk (he ▸ hm)),
    hkn.lt_of_ne (fun he => hk (he.symm ▸ hn)), hm, hn, ?_⟩
  intro j hmj hjn hj
  rcases le_or_gt j k with hjk | hkj
  · have hjL : j ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hjk⟩, hj⟩
    exact (not_le_of_gt hmj) (Finset.le_max' L j hjL)
  · have hjR : j ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hkj.le, by omega⟩, hj⟩
    exact (not_le_of_gt hjn) (Finset.min'_le R j hjR)

/-- Lemma 3 for a majorant concave on the positive half-line. -/
theorem interpolate_concave {q : ℝ → ℝ} (hq : ConcaveOn ℝ (Ioi 0) q)
    {a b e C s : ℝ} (ha : 0 < a) (hb : 0 < b) (hC : 0 ≤ C) (hs : s ∈ Icc a b)
    (hl : C * exp (e*a) ≤ q a) (hr : C * exp (e*b) ≤ q b) :
    C * exp (e*s) ≤ q s := by
  have hExp : ConvexOn ℝ (Ioi 0) (fun x : ℝ => exp (e*x)) := by
    refine ⟨convex_Ioi _, ?_⟩
    intro x hx y hy u v hu hv huv
    have h := convexOn_exp.2 (mem_univ (e*x)) (mem_univ (e*y)) hu hv huv
    simpa only [smul_eq_mul, mul_add, mul_left_comm e] using h
  have hfun : ConvexOn ℝ (Ioi 0) (fun x : ℝ => C * exp (e*x) - q x) :=
    (hExp.smul hC).sub hq
  have hmax := hfun.le_max_of_mem_Icc ha hb hs
  exact sub_nonpos.mp (hmax.trans (max_le (sub_nonpos.mpr hl) (sub_nonpos.mpr hr)))

theorem transfer_concave (hmax : HaveMax) {q : ℝ → ℝ} (hq : ConcaveOn ℝ (Ioi 0) q)
    (h : ∀ᶠ n : ℕ in atTop, IsCA n → (sigma 1 n : ℝ) / n ≤ q (log n)) :
    ∀ᶠ n : ℕ in atTop, (sigma 1 n : ℝ) / n ≤ q (log n) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  obtain ⟨a,haN,ha⟩ := ca_large hmax N
  filter_upwards [eventually_ge_atTop a] with k hak
  by_cases hk : IsCA k
  · exact hN k (haN.le.trans hak) hk
  obtain ⟨m,n,ham,hmk,hkn,hm,hn,hgap⟩ := bracket hmax ha hak hk
  obtain ⟨e,_,hsm,_,heq⟩ := common_support hm hn (by omega) hgap
  have hm1 := hm.1
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hmk' : log m < log k := log_lt_log hm0 (by exact_mod_cast hmk)
  have hkn' : log k < log n := log_lt_log hk0 (by exact_mod_cast hkn)
  have hml : 0 < log m := log_pos (by exact_mod_cast hm1)
  have H {j : ℕ} (hj : 0 < j) :
      exp (score e j) * exp (e*log j) = (sigma 1 j : ℝ) / j := by
    rw [← exp_add]; simp [score,height,exp_sub,exp_log,show (0:ℝ)<j by exact_mod_cast hj,
      show 0 < (sigma 1 j : ℝ) by positivity]
  have hl := hN m (by omega) hm
  have hr := hN n (by omega) hn
  rw [← H (by omega : 0 < m)] at hl
  rw [← H (by omega : 0 < n), ← heq] at hr
  refine le_trans ?_ (interpolate_concave hq hml (hml.trans (hmk'.trans hkn'))
    (exp_pos _).le ⟨hmk'.le, hkn'.le⟩ hl hr)
  rw [← H (by omega : 0 < k)]
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (hsm _ (by omega))) (exp_pos _).le

/-- Compose a positive concave height function with the increasing logarithm. -/
theorem concave_log_height {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Ioi 0) f)
    (hpos : ∀ s, 0 < s → 0 < f s) {K : ℝ} (hK : 0 ≤ K) :
    ConcaveOn ℝ (Ioi 0) (fun s => K * log (f s)) := by
  suffices h : ConcaveOn ℝ (Ioi 0) (fun s => log (f s)) from h.smul hK
  refine ⟨convex_Ioi _, ?_⟩
  intro x hx y hy u v hu hv huv
  have hx' := hpos x hx
  have hy' := hpos y hy
  exact (strictConcaveOn_log_Ioi.concaveOn.2 hx' hy' hu hv huv).trans
    (log_le_log (show u • f x + v • f y ∈ Ioi (0 : ℝ) from
      convex_Ioi _ hx' hy' hu hv huv) (hf.2 hx hy hu hv huv))

theorem transfer (hmax : HaveMax) {K d : ℝ} (hK : 0 ≤ K) (hd : 0 < d)
    (h : ∀ᶠ n : ℕ in atTop, IsCA n → (sigma 1 n : ℝ) / n ≤ K * log (log n + d)) :
    ∀ᶠ n : ℕ in atTop, (sigma 1 n : ℝ) / n ≤ K * log (log n + d) := by
  have hc : ConcaveOn ℝ (Ioi 0) (fun s : ℝ => s + d) :=
    (concaveOn_id (convex_Ioi _)).add_const d
  exact transfer_concave hmax (concave_log_height hc (fun _ hs => add_pos hs hd) hK) h

end
end A279609Converse
