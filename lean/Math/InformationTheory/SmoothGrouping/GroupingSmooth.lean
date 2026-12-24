module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.InformationTheory.SmoothGrouping.GroupingBound
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

@[expose] public section
/-!
A finite mass-constrained minimum for the smooth Rényi power.
The proof packs the largest available capacity first, using a two-variable
concave inequality. It works for unsorted competitors of arbitrary total mass
above the retention level. Locations are ordered by the original capacities.
-/
open Finset
noncomputable section
namespace EntropyGrouping

variable {ι : Type*} {a : ℝ}

private lemma pair_shift (ha : 0 < a) (ha' : a ≤ 1)
    {x y u v : ℝ} (hv : 0 ≤ v) (hx : v ≤ x) (hy : v ≤ y)
    (hux : x ≤ u) (huy : y ≤ u) (hs : u + v = x + y) :
    u^a + v^a ≤ x^a + y^a := by
  rcases (hx.trans hux).eq_or_lt with he | h
  · have hx' : x = v := by linarith
    have hy' : y = v := by linarith
    rw [hx', hy', he]
  have hu := hv.trans h.le
  let b := (x-v)/(u-v)
  have hp : b ≥ 0 := div_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr h.le)
  have hq : 0 ≤ 1-b := sub_nonneg.mpr ((div_le_one (sub_pos.mpr h)).mpr (by linarith))
  have hd : b * (u-v) = x-v := div_mul_cancel₀ _ (ne_of_gt (sub_pos.mpr h))
  have hc := Real.concaveOn_rpow ha.le ha'
  have h1 := hc.2 (show u ∈ Set.Ici 0 from hu) (show v ∈ Set.Ici 0 from hv)
    hp hq (show b+(1-b) = 1 by ring)
  have h2 := hc.2 (show u ∈ Set.Ici 0 from hu) (show v ∈ Set.Ici 0 from hv)
    hq hp (show 1-b+b = 1 by ring)
  simp only [smul_eq_mul] at h1 h2
  rw [show b*u+(1-b)*v=x by linarith] at h1
  rw [show (1-b)*u+b*v=y by linarith] at h2
  linarith

private lemma pack (ha : 0 < a) (ha' : a ≤ 1)
    (S : Finset ι) (r : ι → ℝ) {U x : ℝ}
    (hx : 0 ≤ x) (hx' : x ≤ U)
    (hr : ∀ j ∈ S, 0 ≤ r j ∧ r j ≤ U) :
    ∃ (u : ℝ) (z : ι → ℝ), 0 ≤ u ∧ u ≤ U ∧
      (∀ j ∈ S, 0 ≤ z j ∧ z j ≤ r j) ∧
      u = min U (x + ∑ j ∈ S, r j) ∧
      u + ∑ j ∈ S, z j = x + ∑ j ∈ S, r j ∧
      u ^ a + ∑ j ∈ S, (z j)^a ≤ x^a + ∑ j ∈ S, (r j)^a := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨x,r,hx,hx',by simp,by simp [min_eq_right hx'],by simp,by simp⟩
  | @insert i S hi ih =>
    obtain ⟨w,y,hw,hw',hy,he,hs,hf⟩ := ih (fun j hj => hr j (mem_insert_of_mem hj))
    obtain ⟨hri,hri'⟩ := hr i (mem_insert_self _ _)
    let u := min U (w + r i)
    let v := w + r i - u
    have hu : u ≤ U := min_le_left _ _
    have hv : 0 ≤ v := sub_nonneg.mpr (min_le_right _ _)
    have hwu : w ≤ u := le_min hw' (by linarith)
    have hiu : r i ≤ u := le_min hri' (by linarith)
    have hvw : v ≤ w := by unfold v; linarith
    have hvi : v ≤ r i := by unfold v; linarith
    have hsum : u + v = w + r i := by unfold v; ring
    have hpair := pair_shift ha ha' hv hvw hvi hwu hiu hsum
    let z (j : ι) := if j = i then v else y j
    have hz (j : ι) (hj : j ∈ S) : z j = y j := ite_eq_right (by rintro rfl; contradiction)
    have hzi : z i = v := ite_eq_left rfl
    refine ⟨u,z,hw.trans hwu,hu,?_,?_,?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with h | h
      · subst j; rw [hzi]; exact ⟨hv,hvi⟩
      · rw [hz j h]; exact hy _ h
    · rw [sum_insert hi]
      unfold u
      rw [he]
      rcases le_total U (x + ∑ j ∈ S, r j) with ht | ht
      · rw [min_eq_left ht, min_eq_left (show U ≤ U + r i by linarith),
          min_eq_left (show U ≤ x + (r i + ∑ j ∈ S, r j) by linarith)]
      · rw [min_eq_right ht, show (x + ∑ j ∈ S, r j) + r i =
          x + (r i + ∑ j ∈ S, r j) by ring]
    · rw [sum_insert hi, sum_insert hi, hzi, sum_congr rfl hz]
      linarith
    · rw [sum_insert hi, sum_insert hi, hzi, sum_congr (s₂ := S) (f := fun j => (z j)^a)
          (g := fun j => (y j)^a) rfl (by intro j hj; rw [hz j hj])]
      linarith

variable [LinearOrder ι]

def retain (S : Finset ι) (p : ι → ℝ) (s : ℝ) (i : ι) : ℝ :=
  min (p i) (max 0 (s - ∑ j ∈ S.filter (· < i), p j))


lemma retain_bounds (S : Finset ι) {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (s : ℝ) (i : ι) :
    0 ≤ retain S p s i ∧ retain S p s i ≤ p i :=
  ⟨le_min (hp i) (le_max_left _ _), min_le_left _ _⟩

lemma retain_antitone (S : Finset ι) {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (ho : Antitone p)
    (s : ℝ) : Antitone (retain S p s) := by
  intro i j hij
  have hS : S.filter (· < i) ⊆ S.filter (· < j) := by
    intro k hk
    obtain ⟨hk, hki⟩ := mem_filter.mp hk
    exact mem_filter.mpr ⟨hk, lt_of_lt_of_le hki hij⟩
  exact min_le_min (ho hij) (max_le_max le_rfl (sub_le_sub_left
    (sum_le_sum_of_subset_of_nonneg hS (fun k _ _ => hp k)) _))

/-- The prefix truncation attains exactly the desired mass (zero if the
target is negative). No other feasible vector has a lower power sum. -/
theorem retain_minimizes (ha : 0 < a) (ha' : a ≤ 1)
    (S : Finset ι) {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (ho : Antitone p)
    (s : ℝ) (r : ι → ℝ) (hr : ∀ i ∈ S, 0 ≤ r i ∧ r i ≤ p i)
    (hs : s ≤ ∑ i ∈ S, r i) :
    (∑ i ∈ S, retain S p s i) = max 0 s ∧
      (∑ i ∈ S, (retain S p s i)^a) ≤ ∑ i ∈ S, (r i)^a := by
  induction S using Finset.induction_on_min generalizing s r with
  | empty =>
    simp only [sum_empty] at hs
    simp [max_eq_left hs]
  | insert i S hi ih =>
    have hn : i ∉ S := fun h => lt_irrefl _ (hi i h)
    have hsub (j : ι) (hj : j ∈ S) := hr j (mem_insert_of_mem hj)
    obtain ⟨hri, hri'⟩ := hr i (mem_insert_self _ _)
    obtain ⟨u,z,hu,hu',hz,he,ht,hf⟩ := pack ha ha' S r hri hri'
      (fun j hj => ⟨(hsub j hj).1,(hsub j hj).2.trans (ho (hi j hj).le)⟩)
    rw [sum_insert hn] at hs
    have hs' : s - p i ≤ ∑ j ∈ S, z j := by linarith
    obtain ⟨hm,hle⟩ := ih (s-p i) z (fun j hj =>
      ⟨(hz j hj).1, (hz j hj).2.trans (hsub j hj).2⟩) hs'
    have hi0 : S.filter (· < i) = ∅ := by
      exact filter_eq_empty_iff.mpr (fun j hj => (hi j hj).not_gt)
    have hfirst : retain (insert i S) p s i = min (p i) (max 0 s) := by
      simp [retain,filter_insert,hi0]
    have hrest (j : ι) (hj : j ∈ S) :
        retain (insert i S) p s j = retain S p (s-p i) j := by
      have hn' : i ∉ S.filter (· < j) := fun h => hn (mem_filter.mp h).1
      simp only [retain,filter_insert,ite_eq_left (hi j hj),sum_insert hn',sub_add_eq_sub_sub]
    have hsum := sum_congr (s₁ := S) rfl hrest
    have hpow := sum_congr (s₁ := S) rfl (fun j hj => congrArg (fun x : ℝ => x^a) (hrest j hj))
    constructor
    · rw [sum_insert hn,hfirst,hsum,hm]
      rcases le_total s 0 with ht' | ht'
      · rw [max_eq_left ht', min_eq_right (hp i),
            max_eq_left (sub_nonpos.mpr (ht'.trans (hp i))), add_zero]
      rw [max_eq_right ht']
      rcases le_total s (p i) with hc | hc
      · rw [min_eq_right hc, max_eq_left (sub_nonpos.mpr hc), add_zero]
      rw [min_eq_left hc, max_eq_right (sub_nonneg.mpr hc)]
      ring
    · have hleu : min (p i) (max 0 s) ≤ u := by
        have ht' : 0 ≤ r i + ∑ j ∈ S, r j := add_nonneg hri
          (sum_nonneg (fun j hj => (hsub j hj).1))
        rw [he]
        exact min_le_min le_rfl (max_le ht' hs)
      have hpow' := Real.rpow_le_rpow (le_min (hp i) (le_max_left (0:ℝ) s)) hleu ha.le
      rw [sum_insert hn,sum_insert hn,hfirst,hpow]
      exact (add_le_add hpow' hle).trans hf


variable {n B : ℕ} {d : ℝ}

lemma sum_retain (S : Finset ι) {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (ho : Antitone p)
    (s : ℝ) :
    (∑ i ∈ S, retain S p s i) = min (∑ i ∈ S, p i) (max 0 s) := by
  rcases le_total s (∑ i ∈ S, p i) with h | h
  · have he := (retain_minimizes (a := 1) zero_lt_one le_rfl S hp ho s p
        (fun i _ => ⟨hp i, le_rfl⟩) h).1
    rw [he,min_eq_right (max_le (sum_nonneg (fun j _ => hp j)) h)]
  have hs (i : ι) (hi : i ∈ S) :
      p i + ∑ j ∈ S.filter (· < i), p j ≤ s := by
    have hh : insert i (S.filter (· < i)) ⊆ S := by
      intro j hj
      rcases mem_insert.mp hj with rfl | h'
      · exact hi
      exact (mem_filter.mp h').1
    have hne : i ∉ S.filter (· < i) := by simp
    rw [← sum_insert hne]
    exact (sum_le_sum_of_subset_of_nonneg hh (fun j _ _ => hp j)).trans h
  rw [min_eq_left (h.trans (le_max_right _ _))]
  exact sum_congr rfl (fun i hi =>
    min_eq_left ((le_sub_iff_add_le.mpr (hs i hi)).trans (le_max_right _ _)))

/-- The smooth power is written with its retained mass rather than
the excluded mass. The next result identifies it with the actual minimum. -/
def smooth [Fintype ι] (d s : ℝ) (p : ι → ℝ) : ℝ :=
  (∑ i, (retain univ p s i)^(1/d))^d

theorem smooth_isLeast [Fintype ι] (hd : 1 < d) {p : ι → ℝ}
    (hp : ∀ i, 0 ≤ p i) (ho : Antitone p) (s : ℝ) (hs : s ≤ ∑ i, p i) :
    IsLeast {v : ℝ | ∃ r : ι → ℝ, (∀ i, 0 ≤ r i ∧ r i ≤ p i) ∧
      s ≤ (∑ i, r i) ∧ v = (∑ i, (r i)^(1/d))^d} (smooth d s p) := by
  have hd0 : 0 < d := by linarith
  have ha : 0 < 1/d := by positivity
  have ha' : 1/d ≤ 1 := (div_le_one hd0).mpr hd.le
  constructor
  · refine ⟨retain univ p s, retain_bounds univ hp s,?_,rfl⟩
    rw [sum_retain univ hp ho]
    exact le_min hs (le_max_right _ _)
  rintro v ⟨r,hr,hs',rfl⟩
  exact Real.rpow_le_rpow
    (sum_nonneg fun i _ => Real.rpow_nonneg (retain_bounds univ hp s i).1 _)
    (retain_minimizes ha ha' univ hp ho s r (fun i _ => hr i) hs').2 hd0.le

lemma rows_antitone {p : Cell n B → ℝ} (ho : Antitone p) : Antitone (rows p) := by
  intro i j hij
  rcases hij.eq_or_lt with rfl | h
  · exact le_rfl
  exact sum_le_sum (fun k _ => ho (Prod.Lex.toLex_le_toLex.mpr (Or.inl h)))

lemma sum_cells (p : Cell n B → ℝ) :
    (∑ i : Fin n, ∑ j : Fin B, p (toLex (i,j))) = ∑ x, p x := by
  rw [← Equiv.sum_comp (toLex : Fin n × Fin B ≃ Cell n B) p, Fintype.sum_prod_type]

lemma before_cell (p : Cell n B → ℝ) (i : Fin n) (j : Fin B) :
    ∑ x ∈ univ.filter (· < (toLex (i,j) : Cell n B)), p x =
      (∑ k ∈ univ.filter (· < i), rows p k) +
      ∑ l ∈ univ.filter (· < j), p (toLex (i,l)) := by
  rw [sum_filter,← sum_cells,sum_filter,sum_filter]
  let f (k : Fin n) (l : Fin B) := if l < j then p (toLex (k,l)) else 0
  have h0 : (∑ k : Fin n, if k = i then ∑ l : Fin B, f k l else 0) =
      ∑ l : Fin B, if l < j then p (toLex (i,l)) else 0 := by simp [f]
  rw [← h0,← sum_add_distrib]
  refine sum_congr rfl ?_
  intro k _
  rcases lt_trichotomy k i with h | h | h
  · simp [Prod.Lex.toLex_lt_toLex, h, h.ne, rows]
  · subst k; simp [Prod.Lex.toLex_lt_toLex, f]
  · simp [Prod.Lex.toLex_lt_toLex, h.not_gt, h.ne']

/-- Summing consecutive complete blocks commutes exactly with truncation.
A last incomplete block can be filled out with zero entries. -/
theorem retain_rows {p : Cell n B → ℝ} (hp : ∀ x, 0 ≤ p x) (ho : Antitone p)
    (s : ℝ) : rows (retain univ p s) = retain univ (rows p) s := by
  funext i
  let f (j : Fin B) := p (toLex (i,j))
  have hf : Antitone f := by
    intro k l h
    exact ho (Prod.Lex.toLex_le_toLex.mpr (Or.inr ⟨rfl,h⟩))
  let t := s - ∑ k ∈ univ.filter (· < i), rows p k
  have h1 (j : Fin B) : retain univ p s (toLex (i,j)) = retain univ f t j := by
    unfold retain
    rw [before_cell,sub_add_eq_sub_sub]
  change (∑ j : Fin B, retain univ p s (toLex (i,j))) = _
  rw [sum_congr rfl (fun j _ => h1 j),sum_retain univ (p := f) (fun _ => hp _) hf t]
  rfl


/-- On a sorted array the additive term can be reduced to its first row. -/
theorem cells_first (hB : 0 < B) (hd : 1 < d) (hn : 0 < n)
    (q : Cell n B → ℝ) (hq : ∀ x, 0 ≤ q x) (ho : Antitone q) :
    (∑ i, (rows q i)^(1/d))^d ≤
      rows q ⟨0, hn⟩ + constantOf d (factor B d) * (∑ x, (q x)^(1/d))^d := by
  let w (i : ℕ) (j : Fin B) := if hi : i < n then q (toLex (⟨i,hi⟩,j)) else 0
  have hw (i : ℕ) (j : Fin B) : 0 ≤ w i j := by
    unfold w; split
    · exact hq _
    · exact le_rfl
  have hs (i : ℕ) (hi : i < n) (j k : Fin B) : w (i+1) k ≤ w i j := by
    by_cases hi' : i+1 < n
    · simp only [w,dite_eq_left hi,dite_eq_left hi']
      exact ho (Prod.Lex.toLex_le_toLex.mpr (Or.inl (show (⟨i,hi⟩ : Fin n) < ⟨i+1,hi'⟩ from
        Fin.mk_lt_mk.mpr (Nat.lt_succ_self i))))
    · simpa [w,hi'] using hw i j
  have H := grouped_first hB hd w hw hs
  rw [← Fin.sum_univ_eq_sum_range (fun i => (∑ j, w i j)^(1/d)),
      ← Fin.sum_univ_eq_sum_range (fun i => ∑ j, (w i j)^(1/d))] at H
  rw [← sum_cells (fun x => (q x)^(1/d))]
  simpa only [w,Fin.isLt,hn,dite_true,Fin.eta,rows] using H

private lemma cells_bound (hB : 0 < B) (hd : 1 < d) (hn : 0 < n)
    (q : Cell n B → ℝ) (hq : ∀ x, 0 ≤ q x) (ho : Antitone q) :
    (∑ i, (rows q i)^(1/d))^d ≤
      (∑ x, q x) + constantOf d (factor B d) * (∑ x, (q x)^(1/d))^d := by
  refine (cells_first hB hd hn q hq ho).trans (add_le_add ?_ le_rfl)
  rw [← sum_cells q]
  exact single_le_sum (f := rows q) (fun i _ => sum_nonneg fun j _ => hq _)
    (mem_univ (⟨0, hn⟩ : Fin n))

/-- For arbitrary retained mass s (in particular s = 1 - ε), the optimal
array coefficient gives the same upper bound for the true smoothed minima. -/
theorem grouped_smooth (hB : 0 < B) (hd : 1 < d) (hn : 0 < n)
    {p : Cell n B → ℝ} (hp : ∀ x, 0 ≤ p x) (ho : Antitone p)
    {s : ℝ} (hs : 0 ≤ s) (ht : s ≤ ∑ x, p x) :
    smooth d s (rows p) ≤ s + constantOf d (factor B d) * smooth d s p := by
  have H := cells_bound hB hd hn (retain univ p s)
    (fun x => (retain_bounds univ hp s x).1) (retain_antitone univ hp ho s)
  rw [retain_rows hp ho, sum_retain univ hp ho, max_eq_right hs, min_eq_right ht] at H
  exact H

/-- Probability form, with the minimization problems exhibited on both sides. -/
theorem probability_bound (hB : 0 < B) (hd : 1 < d) (hn : 0 < n)
    {p : Cell n B → ℝ} (hp : ∀ x, 0 ≤ p x) (ho : Antitone p)
    (hm : ∑ x, p x = 1) {ε : ℝ} (he : 0 ≤ ε) (he' : ε ≤ 1) :
    IsLeast {v : ℝ | ∃ r : Cell n B → ℝ, (∀ x, 0 ≤ r x ∧ r x ≤ p x) ∧
      1-ε ≤ (∑ x, r x) ∧ v = (∑ x, (r x)^(1/d))^d} (smooth d (1-ε) p) ∧
    IsLeast {v : ℝ | ∃ r : Fin n → ℝ, (∀ i, 0 ≤ r i ∧ r i ≤ rows p i) ∧
      1-ε ≤ (∑ i, r i) ∧ v = (∑ i, (r i)^(1/d))^d} (smooth d (1-ε) (rows p)) ∧
    smooth d (1-ε) (rows p) ≤ 1-ε + constantOf d (factor B d) * smooth d (1-ε) p := by
  have hs : 1-ε ≤ ∑ x, p x := by rw [hm]; linarith
  have ht : 1-ε ≤ ∑ i, rows p i := by unfold rows; rw [sum_cells]; exact hs
  exact ⟨smooth_isLeast hd hp ho _ hs,
    smooth_isLeast hd (fun i => sum_nonneg (fun _ _ => hp _)) (rows_antitone ho) _ ht,
    grouped_smooth hB hd hn hp ho (sub_nonneg.mpr he') hs⟩

end EntropyGrouping
