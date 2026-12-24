module

public import Math.InformationTheory.SmoothGrouping.CapDomain

/-!
# From a source to its normalized retained letters

All power sums use the fixed retained mass s. The discarded mass is
bounded by N times every retained probability except possibly the last.
-/

@[expose] public section
noncomputable section
open Finset Filter Topology
namespace EntropyGrouping.FiniteCap

variable {B n N : ℕ} {s d a x y : ℝ}


def view (u : ℕ → Fin B → ℝ) (x : Cell n B) : ℝ :=
  u (ofLex x).1.val (ofLex x).2

def unpack (q : Cell n B → ℝ) (i : ℕ) (j : Fin B) : ℝ :=
  if h : i < n then q (toLex (⟨i,h⟩,j)) else 0

theorem view_unpack (q : Cell n B → ℝ) (x : Cell n B) : view (unpack q) x = q x := by
  simp [view,unpack]

theorem view_sum (u : ℕ → Fin B → ℝ) (g : ℝ → ℝ) :
    (∑ x : Cell n B, g (view u x)) = ∑ i ∈ range n, ∑ j, g (u i j) := by
  rw [← sum_cells, ← Fin.sum_univ_eq_sum_range (fun i => ∑ j, g (u i j))]
  rfl

theorem unpack_sum (q : Cell n B → ℝ) (g : ℝ → ℝ) :
    (∑ i ∈ range n, ∑ j, g (unpack q i j)) = ∑ x, g (q x) := by
  rw [← view_sum (n := n)]
  simp only [view_unpack]

theorem unpack_order {q : Cell n B → ℝ} (hq : ∀ i, 0 ≤ q i) (ho : Antitone q) :
    Ordered n (unpack q) := by
  have hn (i j) : 0 ≤ unpack q i j := by
    unfold unpack
    split
    · exact hq _
    · exact le_rfl
  refine ⟨hn,?_,?_⟩
  · intro i j k hjk
    unfold unpack
    split
    · exact ho (Prod.Lex.toLex_le_toLex.mpr (Or.inr ⟨rfl,hjk⟩))
    · exact le_rfl
  · intro i hi j k
    by_cases hh : i+1 < n
    · simp only [unpack,dite_eq_left hh,dite_eq_left hi]
      exact ho (Prod.Lex.toLex_le_toLex.mpr (Or.inl (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i))))
    · simpa [unpack,hh] using hn i j

def energy (d : ℝ) (n : ℕ) (u : ℕ → Fin B → ℝ) : ℝ :=
  ∑ i ∈ range n, ∑ j, u i j ^ d

def grouped (d : ℝ) (n : ℕ) (u : ℕ → Fin B → ℝ) : ℝ :=
  ∑ i ∈ range n, blockNorm d (u i)

def score (d : ℝ) (n : ℕ) (u : ℕ → Fin B → ℝ) : ℝ :=
  grouped d n u ^ d - energy d n u

/-- The original ratio equals the score of the normalized, retained source. -/
theorem ratio_unpacked (hd : 1 < d) (hs : 0 < s) (hs1 : s ≤ 1)
    {p : Cell n B → ℝ} (hp : p ∈ sources n B N) :
    ratio d s p = score d n (normalize d n (unpack (retain univ p s))) := by
  let q := retain univ p s
  have ho := unpack_order (fun i => (retain_bounds univ hp.1.1 s i).1)
    (retain_antitone univ hp.1.1 hp.2.1 s)
  have hm : (∑ i ∈ range n, ∑ j, unpack q i j) = s := by
    rw [unpack_sum q (fun x => x),sum_retain univ hp.1.1 hp.2.1,hp.2.2.1,
      max_eq_right hs.le,min_eq_right hs1]
  have hq := ratio_eq hd ho.1 (show 0 < ∑ i ∈ range n, ∑ j, unpack q i j from hs.trans_eq hm.symm)
  change _ = (∑ i ∈ range n, blockNorm d (normalize d n (unpack q) i))^d -
    ∑ i ∈ range n, ∑ j, normalize d n (unpack q) i j ^ d
  rw [← hq]
  have hr : (∑ i ∈ range n, (∑ j, unpack q i j)^(1/d)) = ∑ i, (rows q i)^(1/d) := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => (∑ j, unpack q i j)^(1/d))]
    simp [rows,unpack]
  unfold ratio smooth retainedRatio rootMass
  rw [← retain_rows hp.1.1 hp.2.1,hm,hr,unpack_sum q (fun x => x^(1/d))]

theorem before_last {p : Cell n B → ℝ} (hp : p ∈ sources n B N)
    {i j : Cell n B} (hij : i < j) (hj : 0 < retain univ p s j) :
    retain univ p s i = p i := by
  have h : 0 < max 0 (s - ∑ k ∈ univ.filter (· < j), p k) :=
    hj.trans_le (min_le_right _ _)
  have hl : (∑ k ∈ univ.filter (· < j), p k) < s :=
    sub_pos.mp ((lt_max_iff.mp h).resolve_left (lt_irrefl _))
  have hin : insert i (univ.filter (· < i)) ⊆ univ.filter (· < j) := by
    intro k hk
    rcases mem_insert.mp hk with rfl | hk
    · exact mem_filter.mpr ⟨mem_univ _,hij⟩
    · exact mem_filter.mpr ⟨mem_univ _,lt_trans (mem_filter.mp hk).2 hij⟩
  have he := (sum_le_sum_of_subset_of_nonneg hin
    (f := p) (fun z _ _ => hp.1.1 z)).trans hl.le
  rw [sum_insert (by simp)] at he
  exact min_eq_left ((le_sub_iff_add_le.mpr he).trans (le_max_right _ _))

theorem discard_bound (h : N ≤ n*B) (hs : 0 < s) (hs1 : s ≤ 1)
    {p : Cell n B → ℝ} (hp : p ∈ sources n B N) {i : Cell n B}
    (hi : retain univ p s i = p i) (hi' : 0 < retain univ p s i) : 1-s ≤ N * retain univ p s i := by
  let q := retain univ p s
  have hm : (∑ k, q k) = s := by
    rw [sum_retain univ hp.1.1 hp.2.1,hp.2.2.1,max_eq_right hs.le,min_eq_right hs1]
  calc
    1-s = ∑ k, (p k - q k) := by rw [sum_sub_distrib,hm,hp.2.2.1]
    _ ≤ ∑ k : Cell n B, if position k < N then p i else 0 := by
      refine sum_le_sum ?_
      intro k _
      have hq := (retain_bounds univ hp.1.1 s k).1
      split
      · rcases le_total i k with ik | ki
        · exact (sub_le_self _ hq).trans (hp.2.1 ik)
        · have hki : q k = p k := by
            rcases ki.eq_or_lt with e | lt
            · rw [e]; exact hi
            exact before_last hp lt hi'
          rw [hki,sub_self]; exact hp.1.1 _
      · rw [hp.2.2.2 k (by omega)]
        exact sub_nonpos.mpr hq
    _ = N*retain univ p s i := by rw [prefix_const h,hi]

/-- Necessary finite constraints on the normalized array. In the final
field z is arbitrary, so it can in particular be the leading cell. -/
def Feasible (d s : ℝ) (N n : ℕ) (u : ℕ → Fin B → ℝ) : Prop :=
  Ordered n u ∧ (∑ i ∈ range n, ∑ j, u i j) = 1 ∧
  (∀ i : Cell n B, N ≤ position i → view u i = 0) ∧
  ∀ i j z : Cell n B, i < j → 0 < view u j →
    (1-s) * view u z ^ d ≤ N * s * view u i ^ d

theorem profile_of_source (h : N ≤ n*B) (hd : 1 < d) (hs : 0 < s) (hs1 : s ≤ 1)
    {p : Cell n B → ℝ} (hp : p ∈ sources n B N) :
    Feasible d s N n (normalize d n (unpack (retain univ p s))) := by
  let q := retain univ p s
  let u := normalize d n (unpack q)
  have hn (i) : 0 ≤ q i := (retain_bounds univ hp.1.1 s i).1
  have ho : Antitone q := retain_antitone univ hp.1.1 hp.2.1 s
  have hm : (∑ i, q i) = s := by
    rw [sum_retain _ hp.1.1 hp.2.1, hp.2.2.1,max_eq_right hs.le,min_eq_right hs1]
  have hu := unpack_order hn ho
  have hpos : 0 < ∑ i ∈ range n, ∑ j, unpack q i j := by
    rw [unpack_sum q (fun x => x),hm]
    exact hs
  have hr := rootMass_pos d hu.1 hpos
  have ht := zero_lt_one.trans hd
  have he (i : Cell n B) : view u i = q i ^ (1/d) / rootMass d n (unpack q) := by
    change (view (unpack q) i)^(1/d) / _ = _
    rw [view_unpack]
  have hpow (i : Cell n B) : view u i ^ d = q i / rootMass d n (unpack q) ^ d := by
    rw [he,Real.div_rpow (Real.rpow_nonneg (hn i) _) hr.le,
      one_div,Real.rpow_inv_rpow (hn i) ht.ne']
  have hnrm := normalized_order hd hu hpos
  refine ⟨hnrm.1,hnrm.2,?_,?_⟩
  · intro i hi
    have hzero := le_antisymm ((retain_bounds univ hp.1.1 s i).2.trans_eq
      (hp.2.2.2 i hi)) (hn i)
    rw [he,show q i = 0 from hzero,Real.zero_rpow (by positivity : (1:ℝ)/d ≠ 0),zero_div]
  · intro i j z hij hj
    have hj' : 0 < q j := by
      by_contra! h'
      rw [he,le_antisymm h' (hn j),Real.zero_rpow (by positivity : (1:ℝ)/d ≠ 0),zero_div] at hj
      exact lt_irrefl _ hj
    have hi := before_last hp hij hj'
    have he' := discard_bound h hs hs1 hp hi (hj'.trans_le (ho hij.le))
    have hz : q z ≤ s :=
      (single_le_sum (f := q) (fun i _ => hn i) (mem_univ z)).trans_eq hm
    rw [hpow,hpow,← mul_div_assoc,← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg hr.le _)
    calc
      (1-s) * q z ≤ (N*q i)*s := mul_le_mul he' hz (hn z) ((sub_nonneg.mpr hs1).trans he')
      _ = _ := by ring

theorem maximizing_profiles (hB : 0 < B) (hd : 1 < d) (hs : 0 < s) (hs1 : s ≤ 1) :
    ∃ u : ℕ → ℕ → Fin B → ℝ,
      (∀ N, Ordered (N+2) (u N) ∧ (∑ i ∈ range (N+2), ∑ j, u N i j) = 1) ∧
      ∀ N, 0 < N → Feasible d s N (N+2) (u N) ∧
        score d (N+2) (u N) = optimum B d s N := by
  have get (N : ℕ) : ∃ u : ℕ → Fin B → ℝ,
      (Ordered (N+2) u ∧ (∑ i ∈ range (N+2), ∑ j, u i j) = 1) ∧
      (0 < N → Feasible d s N (N+2) u ∧ score d (N+2) u = optimum B d s N) := by
    by_cases hN : 0 < N
    · obtain ⟨p,hp,e⟩ := (optimum_attained hB hd hs hs1 hN).1
      have hf := profile_of_source (fits hB) hd hs hs1 hp
      exact ⟨_,⟨hf.1,hf.2.1⟩,fun _ => ⟨hf,(ratio_unpacked hd hs hs1 hp).symm.trans e⟩⟩
    · obtain ⟨p,hp⟩ := source_exists hB (show 0 < N+2 by omega) (by decide : 0 < 1)
      have hf := profile_of_source (show 1 ≤ (N+2)*B from Nat.mul_pos (Nat.succ_pos _) hB)
        hd hs hs1 hp
      exact ⟨_,⟨hf.1,hf.2.1⟩,fun h => (hN h).elim⟩
  choose u hu using get
  exact ⟨u,fun N => (hu N).1,fun N => (hu N).2⟩

end EntropyGrouping.FiniteCap
