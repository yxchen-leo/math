module

public import Math.InformationTheory.SmoothGrouping.LossTerms

/-!
# A finite alphabet before smoothing

A block has B positions. We use N + 2 blocks even for a single letter.
Only the first N positions may carry mass. This keeps padding distinct
from positions in which discarded probability can be stored.
-/

@[expose] public section
noncomputable section
open Finset Filter Topology
namespace EntropyGrouping.FiniteCap

variable {B n N : ℕ} {s d a x y : ℝ}

/-- Zero-based index in the full alphabet, in row-major order. -/
def position (i : Cell n B) : ℕ := B * (ofLex i).1.val + (ofLex i).2.val

theorem position_strict : StrictMono (position (n := n) (B := B)) := by
  intro i j h
  rcases Prod.Lex.lt_iff.mp h with hi | ⟨hij,hj⟩
  · have he := Nat.mul_le_mul_left B (show (ofLex i).1.val + 1 ≤ (ofLex j).1.val from hi)
    rw [Nat.mul_add, Nat.mul_one] at he
    unfold position
    omega
  · unfold position
    rw [hij]
    exact Nat.add_lt_add_left (Fin.lt_def.mp hj) _

theorem position_sum (f : ℕ → ℝ) :
    ∑ i : Cell n B, f (position i) = ∑ j ∈ range (n*B), f j := by
  rw [← Fin.sum_univ_eq_sum_range]
  refine Fintype.sum_equiv ((toLex : Fin n × Fin B ≃ Cell n B).symm.trans
    finProdFinEquiv) _ _ ?_
  intro i
  simp [position,finProdFinEquiv_apply_val,add_comm]

theorem prefix_sum (h : N ≤ n * B) (f : ℕ → ℝ) :
    (∑ i : Cell n B, if position i < N then f (position i) else 0) =
      ∑ j ∈ range N, f j := by
  rw [position_sum (fun j => if j < N then f j else 0), ← sum_filter]
  have eq : (range (n*B)).filter (· < N) = range N := by
    ext i
    simp only [mem_filter,mem_range]
    omega
  rw [eq]

theorem prefix_const (h : N ≤ n * B) (a : ℝ) :
    (∑ i : Cell n B, if position i < N then a else 0) = N*a := by
  simpa using prefix_sum h (fun _ => a)

theorem fits (hB : 0 < B) : N ≤ (N+2)*B :=
  (Nat.le_add_right N 2).trans (Nat.le_mul_of_pos_right _ hB)

/-- Probabilities on at most N letters. The two extra rows are all zero
and are only used to put all stability statements in the same format. -/
def sources (n B N : ℕ) : Set (Cell n B → ℝ) :=
  {p | p ∈ Set.Icc 0 1 ∧ Antitone p ∧ (∑ i, p i) = 1 ∧
      ∀ i, N ≤ position i → p i = 0}

def ratio (d s : ℝ) (p : Cell n B → ℝ) : ℝ :=
  (smooth d s (rows p) - s) / smooth d s p

/-- The cap is imposed on the source, not on its retained part. -/
def optimum (B : ℕ) (d s : ℝ) (N : ℕ) : ℝ :=
  sSup (ratio d s '' sources (N+2) B N)

theorem source_of_mass {p : Cell n B → ℝ} (hp : ∀ i, 0 ≤ p i) (ho : Antitone p)
    (hm : (∑ i, p i) = 1) (hz : ∀ i, N ≤ position i → p i = 0) :
    p ∈ sources n B N := by
  refine ⟨⟨hp,?_⟩,ho,hm,hz⟩
  intro i
  exact (single_le_sum (f := p) (fun x _ => hp x) (mem_univ i)).trans_eq hm

theorem source_exists (hB : 0 < B) (hn : 0 < n) (hN : 0 < N) :
    (sources n B N).Nonempty := by
  let p (i : Cell n B) : ℝ := if position i < 1 then 1 else 0
  refine ⟨p,source_of_mass (fun i => by unfold p; split <;> norm_num) ?_ ?_ ?_⟩
  · intro i j h
    have h' := position_strict.monotone h
    unfold p
    split <;> split <;> norm_num
    omega
  · simpa only [p, Nat.cast_one, one_mul] using prefix_const (show 1 ≤ n*B from Nat.mul_pos hn hB) 1
  · intro i hi
    exact ite_eq_right (by omega)

theorem compact_sources : IsCompact (sources n B N) := by
  have hz : IsClosed {p : Cell n B → ℝ | ∀ i, N ≤ position i → p i = 0} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply i) continuous_const
  exact isCompact_Icc.inter_right (isClosed_antitone.inter
    ((isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const).inter hz))

theorem smooth_continuous {ι : Type} [Fintype ι] [LinearOrder ι] (hd : 1 < d) (s : ℝ) :
    Continuous (fun p : ι → ℝ => smooth d s p) := by
  have hdr := zero_lt_one.trans hd
  unfold smooth
  refine Continuous.rpow_const (continuous_finsetSum _ fun i _ => ?_) (fun _ => Or.inr hdr.le)
  refine Continuous.rpow_const ?_ (fun _ => Or.inr (by positivity))
  unfold retain
  fun_prop

theorem smooth_pos {ι : Type} [Fintype ι] [LinearOrder ι] {p : ι → ℝ}
    (hp : ∀ i, 0 ≤ p i) (ho : Antitone p) (hm : (∑ i, p i) = 1)
    (hs : 0 < s) (hs1 : s ≤ 1) (d : ℝ) : 0 < smooth d s p := by
  have eq : (∑ i, retain univ p s i) = s := by
    rw [sum_retain _ hp ho, hm, max_eq_right hs.le, min_eq_right hs1]
  obtain ⟨i, hi⟩ : ∃ i, 0 < retain univ p s i := by
    by_contra! hh
    exact hs.not_ge (eq ▸ sum_nonpos fun i _ => hh i)
  exact Real.rpow_pos_of_pos ((Real.rpow_pos_of_pos hi (1/d)).trans_le (single_le_sum
    (f := fun j => retain univ p s j ^ (1/d))
    (fun j _ => Real.rpow_nonneg (retain_bounds univ hp s j).1 _) (mem_univ i))) _

theorem optimum_attained (hB : 0 < B) (hd : 1 < d)
    (hs : 0 < s) (hs1 : s ≤ 1) (hN : 0 < N) :
    IsGreatest (ratio d s '' sources (N+2) B N) (optimum B d s N) := by
  have hc : ContinuousOn (ratio d s) (sources (N+2) B N) := by
    have hr : Continuous (rows (n := N+2) (B := B)) := by unfold rows; fun_prop
    refine (((smooth_continuous hd s).comp hr).sub continuous_const).continuousOn.div
      (smooth_continuous hd s).continuousOn ?_
    intro p hp
    exact (smooth_pos hp.1.1 hp.2.1 hp.2.2.1 hs hs1 d).ne'
  obtain ⟨p,hp,maxp⟩ := compact_sources.exists_isMaxOn
    (source_exists hB (Nat.succ_pos _) hN) hc
  have hh : IsGreatest (ratio d s '' sources (N+2) B N) (ratio d s p) := by
    refine ⟨⟨p,hp,rfl⟩,?_⟩
    rintro _ ⟨q,hq,rfl⟩
    exact maxp hq
  unfold optimum
  rwa [hh.csSup_eq]

end EntropyGrouping.FiniteCap
