module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Geometry.RecordTriangles.GridSpec
public import Mathlib.Data.Nat.Nth
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic.NormNum

@[expose] public section
/-!
Every positive record rank occurs. The base from (0,0) to (2,0) with
third vertex (j+1,n) gives n distinct signatures for n at least two.
OEIS uses one-based ranks. The Lean sequence starts at index zero.
-/

namespace LatticeTriangles
open OMA.S_oeis_a372916
set_option autoImplicit false

variable {n : ℕ}

def origin (n : ℕ) : GridPoint n := (0, 0)

def endpoint (hn : 2 ≤ n) : GridPoint n := (⟨2, Nat.lt_succ_of_le hn⟩, 0)

def apex (j : Fin n) : GridPoint n := (j.succ, Fin.last n)

def family (hn : 2 ≤ n) (j : Fin n) : List ℕ :=
  triangleSignature (origin n) (endpoint hn) (apex j)

theorem determinant (hn : 2 ≤ n) (j : Fin n) :
    twiceArea (origin n) (endpoint hn) (apex j) = 2*n := by
  simp [origin, endpoint, apex, twiceArea, Int.natAbs_mul]

theorem family_sum (hn : 2 ≤ n) (j : Fin n) :
    ((family hn j).sum : ℤ) = 6 + 2 * (n:ℤ)^2 + 2 * (j.val:ℤ)^2 := by
  rw [family, triangleSignature, (List.mergeSort_perm _ _).sum_eq]
  simp only [origin, endpoint, apex, squaredLength, Fin.val_zero, Fin.val_succ, Fin.val_last,
    List.sum_cons, List.sum_nil, Nat.cast_add, Nat.cast_pow, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat, Int.natAbs_sq]
  ring

/-- The n choices of apex give distinct triangles up to congruence. -/
theorem count_lower (hn : 2 ≤ n) : n ≤ triangleCount n := by
  have hi : Function.Injective (family hn) := by
    intro i j he
    have hsq := (family_sum hn i).symm.trans ((congrArg
      (fun t : List ℕ => (t.sum : ℤ)) he).trans (family_sum hn j))
    have hval : (i.val : ℤ)^2 = (j.val : ℤ)^2 := by omega
    exact Fin.ext ((Nat.pow_left_inj (n := 2) (Nat.succ_ne_zero 1)).mp (by exact_mod_cast hval))
  refine le_trans (le_of_eq (Finset.card_fin n).symm) (Finset.card_le_card_of_injOn (family hn) ?_ hi.injOn)
  exact fun j _ => Finset.mem_image.mpr ⟨(origin n, endpoint hn, apex j),
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_of_lt_of_le (Nat.succ_pos 1) hn,
      determinant hn j⟩, rfl⟩

/-- The first value above the maximum on a finite prefix is a later record. -/
theorem records_infinite : (Set.ofPred IsRecord).Infinite := by
  refine Set.infinite_of_forall_exists_gt (fun a => ?_)
  classical
  let c := (Finset.range (a+1)).sup triangleCount
  have h : ∃ n, c < triangleCount n :=
    ⟨c + 2, lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos 1))
      (count_lower (Nat.le_add_left _ _))⟩
  exact ⟨Nat.find h, fun _ hj => lt_of_le_of_lt (le_of_not_gt (Nat.find_min h hj)) (Nat.find_spec h),
    lt_of_not_ge fun hle => not_le_of_gt (Nat.find_spec h)
      (Finset.le_sup (f := triangleCount) (Finset.mem_range.mpr (Nat.lt_succ_of_le hle)))⟩

open scoped Classical

theorem nth_strictMono : StrictMono (Nat.nth IsRecord) :=
  Nat.nth_strictMono records_infinite

theorem nth_record (j : ℕ) : IsRecord (Nat.nth IsRecord j) :=
  Nat.nth_mem_of_infinite records_infinite j

theorem prior_eq_count (n : ℕ) : priorRecordCount n = Nat.count IsRecord n :=
  (Nat.count_eq_card_filter_range _ _).symm

theorem nth_rank (j : ℕ) : priorRecordCount (Nat.nth IsRecord j) = j :=
  (prior_eq_count _).trans (Nat.count_nth_of_infinite records_infinite _)

theorem nth_inverse {n : ℕ} (h : IsRecord n) :
    Nat.nth IsRecord (priorRecordCount n) = n :=
  (congrArg (Nat.nth IsRecord) (prior_eq_count n)).trans (Nat.nth_count h)

theorem coprime_six (n : ℕ) : n.Coprime 6 ↔ ¬ 2 ∣ n ∧ ¬ 3 ∣ n :=
  (Nat.coprime_mul_iff_right (m := 2) (n := 3)).trans
    (and_congr (Nat.coprime_comm.trans Nat.prime_two.coprime_iff_not_dvd)
      (Nat.coprime_comm.trans Nat.prime_three.coprime_iff_not_dvd))

/-- Infinitude upgrades the catalogue's assertions about prior records
to a statement about the sequence indexed from the first position. -/
theorem indexed_iff : RecordConjectures ↔
    Nat.nth IsRecord 4 = 5 ∧
    (∀ j, (Nat.nth IsRecord j).Coprime 6 ↔ j = 4) ∧
    (∀ j, 32 ≤ j → 6 ∣ Nat.nth IsRecord j) := by
  constructor
  · rintro ⟨h5, h4, h6, h32⟩
    have he : Nat.nth IsRecord 4 = 5 :=
      (congrArg (Nat.nth IsRecord) h4.symm).trans (nth_inverse h5)
    exact ⟨he, fun j => (coprime_six _).trans ((h6 _ (nth_record j)).trans
      ⟨fun h => nth_strictMono.injective (h.trans he.symm),
       fun h => (congrArg (Nat.nth IsRecord) h).trans he⟩),
      fun j h => h32 _ (nth_record j) (h.trans_eq (nth_rank j).symm)⟩
  rintro ⟨he, h6, h32⟩
  refine ⟨he ▸ nth_record 4,
    (congrArg priorRecordCount he.symm).trans (nth_rank 4), ?_,
    fun n hn h => nth_inverse hn ▸ h32 (priorRecordCount n) h⟩
  intro n hn
  rw [← coprime_six, ← nth_inverse hn, h6, ← he,
    nth_strictMono.injective.eq_iff]

end LatticeTriangles
