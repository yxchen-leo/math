module

public import Math.InformationTheory.SmoothGrouping.CapPowers

/-!
# The two tail estimates

At zero error only the source size matters. At positive error the
discarded mass forces a lower bound on every letter before the cut.
One partial letter may be smaller and is charged to the second entry.
-/

@[expose] public section
noncomputable section
open Finset Filter Topology
namespace EntropyGrouping.FiniteCap

variable {B n N : ℕ} {s d a x y : ℝ}


def last (hB : 0 < B) (u : ℕ → Fin B → ℝ) := u 0 ⟨B-1, by omega⟩
def lead (hB : 0 < B) (u : ℕ → Fin B → ℝ) := u 0 ⟨0,hB⟩
def rest (u : ℕ → Fin B → ℝ) (i : Cell n B) : ℝ :=
  if (ofLex i).1.val = 0 then 0 else view u i
def tailMass (n : ℕ) (u : ℕ → Fin B → ℝ) := ∑ i : Cell n B, rest u i
def tailEnergy (d : ℝ) (n : ℕ) (u : ℕ → Fin B → ℝ) := ∑ i : Cell n B, rest u i ^ d

variable {u : ℕ → Fin B → ℝ}

theorem rest_sum (n : ℕ) (u : ℕ → Fin B → ℝ) (g : ℝ → ℝ) (h : g 0 = 0) :
    (∑ i : Cell (n+1) B, g (rest u i)) + ∑ j, g (u 0 j) =
      ∑ i ∈ range (n+1), ∑ j, g (u i j) := by
  let r (i : ℕ) (j : Fin B) := if i = 0 then (0:ℝ) else u i j
  change (∑ i : Cell (n+1) B, g (view r i)) + _ = _
  rw [view_sum, sum_range_succ', sum_range_succ' (fun i => ∑ j, g (u i j))]
  simp [r,h]

theorem tail_mass_eq (hm : (∑ i ∈ range (n+1), ∑ j, u i j) = 1) :
    tailMass (n+1) u = 1 - ∑ j, u 0 j :=
  eq_sub_of_add_eq ((rest_sum n u id rfl).trans hm)

theorem score_split (hd : 1 < d) (hu : Ordered (n+1) u) :
    score d (n+1) u = grouped d (n+1) u ^ d - blockNorm d (u 0) ^ d -
      tailEnergy d (n+1) u := by
  have e := rest_sum n u (fun z => z ^ d) (Real.zero_rpow (zero_lt_one.trans hd).ne')
  unfold score energy tailEnergy
  rw [← e,norm_power hd (hu.1 0)]
  ring

theorem rest_bounds (hB : 0 < B) (hu : Ordered (n+2) u) (i : Cell (n+2) B) :
    0 ≤ rest u i ∧ rest u i ≤ last hB u := by
  have row (r : ℕ) (hr : r < n+1) (j : Fin B) : u (r+1) j ≤ last hB u := by
    induction r with
    | zero => exact hu.2.2 0 (by omega) _ _
    | succ k ih => exact (hu.2.2 (k+1) (by omega) _ j).trans (ih (by omega))
  unfold rest
  split
  · exact ⟨le_rfl,hu.1 _ _⟩
  · refine ⟨hu.1 _ _,?_⟩
    unfold view
    have e : (ofLex i).1.val = ((ofLex i).1.val - 1) + 1 := by omega
    rw [e]
    exact row _ (by omega) _

theorem prefix_rest {i : Cell n B} (hf : Feasible d s N n u)
    (hi : N ≤ position i) : rest u i = 0 := by
  simp only [rest,hf.2.2.1 i hi,ite_self]

theorem finite_zero (hB : 0 < B) (hd : 1 < d) (hN : 0 < N)
    (hf : Feasible d s N (N+2) u) :
    let T := tailMass (N+2) u
    T / N ≤ last hB u ∧ T * (T/N)^(d-1) ≤ tailEnergy d (N+2) u := by
  intro T
  have hNr : 0 < (N:ℝ) := by exact_mod_cast hN
  have ht : 0 ≤ T := sum_nonneg fun i _ => (rest_bounds hB hf.1 i).1
  constructor
  · rw [div_le_iff₀ hNr,mul_comm,← prefix_const (fits hB)]
    refine sum_le_sum ?_
    intro i _
    split
    · exact (rest_bounds hB hf.1 i).2
    · exact (prefix_rest hf (by omega)).le
  · let t := T / N
    have ht' : 0 ≤ t := div_nonneg ht hNr.le
    have h (i : Cell (N+2) B) :
        d * t^(d-1) * rest u i ≤ rest u i ^ d +
          (if position i < N then (d-1)*t^d else 0) := by
      split
      · have hs := tangent hd ht' (rest_bounds hB hf.1 i).1
        have hm := congrArg (d * ·) (power_mul hd ht')
        linarith only [hs,hm]
      · rw [prefix_rest hf (by omega),Real.zero_rpow (zero_lt_one.trans hd).ne']
        simp
    have sm := sum_le_sum (s := univ) fun i _ => h i
    rw [← mul_sum,sum_add_distrib,prefix_const (fits hB)] at sm
    change d*t^(d-1)*T ≤ tailEnergy d (N+2) u + (N:ℝ)*((d-1)*t^d) at sm
    have hl : (N:ℝ)*t^d = T*t^(d-1) := by
      rw [← power_mul hd ht',mul_left_comm,show (N:ℝ)*t = T from
        mul_div_cancel₀ T hNr.ne',mul_comm]
    change T*t^(d-1) ≤ _
    linarith only [sm,hl,congrArg (d * ·) hl]

theorem first_block_bound (hB : 0 < B) (hd : 1 < d)
    (hN : 0 < N) (hs : 0 < s) (hs1 : s ≤ 1) (hf : Feasible d s N (N+2) u)
    {i j : Cell (N+2) B} (hij : i < j) (hj : 0 < view u j) :
    lead hB u * ((1-s)/(s*N))^(1/d) ≤ view u i := by
  let z : Cell (N+2) B := toLex (⟨0,by omega⟩,⟨0,hB⟩)
  have h := hf.2.2.2 _ _ z hij hj
  have hd' := zero_lt_one.trans hd
  have hNr : 0 < (N:ℝ) := by exact_mod_cast hN
  have hw := div_nonneg (sub_nonneg.mpr hs1) (mul_pos hs hNr).le
  have hu : 0 ≤ lead hB u := hf.1.1 _ _
  apply (Real.rpow_le_rpow_iff (mul_nonneg hu (Real.rpow_nonneg hw _))
    (show 0 ≤ view u i from hf.1.1 _ _) hd').mp
  rw [Real.mul_rpow hu (Real.rpow_nonneg hw _),one_div,Real.rpow_inv_rpow hw hd'.ne',
    ← mul_div_assoc,div_le_iff₀ (mul_pos hs hNr)]
  change (1-s)*lead hB u^d ≤ _ at h
  linarith only [h]

theorem last_le_second (hB : 1 < B) (hu : Ordered n u) :
    last (Nat.zero_lt_of_lt hB) u ≤ second (Nat.zero_lt_of_lt hB) u := by
  rw [second, dite_eq_left hB]
  exact hu.2.1 _ (Fin.mk_le_mk.mpr (by omega))

theorem finite_positive (hB : 1 < B) (hd : 1 < d)
    (hN : 0 < N) (hs : 0 < s) (hs1 : s ≤ 1) (hf : Feasible d s N (N+2) u)
    (ht : 0 < tailMass (N+2) u) :
    let hb := Nat.zero_lt_of_lt hB
    let t := lead hb u * ((1-s)/(s*N))^(1/d)
    t ≤ last hb u ∧
      (tailMass (N+2) u - second hb u) * t^(d-1) ≤ tailEnergy d (N+2) u := by
  intro hb t
  have hr := rest_bounds hb hf.1
  have ht' : 0 ≤ t := mul_nonneg (hf.1.1 _ _)
    (Real.rpow_nonneg (div_nonneg (sub_nonneg.mpr hs1) (by positivity)) _)
  let S := univ.filter fun i : Cell (N+2) B => 0 < rest u i
  obtain ⟨z,hz⟩ : ∃ i : Cell (N+2) B, 0 < rest u i := by
    by_contra! h'
    exact ht.not_ge (sum_nonpos fun i _ => h' i)
  have ne : S.Nonempty := ⟨z,mem_filter.mpr ⟨mem_univ _,hz⟩⟩
  let j := S.max' ne
  have hj : 0 < rest u j := (mem_filter.mp (S.max'_mem ne)).2
  have hnot (i : Cell (N+2) B) (hi : 0 < rest u i) : (ofLex i).1.val ≠ 0 := by
    intro h
    simp [rest,h] at hi
  have hjv : 0 < view u j := by simpa only [rest,ite_eq_right (hnot j hj)] using hj
  have low (i : Cell (N+2) B) (h : i < j) : t ≤ view u i :=
    first_block_bound hb hd hN hs hs1 hf h hjv
  let m : Cell (N+2) B := toLex (⟨0,by omega⟩,⟨B-1,by omega⟩)
  have hjm : m < j := Prod.Lex.lt_iff.mpr
    (Or.inl (Fin.lt_def.mpr (Nat.pos_of_ne_zero (hnot j hj))))
  refine ⟨low m hjm,?_⟩
  have l (i : Cell (N+2) B) (hi : i ∈ univ.erase j) :
      t^(d-1)*rest u i ≤ rest u i ^ d := by
    have hn := (hr i).1
    rw [← power_mul hd hn]
    rcases hn.eq_or_lt with h | h
    · rw [← h,mul_zero,mul_zero]
    have hm : i ≤ j := le_max' _ i (mem_filter.mpr ⟨mem_univ _,h⟩)
    have hle : t ≤ rest u i := by
      rw [rest,ite_eq_right (hnot i h)]
      exact low i (lt_of_le_of_ne hm (mem_erase.mp hi).1)
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ht' hle (sub_nonneg.mpr hd.le)) hn
  have hh := sum_le_sum l
  rw [← mul_sum,sum_erase_eq_sub (mem_univ j)] at hh
  rw [mul_comm]
  have hsj := (hr j).2.trans (last_le_second hB hf.1)
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_left hsj (tailMass (N+2) u))
    (Real.rpow_nonneg ht' _)).trans (hh.trans
      (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun i _ _ =>
        Real.rpow_nonneg (hr i).1 _))

end EntropyGrouping.FiniteCap
