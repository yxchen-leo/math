module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.InformationTheory.SmoothGrouping.GroupingBound

@[expose] public section
noncomputable section
open Finset
namespace EntropyGrouping

variable {B n : ℕ} {d : ℝ}

/-- Adjacent rows need only be separated. The order inside each block
will be used to identify the first and second coordinates. -/
def Ordered (n : ℕ) (u : ℕ → Fin B → ℝ) : Prop :=
  (∀ i j, 0 ≤ u i j) ∧ (∀ i, Antitone (u i)) ∧
    ∀ i < n, ∀ j l, u (i+1) l ≤ u i j

def second (hB : 0 < B) (u : ℕ → Fin B → ℝ) : ℝ :=
  if h : 1 < B then u 0 ⟨1,h⟩ else u 1 ⟨0,hB⟩

theorem norm_power {f : Fin B → ℝ} (hd : 1 < d) (hf : ∀ j, 0 ≤ f j) :
    blockNorm d f ^ d = ∑ j, f j ^ d := by
  have h : 0 ≤ ∑ j, f j ^ d := sum_nonneg fun j _ => Real.rpow_nonneg (hf j) _
  unfold blockNorm
  rw [one_div, Real.rpow_inv_rpow h (by linarith)]

theorem entry_le_norm {f : Fin B → ℝ} (hd : 1 < d) (hf : ∀ j, 0 ≤ f j) (j : Fin B) :
    f j ≤ blockNorm d f := by
  have hd0 : 0 < d := by linarith
  apply (Real.rpow_le_rpow_iff (hf j) (norm_nonneg hf) hd0).mp
  rw [norm_power hd hf]
  exact single_le_sum (f := fun i => f i ^ d)
    (fun i _ => Real.rpow_nonneg (hf i) _) (mem_univ j)

theorem mass_le_norm {f : Fin B → ℝ} (hB : 0 < B) (hd : 1 < d)
    (hf : ∀ j, 0 ≤ f j) :
    factor B d * (∑ j, f j) ≤ blockNorm d f := by
  have hb : 0 < (B:ℝ) := by exact_mod_cast hB
  have hw : ∑ _j : Fin B, (B:ℝ)⁻¹ = 1 := by
    simp [hb.ne']
  have H := Real.arith_mean_le_rpow_mean univ (fun _ => (B:ℝ)⁻¹) f
    (fun _ _ => by positivity) hw (fun j _ => hf j) hd.le
  have hs : 0 ≤ ∑ j, f j ^ d := sum_nonneg fun j _ => Real.rpow_nonneg (hf j) _
  rw [← mul_sum, ← mul_sum, Real.mul_rpow (by positivity) hs,Real.inv_rpow hb.le] at H
  have hpos : 0 < (B:ℝ)^(1/d) := by positivity
  have H' := mul_le_mul_of_nonneg_left H hpos.le
  rw [← mul_assoc, mul_inv_cancel_left₀ hpos.ne'] at H'
  simpa only [factor,div_eq_mul_inv,blockNorm,one_div] using H'

lemma order_separates (hB : 0 < B) {u : ℕ → Fin B → ℝ} (hu : Ordered n u) :
    ∀ i < n, ∃ m : ℝ, 0 ≤ m ∧ (∀ j, m ≤ u i j) ∧ ∀ j, u (i+1) j ≤ m := by
  intro i hi
  let z : Fin B := ⟨0,hB⟩
  exact ⟨u (i+1) z,hu.1 _ _,fun j => hu.2.2 i hi j z,fun j =>
    hu.2.1 (i+1) (show z ≤ j from Fin.mk_le_mk.mpr (Nat.zero_le _))⟩

lemma order_drop {u : ℕ → Fin B → ℝ} (hu : Ordered (n+1) u) :
    Ordered n (fun i => u (i+1)) := by
  exact ⟨fun i j => hu.1 _ _,fun i => hu.2.1 _,fun i hi =>
    hu.2.2 _ (Nat.succ_lt_succ hi)⟩

/-- The largest entry outside the first position bounds all tail powers. -/
theorem order_second (hB : 0 < B) {u : ℕ → Fin B → ℝ} (hu : Ordered (n+2) u)
    (hd : 1 < d) :
    0 ≤ second hB u ∧ second hB u ≤ u 0 ⟨0,hB⟩ ∧
    (∀ j : Fin B, j ≠ ⟨0,hB⟩ → u 0 j ≤ second hB u) ∧
    (∀ i < n+1, ∀ j, u (i+1) j ≤ second hB u) ∧
    second hB u ≤ (∑ j, u 0 j) - u 0 ⟨0,hB⟩ + blockNorm d (u 1) := by
  let z : Fin B := ⟨0,hB⟩
  have nz (i) (j : Fin B) : u i j ≤ u i z := hu.2.1 i
    (show z ≤ j from Fin.mk_le_mk.mpr (Nat.zero_le _))
  have tail (i : ℕ) (hi : i < n+1) (j : Fin B) : u (i+1) j ≤ u 1 z := by
    induction i generalizing j with
    | zero => exact nz 1 j
    | succ i ih => exact (hu.2.2 _ (by omega) z j).trans (ih (by omega) z)
  have hsum := sum_erase_add univ (u 0) (mem_univ z)
  unfold second
  split
  · rename_i h
    let l : Fin B := ⟨1,h⟩
    have ne : l ≠ z := by simp [l,z]
    have bound := single_le_sum (f := u 0) (fun j _ => hu.1 0 j)
      (show l ∈ univ.erase z from mem_erase.mpr ⟨ne,mem_univ _⟩)
    refine ⟨hu.1 _ _,nz 0 l,?_,fun i hi j =>
      (tail i hi j).trans (hu.2.2 0 (by omega) l z),?_⟩
    · intro j hj
      exact hu.2.1 _ (show l ≤ j from Fin.mk_le_mk.mpr
        (Nat.one_le_iff_ne_zero.mpr (fun hh => hj (Fin.ext hh))))
    · change u 0 l ≤ _ - u 0 z + _
      linarith only [bound,hsum,norm_nonneg (d:=d) (hu.1 1)]
  · rename_i h
    refine ⟨hu.1 _ _,hu.2.2 0 (by omega) z z,?_,tail,?_⟩
    · intro j hj
      exact False.elim (hj (Fin.ext (by change j.val = 0; omega)))
    · have hx := single_le_sum (f := u 0) (fun j _ => hu.1 0 j) (mem_univ z)
      change u 1 z ≤ _ - u 0 z + _
      linarith only [hx,entry_le_norm hd (hu.1 1) z]

theorem power_upper {x v : ℝ} (hd : 1 < d) (hv : 0 ≤ v) (hvx : v ≤ x) :
    v ^ d ≤ x^(d-1)*v := by
  have h := mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow hv hvx (show 0 ≤ d-1 by linarith)) hv
  rwa [← Real.rpow_add_one' hv (by linarith : d-1+1 ≠ 0), sub_add_cancel] at h

end EntropyGrouping
