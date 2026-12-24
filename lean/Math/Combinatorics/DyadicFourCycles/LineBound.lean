module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Combinatorics.DyadicFourCycles.LinePath
public import Mathlib.Data.Nat.Find
public import Mathlib.Order.Bounds.Basic

/-!
# Choosing the optimal number of levels
-/

@[expose] public section
noncomputable section
open scoped CycleComparison.Numerals

open Finset

namespace CycleComparison.Line

/-- The value for a grid of mesh 1/l in the paper. -/
def value (m r l : ℕ) : ℝ :=
  (m:ℝ) - ((m:ℝ) + r * (↑(l^2/2 : ℕ) : ℝ)) / l

/-- Allowed meshes, written without a ceiling. -/
def allowed (m r l : ℕ) : Prop := 1 ≤ l ∧ r*(l-1) < m

/-- The optimal odd mesh is determined by the first change of slope. -/
def crossing (m r k : ℕ) : Prop := 2*r*k^2 < m ∧ m ≤ 2*r*(k+1)^2

theorem find_crossing {m r : ℕ} (hm : 0 < m) (hr : 0 < r) : ∃ k, crossing m r k := by
  have h : ∃ i : ℕ, m ≤ 2*r*(i+1)^2 := by
    exact ⟨m,by nlinarith [Nat.mul_le_mul_right ((m+1)^2) (show 1 ≤ 2*r by omega)]⟩
  refine ⟨Nat.find h,?_,Nat.find_spec h⟩
  cases e : Nat.find h with
  | zero => simpa
  | succ k =>
    have hi := Nat.find_min h (show k < Nat.find h by omega)
    exact lt_of_not_ge hi

theorem crossing.allowed_odd {m r k : ℕ} (h : crossing m r k) :
    allowed m r (2*k+1) := by
  refine ⟨by omega,?_⟩
  rw [Nat.add_sub_cancel]
  have hk : k ≤ k^2 := by nlinarith
  nlinarith [Nat.mul_le_mul_left (2*r) hk,h.1]

private def slope (m r i : ℕ) (c : ℝ) : ℝ :=
  (m:ℝ) - 2*r*(i:ℝ) - (m-2*r*(i:ℝ)^2)*c

private theorem grid {m r k : ℕ} :
    value m r (2*k+1) =
      (m:ℝ) - (m+r*(2*k*((k:ℝ)+1))) / (2*k+1) := by
  have h : (2*k+1)^2/2 = 2*k*(k+1) := by
    rw [show (2*k+1)^2 = 2*(2*k*(k+1))+1 by ring]
    omega
  unfold value
  rw [h]
  push_cast
  rfl

private theorem two_slopes {m r k : ℕ} :
    slope m r k (1 / (2*k+1)) = value m r (2*k+1) ∧
    slope m r (k+1) (1 / (2*k+1)) = value m r (2*k+1) := by
  rw [grid]
  unfold slope
  push_cast
  constructor <;> field_simp <;> ring

private theorem envelope {m r k : ℕ} {c z : ℝ} (h : crossing m r k)
    (hs : ∀ i, z ≤ slope m r i c) : z ≤ value m r (2*k+1) := by
  rcases le_total (1/(2*(k:ℝ)+1)) c with hi|hi
  · rw [← (two_slopes (m := m) (r := r) (k := k)).1]
    have hp : 2*(r:ℝ)*(k:ℝ)^2 ≤ m := by exact_mod_cast h.1.le
    exact (hs k).trans (sub_le_sub_left
      (mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr hp)) _)
  · rw [← (two_slopes (m := m) (r := r) (k := k)).2]
    have hp : (m:ℝ) ≤ 2*(r:ℝ)*(↑(k+1:ℕ):ℝ)^2 := by exact_mod_cast h.2
    exact (hs (k+1)).trans (sub_le_sub_left
      (mul_le_mul_of_nonpos_left hi (sub_nonpos.mpr hp)) _)

/-- Upper bound for the actual placement, including nondiscrete coordinates. -/
theorem line_le {m r k : ℕ} {x : ℕ → ℝ} {c : ℝ} (h : crossing m r k)
    (hp : OnLine m r x c) : distanceSum m x - m*c ≤ value m r (2*k+1) :=
  envelope h (fun i => cost_line hp i)

/-- The odd mesh is optimal even if one drops the upper cutoff on l. -/
theorem grid_le {m r k l : ℕ} (h : crossing m r k) (hl : 0 < l) :
    value m r l ≤ value m r (2*k+1) := by
  apply envelope (c := 1/(l:ℝ)) h
  intro i
  have h0 : 2*(2*i*l) ≤ l^2 + 2*(2*i^2) := by
    nlinarith [sq_nonneg ((l:ℤ)-2*i)]
  have ht : 2*i*l ≤ l^2/2 + 2*i^2 := by omega
  have hc : 2*(i:ℝ)*l ≤ (↑(l^2/2 : ℕ):ℝ) + 2*(i:ℝ)^2 := by exact_mod_cast ht
  unfold value slope
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α := ℝ) r)]


end CycleComparison.Line
end
