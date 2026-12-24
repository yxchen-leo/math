module

public import Math.LinearAlgebra.ConstantMargins.TiltOne

/-!
# The column version

Transposition transports every admissible split and preserves its
weight, including at a scaled permutation.
-/

@[expose] public section
noncomputable section
namespace Margin.Tilt
open Finset Cross
set_option autoImplicit false

variable {k m n : ℕ} {B : Table k} {A : Box k m}

def transpose {V : Type} (A : Fin k → Fin k → V) := fun i j => A j i

theorem transpose_split (h : A ∈ lowerMatrices m B) :
    transpose A ∈ lowerMatrices m (transpose B) := by
  classical
  obtain ⟨_,⟨h₁,h₂⟩,h₃⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨mem_univ _,⟨h₂,h₁⟩,fun i j => h₃ j i⟩

theorem transpose_total (B : Table k) (m n : ℕ) :
    total m n B = total m n (transpose B) := by
  unfold total
  refine sum_bij (fun A _ => transpose A) (fun _ h => transpose_split h) ?_ ?_ ?_
  · exact fun _ _ _ _ he => congrArg transpose he
  · exact fun A h => ⟨transpose A,transpose_split h,rfl⟩
  · intro A _
    unfold weight transpose
    exact prod_comm

theorem transpose_scaled (p : Equiv.Perm (Fin k)) (n : ℕ) :
    transpose (scaled p n) = scaled p.symm n := by
  funext i j
  simp only [transpose,scaled,Equiv.eq_symm_apply,eq_comm (a:=i)]

theorem one_column (hm : 0 < m) (hn : m < n) (hb : hasMargins n B)
    (hs : ∃ c, ∀ j, j ≠ c → (univ.filter fun i => 0 < B i j).card ≤ 2) :
    (n.choose m:ℚ)^(2*(k:ℤ)-(k:ℤ)^2) ≤ total m n B ∧
      (total m n B = (n.choose m:ℚ)^(2*(k:ℤ)-(k:ℤ)^2) ↔ ∃ p, B = scaled p n) := by
  have he : (∃ p, transpose B = scaled p n) ↔ ∃ p, B = scaled p n := by
    constructor
    · rintro ⟨p,h⟩
      exact ⟨p.symm,(congrArg transpose h).trans (transpose_scaled p n)⟩
    · rintro ⟨p,rfl⟩
      exact ⟨p.symm,transpose_scaled p n⟩
  rw [transpose_total,← he]
  exact one_exception hm hn ⟨hb.2,hb.1⟩ hs
end Margin.Tilt
