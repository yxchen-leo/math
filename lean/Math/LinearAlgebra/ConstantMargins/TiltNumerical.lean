module

public import Math.LinearAlgebra.ConstantMargins.TiltOne
public import Math.LinearAlgebra.ConstantMargins.CoverLimit

/-!
# Evaluations on nonnegative matrices

The support condition now concerns X itself. Monomials of a nonzero
value can use only entries in that support. The equality test and
the limit cover matrices without a supported permutation as well.
-/

@[expose] public section
noncomputable section
namespace Margin.Tilt
open Finset Real
set_option autoImplicit false

open Cross
variable {k m n : ℕ} {B : Table k} {A : Box k m}


open Filter Topology
variable {X : Fin k → Fin k → ℝ}

def thinExceptOne (X : Fin k → Fin k → ℝ) : Prop :=
  ∃ r, ∀ i, i ≠ r → (univ.filter fun j => X i j ≠ 0).card ≤ 2

theorem support_mono (hs : thinExceptOne X) (h : monomial X B ≠ 0) :
    narrow B := by
  obtain ⟨r,hr⟩ := hs
  refine ⟨r,fun i hi => le_trans (card_le_card ?_) (hr i hi)⟩
  intro j hj
  exact mem_filter.mpr ⟨mem_univ _,mono_ne.mp h i j (mem_filter.mp hj).2⟩

theorem numerical {l : ℕ} (hm : 0 < m) (hl : 0 < l) (hx : ∀ i j, 0 ≤ X i j)
    (hs : thinExceptOne X) :
    evaluate (m+l) X ≤ evaluate m X * evaluate l X ∧
    (evaluate (m+l) X = evaluate m X * evaluate l X ↔
      ∀ p q, supports X p → supports X q → p = q) :=
  evaluated_sharp hm hl hx
    (fun _ hb h => one_coefficient hm (by omega) hb (support_mono hs h))

theorem limit {L : ℕ} (hL : 0 < L) (hx : ∀ i j, 0 ≤ X i j) (hs : thinExceptOne X) :
    Tendsto (degreeRoot X) atTop (𝓝 (sInf (degreeRoot X '' Set.Ici L))) :=
  from_coefficients hL hx (fun _ _ hi hj _ hb h =>
    (one_exception (hL.trans_le hi) (by omega) hb (support_mono hs h)).1)

end Margin.Tilt
