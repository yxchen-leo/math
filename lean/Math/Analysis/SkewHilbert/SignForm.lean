module

public import Math.Analysis.SkewHilbert.SignSound

/-! # The quadratic form and elimination of its final coordinate -/

@[expose] public section
noncomputable section
namespace HilbertEdge.FiniteSigns
open Matrix Complex
open scoped ComplexConjugate

variable {n D L : ℕ}

def form (D L : ℕ) (x y : Fin n → ℂ) := star x ⬝ᵥ (sectionH D L n *ᵥ y)

theorem form_conj (x y : Fin n → ℂ) :
    conj (form D L x y) = form D L y x := by
  have hH : (sectionH D L n)ᴴ = sectionH D L n := by
    ext i j
    exact hermitian j i
  unfold form
  rw [dotProduct_mulVec,← hH,← star_mulVec]
  change star (star (_ *ᵥ _) ⬝ᵥ _) = _
  rw [← Matrix.star_dotProduct]
  rw [hH]

theorem at_pivot {d e : ℂ} {x : Fin (n+1) → ℂ} (h : Pivot D L n x d e)
    (v : Fin (n+1) → ℂ) : form D L v x = conj (v (Fin.last n)) * e := by
  rw [form,h.2]
  simp [dotProduct,Pi.single_apply]

theorem form_sub (z w x : Fin n → ℂ) (c : ℂ) :
    form D L z (w-c • x) = form D L z w - c * form D L z x := by
  rw [form,mulVec_sub,mulVec_smul,dotProduct_sub,dotProduct_smul,smul_eq_mul]
  rfl

theorem shorter {y : Fin (n+1) → ℂ} (hy : y (Fin.last n) = 0) :
    form D L y y = form D L (fun i : Fin n => y i.castSucc)
      (fun i : Fin n => y i.castSucc) := by
  simp only [form,dotProduct,mulVec,Pi.star_apply]
  rw [Fin.sum_univ_castSucc,hy,star_zero,zero_mul,add_zero]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fin.sum_univ_castSucc,hy,mul_zero,add_zero]
  rfl

theorem completion {d e : ℤ} {x : Fin (n+1) → ℂ} (h : Pivot D L n x d e)
    (z : Fin (n+1) → ℂ) (hd : 0 < d) :
    let t := z (Fin.last n)
    let y := z - (t/(d:ℂ)) • x
    y (Fin.last n) = 0 ∧
      (form D L z z).re = (form D L y y).re + (e:ℝ)/d * normSq t := by
  intro t y
  have hd0 : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hy : y (Fin.last n) = 0 := by
    simp only [y,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,h.1,div_mul_cancel₀ _ hd0,t,sub_self]
  have he : form D L y y = form D L y z := by
    calc
      _ = form D L y z - t/(d:ℂ) * form D L y x := form_sub y z x _
      _ = _ := by rw [at_pivot h,hy,map_zero,zero_mul,mul_zero,sub_zero]
  have hq : form D L y y = form D L z y := by
    rw [← form_conj y y,he,form_conj]
  have eq : form D L z z = form D L y y + (e:ℂ)/d * normSq t := by
    rw [hq]
    change form D L z z = form D L z (z - (t/(d:ℂ)) • x) + _
    rw [form_sub,at_pivot h,Complex.normSq_eq_conj_mul_self]
    change _ = form D L z z - t/(d:ℂ)*(conj t * e) + _
    ring
  refine ⟨hy,?_⟩
  rw [eq,← ofReal_intCast,← ofReal_intCast,← ofReal_div,← ofReal_mul,add_re,ofReal_re]

def Positive (D L n : ℕ) := ∀ z : Fin n → ℂ, z ≠ 0 → 0 < (form D L z z).re

theorem positive_succ (old : Positive D L n) (hc : AtCorner D L n true) :
    Positive D L (n+1) := by
  obtain ⟨d,e,x,hd,he,h,_⟩ := hc
  change 0 < e at he
  intro z hz
  let t := z (Fin.last n)
  let y := z - (t/(d:ℂ)) • x
  let v := fun i : Fin n => y i.castSucc
  obtain ⟨hy,eq⟩ := completion h z hd
  change y (Fin.last n) = 0 at hy
  change (form D L z z).re = (form D L y y).re + (e:ℝ)/d * normSq t at eq
  rw [shorter hy] at eq
  change _ = (form D L v v).re + _ at eq
  rw [eq]
  have hp : 0 < (e:ℝ)/d := by positivity
  by_cases hv : v = 0
  · have ht : t ≠ 0 := by
      intro ht
      have hv0 : y = 0 := by
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · exact hy
        · exact congrFun hv j
      exact hz (by simpa [y,ht] using hv0)
    have heq : form D L v v = 0 := by simp [form,hv]
    rw [heq,zero_re,zero_add]
    exact mul_pos hp (normSq_pos.mpr ht)
  · exact add_pos_of_pos_of_nonneg (old v hv) (mul_nonneg hp.le (normSq_nonneg _))

theorem positive_form (h : Signs D L n true) : Positive D L (n+1) := by
  have hall (i : ℕ) (hi : i ≤ n) : AtCorner D L i true := by
    rcases lt_or_eq_of_le hi with hh|rfl
    · exact h.1 i hh
    · exact h.2
  suffices hh : ∀ k : ℕ, k ≤ n+1 → Positive D L k from hh _ le_rfl
  intro k
  induction k with
  | zero =>
    intro _ z hz
    exact (hz (Subsingleton.elim _ _)).elim
  | succ k ih =>
    intro hle
    exact positive_succ (ih (by omega)) (hall k (by omega))

theorem negative_witness (h : Signs D L n false) :
    ∃ z : Fin (n+1) → ℂ, (form D L z z).re < 0 := by
  obtain ⟨d,e,x,hd,he,hp,_⟩ := h.2
  change e < 0 at he
  refine ⟨x,?_⟩
  rw [at_pivot hp,hp.1,map_intCast,← ofReal_intCast,← ofReal_intCast,
    ← ofReal_mul,ofReal_re]
  exact mul_neg_of_pos_of_neg (by exact_mod_cast hd) (by exact_mod_cast he)


end HilbertEdge.FiniteSigns
end
