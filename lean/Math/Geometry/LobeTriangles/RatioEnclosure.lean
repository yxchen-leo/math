module

public import Math.Geometry.LobeTriangles.LobeValue

/-!
# Ratios from a bracket around the contact

The left endpoint controls the numerator from below. The right
endpoint gives the smaller ordinate and so controls the denominator
from above. The opposite choices give the upper bound.
-/

@[expose] public section
noncomputable section
namespace Lobe.Fixed.Curvature
open Set Real Filter
open scoped Topology

variable {b d u x : ℝ}
variable {a c l r : ℝ}
open IntegerOpt
variable {A : ℝ} {n : ℕ}

theorem endpoint_signs (h : Regular b d) (hl : 0 < l) (hm : l < r) (hr : r < 1)
    (pl : 0 < contact b d (l^2)) (pr : contact b d (r^2) < 0) :
    point b d ∈ Ioo l r := by
  have hs := sq_in ⟨hl.trans hm,hr⟩
  have ht := sq_in ⟨hl,hm.trans hr⟩
  obtain ⟨_,he,_,h₁,h₂⟩ := root_spec h
  have hx : l^2 < root b d := by
    rcases lt_trichotomy (l^2) (root b d) with g|g|g
    · exact g
    · rw [g,he] at pl
      exact (lt_irrefl _ pl).elim
    exact (pl.not_ge (h₂ _ ⟨g,ht.2.le⟩).le).elim
  have hy : root b d < r^2 := by
    rcases lt_trichotomy (root b d) (r^2) with g|g|g
    · exact g
    · rw [← g,he] at pr
      exact (lt_irrefl _ pr).elim
    exact (pr.not_ge (h₁ _ ⟨hs.1,g⟩).le).elim
  rw [← point_sq h] at hx hy
  constructor <;> nlinarith [(point_mem h).1]

theorem inside (hx : x ∈ Ioo (0:ℝ) 1) : x ∈ Icc (-1:ℝ) 1 := ⟨by linarith [hx.1],hx.2.le⟩

theorem polynomial_width (hA : 1 < A) (h : Regular (step A) (n*step A))
    (hl : 0 < l) (hr : r < 1) (ht : point (step A) (n*step A) ∈ Ioo l r) :
    l/(1-curve A n r) < width (step A) (n*step A) ∧
    width (step A) (n*step A) < r/(1-curve A n l) := by
  let t := point (step A) (n*step A)
  have hx := point_mem h
  have hs : 0 < t := hx.1
  have hy : 0 < r := hs.trans ht.2
  have hu := decreasing hA n (inside ⟨hy,hr⟩)
    (x:=t) (by rw [abs_of_pos hs,abs_of_pos hy];exact ht.2.le)
  have hv := decreasing hA n (inside hx)
    (x:=l) (by rw [abs_of_pos hl,abs_of_pos hx.1];exact ht.1.le)
  have hc : 0 < 1-curve A n l := by
    rw [← original_curve hA n (inside ⟨hl,ht.1.trans hx.2⟩)]
    exact sub_pos.mpr (abscissa_mem h ⟨hl,(ht.1.trans hx.2).le⟩).2
  have he := hc.trans_le (sub_le_sub_left hv 1)
  rw [width,ratio,original_curve hA n (inside hx)]
  exact ⟨(div_le_div_of_nonneg_left hl.le he (sub_le_sub_left hu 1)).trans_lt
      ((div_lt_div_iff_of_pos_right he).mpr ht.1),
    ((div_lt_div_iff_of_pos_right he).mpr ht.2).trans_le
      (div_le_div_of_nonneg_left hy.le hc (sub_le_sub_left hv 1))⟩

theorem mass_enclosure (hA : 1 < A) (n : ℕ) :
    total n 91 0 1 (step A) ≤ den A n ∧ den A n ≤ total n 92 0 1 (step A) := by
  have hs := Ioo_subset_Icc_self (step_mem hA)
  have hlo := signed_error n 91 0 ⟨zero_le_one,le_rfl⟩ hs
  have hhi := signed_error n 92 0 ⟨zero_le_one,le_rfl⟩ hs
  rw [← integral_den]
  norm_num at hlo hhi
  constructor <;> linarith

theorem ratio_enclosure {p q : ℝ} (hA : 1 < A) (hn : 0 < n)
    (h : Regular (step A) (n*step A))
    (hl : 0 < l) (hr : r < 1) (ht : point (step A) (n*step A) ∈ Ioo l r)
    (hp : 0 ≤ p) (hq : 0 ≤ q)
    (h₁ : p * total n 92 0 1 (step A) * (1-curve A n r) < l)
    (h₂ : r < q * total n 91 0 1 (step A) * (1-curve A n l)) :
    p < value A n ∧ value A n < q := by
  have hm (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) : 0 < 1-curve A n x := by
    rw [← original_curve hA n (inside hx)]
    exact sub_pos.mpr (abscissa_mem h ⟨hx.1,hx.2.le⟩).2
  have hv := hm l ⟨hl,ht.1.trans (ht.2.trans hr)⟩
  have hw := hm r ⟨(hl.trans ht.1).trans ht.2,hr⟩
  obtain ⟨he,hf⟩ := polynomial_width hA h hl hr ht
  obtain ⟨hd,hd'⟩ := mass_enclosure hA n
  rw [← planar_value hA hn h,actual_score h,polynomial_den hA n,
    lt_div_iff₀ (den_pos hA n),div_lt_iff₀ (den_pos hA n)]
  exact ⟨(mul_le_mul_of_nonneg_left hd' hp).trans_lt (((lt_div_iff₀ hw).2 h₁).trans he),
    (hf.trans ((div_lt_iff₀ hv).2 h₂)).trans_le (mul_le_mul_of_nonneg_left hd hq)⟩

end Lobe.Fixed.Curvature
end
