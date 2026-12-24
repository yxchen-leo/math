module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Geometry.LobeTriangles.Shape
public import Math.Geometry.LobeTriangles.Binomial

/-!
# A simultaneous upper bound for all the exponents in a cell

At a fixed abscissa the missing height is concave in the exponent.
Bernoulli's inequality gives a decreasing affine minorant of the
integral. Thus it is enough to bound two endpoint products.
-/

@[expose] public section
noncomputable section
namespace Lobe.Fixed.IntegerOpt
open Set Real MeasureTheory Lobe.Dual
open scoped Interval

/-- An increasing affine minorant times a decreasing one lies
above the chord joining the two endpoint products. -/
lemma mix {c J K f g t : ℝ} (hc : 0 < c) (ht : t ∈ Icc (0:ℝ) 1)
    (hj : K ≤ J) (hf : f ≤ g) :
    (1-t)*(c*J*f)+t*(c*K*g) ≤ c*((1-t)*J+t*K)*((1-t)*f+t*g) := by
  have h := mul_nonneg (mul_nonneg hc.le (mul_nonneg ht.1 (sub_nonneg.mpr ht.2)))
    (mul_nonneg (sub_nonneg.mpr hj) (sub_nonneg.mpr hf))
  linarith only [h]

lemma mix_test {c J K f g t X Y Z : ℝ} (hc : 0 < c) (ht : t ∈ Icc (0:ℝ) 1)
    (hj : K ≤ J) (hk : 0 < K) (hf : f ≤ g) (hf₀ : 0 ≤ f)
    (h₁ : X < c*J*f) (h₂ : X < c*K*g)
    (hY : (1-t)*J+t*K ≤ Y) (hZ : (1-t)*f+t*g ≤ Z) :
    X < c*Y*Z := by
  have ht' := sub_nonneg.mpr ht.2
  have hy : 0 ≤ (1-t)*J+t*K := add_nonneg (mul_nonneg ht' (hk.le.trans hj)) (mul_nonneg ht.1 hk.le)
  have hz := add_nonneg (mul_nonneg ht' hf₀) (mul_nonneg ht.1 (hf₀.trans hf))
  refine lt_of_lt_of_le ?_ ((mix hc ht hj hf).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left hY hc.le) hZ hz
      (mul_nonneg hc.le (hy.trans hY))))
  rcases ht.1.eq_or_lt with h|h
  · simpa only [← h,sub_zero,zero_mul,one_mul,add_zero] using h₁
  linarith only [mul_le_mul_of_nonneg_left h₁.le ht',mul_lt_mul_of_pos_left h₂ h]

lemma choose_t {l n u : ℕ} (hn : n ∈ Icc l u) :
    ∃ t ∈ Icc (0:ℝ) 1, (1-t)*l+t*u = (n:ℝ) := by
  have hi : (n:ℝ) ∈ Icc (l:ℝ) u := ⟨by exact_mod_cast hn.1,by exact_mod_cast hn.2⟩
  rw [← segment_eq_Icc (by exact_mod_cast hn.1.trans hn.2 : (l:ℝ) ≤ u),
    segment_eq_image] at hi
  exact hi

lemma chord {l n u : ℕ} {t y : ℝ} (hy : 0 < y)
    (ht : t ∈ Icc (0:ℝ) 1) (he : (1-t)*l+t*u = (n:ℝ)) :
    y^n ≤ (1-t)*y^l+t*y^u := by
  have h := convexOn_exp.2 (mem_univ ((l:ℝ)*log y)) (mem_univ ((u:ℝ)*log y))
    (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  simp only [smul_eq_mul,← mul_assoc,← add_mul,he,Real.exp_nat_mul,Real.exp_log hy] at h
  exact h

lemma curve_chord {A x t : ℝ} {l n u : ℕ} (hA : 1 < A)
    (hx : x ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) (he : (1-t)*l+t*u = (n:ℝ)) :
    (1-t)*(1-curve A l x)+t*(1-curve A u x) ≤ 1-curve A n x := by
  have h := chord (base_pos (step_mem hA) (y:=x) ⟨by linarith [hx.1],hx.2⟩) ht he
  simp only [model,cap,one_mul]
  linarith only [mul_le_mul_of_nonneg_left h (by nlinarith [hx.1,hx.2] : 0 ≤ 1-x^2)]

lemma gain_power {l n : ℕ} (hn : l ≤ n) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    (1-((n:ℝ)-l)*x)*(1-x)^l ≤ (1-x)^n := by
  have h := one_add_mul_le_pow (show -2 ≤ -x by linarith [hx.2]) (n-l)
  rw [Nat.cast_sub hn, mul_neg,← sub_eq_add_neg,← sub_eq_add_neg] at h
  have hc := mul_le_mul_of_nonneg_right h (pow_nonneg (sub_nonneg.mpr hx.2) l)
  rwa [← pow_add,Nat.sub_add_cancel hn] at hc

lemma slope_mass {A : ℝ} {l n : ℕ} (hA : 1 < A) (hn : l ≤ n) :
    den A l - (((n:ℝ)-l)*step A)*integral l 1 1 (step A) ≤ den A n := by
  have hi : IntervalIntegrable (curve A l) volume (-1) 1 := (curve_cont A l).intervalIntegrable ..
  have hj : IntervalIntegrable (fun x : ℝ => x^(2*1)*cap l 1 (step A) x) volume (-1) 1 :=
    Continuous.intervalIntegrable (by unfold cap; fun_prop) _ _
  unfold den mass integral
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_sub hi (hj.const_mul _)]
  refine intervalIntegral.integral_mono_on (by norm_num) (hi.sub (hj.const_mul _))
    ((curve_cont A n).intervalIntegrable ..) ?_
  intro x hx
  have hb := step_mem hA
  have hs : x^2 ≤ 1 := by nlinarith [hx.1,hx.2]
  have he := gain_power hn (x:=step A*x^2) ⟨mul_nonneg hb.1.le (sq_nonneg _),
    (mul_le_of_le_one_right hb.1.le hs).trans hb.2.le⟩
  simp only [model,cap,one_mul,mul_one]
  linarith only [mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hs)]

def first (b : ℝ) (l : ℕ) := total l 43 0 1 b
def last (b : ℝ) (l u : ℕ) := first b l - (((u:ℝ)-l)*b)*total l 44 1 1 b

lemma integral_den (A : ℝ) (l : ℕ) : integral l 0 1 (step A) = den A l := by
  simp only [integral,den,mass,model,mul_zero,pow_zero,one_mul]

lemma floor_den {A : ℝ} (hA : 1 < A) (l : ℕ) : first (step A) l ≤ den A l :=
  (lower l 0 ⟨zero_le_one,le_rfl⟩ (Ioo_subset_Icc_self (step_mem hA))).trans_eq (integral_den A l)

lemma ceil_den {A : ℝ} (hA : 1 < A) (l : ℕ) : den A l ≤ total l 44 0 1 (step A) := by
  rw [← integral_den]
  exact upper l 0 ⟨zero_le_one,le_rfl⟩ (Ioo_subset_Icc_self (step_mem hA))

lemma interpolate {A t : ℝ} {l n u : ℕ} (hA : 1 < A) (hn : l ≤ n)
    (he : (1-t)*l+t*u = (n:ℝ)) :
    (1-t)*first (step A) l + t*last (step A) l u ≤ den A n := by
  apply le_trans _ (slope_mass hA hn)
  have hv := upper l 1 (show (1:ℝ) ∈ Icc (0:ℝ) 1 from ⟨zero_le_one,le_rfl⟩)
    (Ioo_subset_Icc_self (step_mem hA))
  have hp : 0 ≤ ((n:ℝ)-l)*step A :=
    mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hn)) (step_mem hA).1.le
  have hm := mul_le_mul_of_nonneg_left hv hp
  rw [last]
  have ht : t*((u:ℝ)-l) = (n:ℝ)-l := by linarith
  linear_combination floor_den hA l + hm - (step A * total l 44 1 1 (step A))*ht

lemma last_le {A : ℝ} {l u : ℕ} (hA : 1 < A) (h : l ≤ u) :
    last (step A) l u ≤ first (step A) l := by
  have hp : 0 ≤ integral l 1 1 (step A) := by
    apply intervalIntegral.integral_nonneg (by norm_num)
    intro x hx
    simp only [mul_one,← model]
    exact mul_nonneg (sq_nonneg _) (curve_nonneg hA _ hx)
  have hm := hp.trans (upper l 1 ⟨zero_le_one,le_rfl⟩ (Ioo_subset_Icc_self (step_mem hA)))
  exact sub_le_self _ (mul_nonneg (mul_nonneg (sub_nonneg.mpr (by exact_mod_cast h))
    (step_mem hA).1.le) hm)

lemma curve_mono {A x : ℝ} {l u : ℕ} (hA : 1 < A) (h : l ≤ u)
    (hx : x ∈ Icc (0:ℝ) 1) : curve A u x ≤ curve A l x := by
  have hb := step_mem hA
  simp only [model,cap,one_mul]
  apply mul_le_mul_of_nonneg_left _ (by nlinarith [hx.1,hx.2])
  exact pow_le_pow_of_le_one (base_pos hb ⟨by linarith [hx.1],hx.2⟩).le
    (sub_le_self _ (mul_nonneg hb.1.le (sq_nonneg _))) h

structure Cell (b c : ℝ) (l u : ℕ) (x : ℝ) : Prop where
  xi : x ∈ Ioc (0:ℝ) 1
  tilt : 1 ≤ 3*x^2 + 2*((l:ℝ)*b)*x^2*(1-x^2)
  positive : 0 < last b l u
  left : x < c*first b l*(1-cap l 1 b x)
  right : x < c*last b l u*(1-cap u 1 b x)

theorem Cell.bound {A x c : ℝ} {l u : ℕ} (h : Cell (step A) c l u x)
    (hA : 1 < A) (hc : 0 < c) {n : ℕ} (hn : n ∈ Icc l u) :
    ∀ z ∈ tents A n, score A n z < c := by
  obtain ⟨t,ht,he⟩ := choose_t hn
  have hu := hn.1.trans hn.2
  have hx : x ∈ Icc (0:ℝ) 1 := ⟨h.xi.1.le,h.xi.2⟩
  have ht' : 1 ≤ 3*x^2 + 2*((n:ℝ)*step A)*x^2*(1-x^2) := by
    apply le_trans h.tilt
    have hp : 0 ≤ (2*step A*x^2)*(1-x^2) := mul_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) (step_mem hA).1.le) (sq_nonneg _))
      (by nlinarith [hx.1,hx.2])
    linarith only [mul_le_mul_of_nonneg_left (show (l:ℝ) ≤ n by exact_mod_cast hn.1) hp]
  have h₀ : 0 ≤ 1 - curve A l x := by
    apply sub_nonneg.mpr
    simpa [curve] using decreasing hA l (x:=0) (y:=x) ⟨by linarith [hx.1],hx.2⟩ (by simp)
  apply below hA hc h.xi.1 h.xi.2 ht'
  refine mix_test hc ht (last_le hA hu) h.positive (sub_le_sub_left (curve_mono hA hu hx) _)
    h₀ ?_ ?_ (interpolate hA hn.1 he) (curve_chord hA hx ht he)
  · rw [model]
    exact h.left
  rw [model]
  exact h.right

end Lobe.Fixed.IntegerOpt
end
