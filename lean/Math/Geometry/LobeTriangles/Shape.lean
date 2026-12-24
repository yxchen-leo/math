module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Geometry.LobeTriangles.Tent

/-!
# Two tests for a polynomial with a fixed exponent

For an upper bound it suffices to test one abscissa. For a lower
bound we minorize the polynomial by a quartic with the same value
and derivative at a rational trial abscissa.
-/

@[expose] public section
noncomputable section
namespace Lobe.Fixed.IntegerOpt
open Set Real MeasureTheory
open scoped Interval

def step (A : ℝ) := 1/A^2

lemma step_mem {A : ℝ} (hA : 1 < A) : step A ∈ Ioo (0:ℝ) 1 := by
  have h : 1 < A^2 := by nlinarith
  exact ⟨one_div_pos.mpr (by linarith),(div_lt_one (by linarith : 0 < A^2)).2 h⟩

lemma model (A : ℝ) (n : ℕ) : curve A n = cap n 1 (step A) := by
  funext x
  simp only [curve,cap,step,one_mul,div_pow]
  ring

lemma support {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (n : ℕ) :
    (1 + (n:ℝ)*((x-y)/y))*y^n ≤ x^n := by
  have hp : -2 ≤ (x-y)/y := (le_div_iff₀ hy).2 (by linarith)
  have h := mul_le_mul_of_nonneg_right (one_add_mul_le_pow hp n) (pow_nonneg hy.le n)
  rwa [← mul_pow,show (1+(x-y)/y)*y = x by field_simp; ring] at h

lemma base_pos {b : ℝ} (hb : b ∈ Ioo (0:ℝ) 1) {y : ℝ} (hy : y ∈ Icc (-1:ℝ) 1) :
    0 < 1-b*y^2 := by
  have h : y^2 ≤ 1 := by nlinarith [hy.1,hy.2]
  exact sub_pos.mpr ((mul_le_of_le_one_right hb.1.le h).trans_lt hb.2)

lemma power_ratio {b x y : ℝ} (hb : b ∈ Ioo (0:ℝ) 1) (hx : 0 < x) (hxy : x ≤ y)
    (hy : y ≤ 1) (n : ℕ) :
    (1+(n:ℝ)*b*(y^2-x^2))*(1-b*y^2)^n ≤ (1-b*x^2)^n := by
  have h := base_pos hb (y:=y) ⟨by linarith,hy⟩
  refine le_trans ?_ (support (base_pos hb (y:=x) ⟨by linarith,by linarith⟩).le h n)
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg h.le _)
  rw [mul_assoc,add_le_add_iff_left,show 1-b*x^2-(1-b*y^2) = b*(y^2-x^2) by ring]
  refine mul_le_mul_of_nonneg_left ((le_div_iff₀ h).2 ?_) (Nat.cast_nonneg _)
  exact mul_le_of_le_one_right (mul_nonneg hb.1.le (by nlinarith))
    (by linarith [mul_nonneg hb.1.le (sq_nonneg y)])

lemma moving_right {A x y : ℝ} {n : ℕ} (hA : 1 < A) (hx : 0 < x)
    (hs : 1 ≤ 3*x^2 + 2*((n:ℝ)*step A)*x^2*(1-x^2))
    (hxy : x ≤ y) (hy : y ≤ 1) :
    y*curve A n y ≤ x*curve A n x := by
  have hb := step_mem hA
  have ha : 0 ≤ x*(1-x^2) := mul_nonneg hx.le (by nlinarith)
  have he := mul_le_mul_of_nonneg_left (power_ratio hb hx hxy hy n) ha
  rw [model]
  simp only [cap,one_mul,← mul_assoc] at he ⊢
  refine le_trans ?_ he
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg
    (base_pos hb (y:=y) ⟨by linarith,hy⟩).le _)
  exact Tent.test_right (mul_nonneg (Nat.cast_nonneg _) hb.1.le) hx hs hxy hy

/-- An upper test for every centered triangle, at one abscissa. -/
theorem trial {A x : ℝ} {n : ℕ} (hA : 1 < A) (hx : 0 < x) (hx' : x ≤ 1)
    (hs : 1 ≤ 3*x^2 + 2*((n:ℝ)*step A)*x^2*(1-x^2)) {z : ℝ × ℝ} (hz : z ∈ tents A n) :
    z.1*z.2*(1-curve A n x) ≤ x := by
  have hc : curve A n x ∈ Icc (0:ℝ) 1 := by
    refine ⟨curve_nonneg hA _ ⟨by linarith,hx'⟩,?_⟩
    simpa only [curve,zero_pow (by decide : 2 ≠ 0),zero_div,sub_zero,one_pow,one_mul]
      using decreasing (x:=0) hA n (y:=x) ⟨by linarith,hx'⟩ (by simp)
  refine Tent.height hz.1 hz.2.1.2 hz.2.2 hc ?_ (fun _ => moving_right hA hx hs)
  intro hu
  rw [model,cap,one_mul]
  exact mul_pos (by nlinarith) (pow_pos (base_pos (step_mem hA) ⟨by linarith,hx'⟩) _)

theorem below {A x c : ℝ} {n : ℕ} (hA : 1 < A) (hc : 0 < c)
    (hx : 0 < x) (hx' : x ≤ 1) (hs : 1 ≤ 3*x^2 + 2*((n:ℝ)*step A)*x^2*(1-x^2))
    (h : x < c * den A n * (1-curve A n x)) :
    ∀ z ∈ tents A n, score A n z < c := by
  intro z hz
  have hd := den_pos hA n
  have hp := pos_of_mul_pos_right (hx.trans h) (mul_pos hc hd).le
  exact (div_lt_iff₀ hd).2 (lt_of_mul_lt_mul_right ((trial hA hx hx' hs hz).trans_lt h) hp.le)

lemma near_origin {A x : ℝ} {n : ℕ} (hA : 1 < A) (hx : x ∈ Icc (0:ℝ) 1) :
    1 - (1+(n:ℝ)*step A)*x^2 ≤ curve A n x := by
  have hb := step_mem hA
  have h := base_pos hb (y:=x) ⟨by linarith [hx.1],hx.2⟩
  have hu := one_add_mul_le_pow (show -2 ≤ -(step A*x^2) by linarith) n
  have he := mul_le_mul_of_nonneg_left hu (by nlinarith [hx.1,hx.2] : 0 ≤ 1-x^2)
  rw [model,cap,one_mul,sub_eq_add_neg 1 (step A*x^2)]
  apply le_trans _ he
  have := hb.1
  linarith only [show 0 ≤ (n:ℝ)*step A*x^4 by positivity]

def β (b : ℝ) (n : ℕ) (t : ℝ) := (n:ℝ)*b/(1-b*t^2)
def touchSlope (b : ℝ) (n : ℕ) (t : ℝ) :=
  2*t*(1-b*t^2)^n * (1+β b n t*(1-t^2))
def bend (a t x : ℝ) := a*(x^2+2*t*x+2*t^2-1) - 1

lemma quartic (b : ℝ) (n : ℕ) (t x : ℝ) :
    (1-x^2)*((1+β b n t*(t^2-x^2))*(1-b*t^2)^n) =
      (1-t^2)*(1-b*t^2)^n + touchSlope b n t * (t-x)
        + (1-b*t^2)^n * (x-t)^2 * bend (β b n t) t x := by
  unfold touchSlope bend
  ring

lemma tangent {A t x : ℝ} {n : ℕ} (hA : 1 < A) (ht : t ∈ Icc (0:ℝ) 1)
    (hx : x ∈ Icc (3/8:ℝ) 1)
    (hb : 0 ≤ bend (β (step A) n t) t (3/8)) :
    curve A n t + touchSlope (step A) n t * (t-x) ≤ curve A n x := by
  have ha := step_mem hA
  have hp := base_pos ha (y:=t) ⟨by linarith [ht.1],ht.2⟩
  have hp' := base_pos ha (y:=x) ⟨by linarith [hx.1],hx.2⟩
  have hβ := div_nonneg (mul_nonneg (Nat.cast_nonneg n) ha.1.le) hp.le
  have hc : 0 ≤ bend (β (step A) n t) t x := by
    unfold bend at hb ⊢
    exact hb.trans (sub_le_sub (mul_le_mul_of_nonneg_left
      (by nlinarith [hx.1,ht.1]) hβ) le_rfl)
  have h := support hp'.le hp n
  rw [show (n:ℝ) * ((1-step A*x^2-(1-step A*t^2))/(1-step A*t^2)) =
        β (step A) n t*(t^2-x^2) by unfold β; ring] at h
  have he := mul_le_mul_of_nonneg_left h (by nlinarith [hx.1,hx.2] : 0 ≤ 1-x^2)
  rw [quartic] at he
  rw [model]
  simp only [cap,one_mul]
  exact le_trans (le_add_of_nonneg_right (mul_nonneg (mul_nonneg (pow_nonneg hp.le _)
    (sq_nonneg _)) hc)) he

def Under (b : ℝ) (n : ℕ) (t : ℝ) : Prop :=
  t ∈ Icc (0:ℝ) 1 ∧
  0 ≤ bend (β b n t) t (3/8) ∧
  1 ≤ touchSlope b n t ∧ (1+(n:ℝ)*b)*(3/8) ≤ touchSlope b n t ∧
  1 ≤ (1-t^2)*(1-b*t^2)^n + touchSlope b n t*t

theorem Under.supports {A t : ℝ} {n : ℕ} (h : Under (step A) n t) (hA : 1 < A) :
    (1/touchSlope (step A) n t,1) ∈ tents A n := by
  obtain ⟨ht,hb,hm,h₁,h₂⟩ := h
  let m := touchSlope (step A) n t
  have hp : 0 < m := zero_lt_one.trans_le hm
  have hu : 1/m ≤ 1 := (div_le_iff₀ hp).2 (by simpa only [one_mul] using hm)
  refine ⟨⟨(one_div_pos.mpr hp).le,hu⟩,⟨zero_le_one,le_rfl⟩,?_⟩
  intro v hv
  let x := (1-v)*(1/m)
  have hx : x ∈ Icc (0:ℝ) 1 :=
    ⟨mul_nonneg (sub_nonneg.mpr hv.2) (one_div_pos.mpr hp).le,
      (mul_le_of_le_one_left (one_div_pos.mpr hp).le (sub_le_self 1 hv.1)).trans hu⟩
  have ex : m*x = 1-v := by unfold x; field_simp
  change v*1 ≤ curve A n x
  rw [mul_one]
  rcases le_total x (3/8) with hx'|hx'
  · apply le_trans _ (near_origin hA hx)
    have ha := (step_mem hA).1
    have hc := (mul_le_mul_of_nonneg_left hx' (by positivity : 0 ≤ 1+(n:ℝ)*step A)).trans h₁
    linarith [mul_le_mul_of_nonneg_right hc hx.1]
  apply le_trans _ (tangent hA ht ⟨hx',hx.2⟩ hb)
  rw [model,cap,one_mul]
  dsimp [m] at ex
  linarith

theorem above {A t c : ℝ} {n : ℕ} (hA : 1 < A) (h : Under (step A) n t)
    (hc : c * den A n * touchSlope (step A) n t < 1) :
    ∃ z ∈ tents A n, 0 < z.1 ∧ 0 < z.2 ∧ c < score A n z := by
  have hp := zero_lt_one.trans_le h.2.2.1
  refine ⟨_,h.supports hA,one_div_pos.mpr hp,one_pos,?_⟩
  change c < (1/touchSlope (step A) n t)*1/den A n
  rwa [mul_one,lt_div_iff₀ (den_pos hA n),lt_div_iff₀ hp]

end Lobe.Fixed.IntegerOpt
end
