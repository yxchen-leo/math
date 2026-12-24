module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Geometry.LobeTriangles.PlaneArea

-- Reorganized for Lean 4.35.0. See NOTICE for sources and credits.

@[expose] public section

/-!
# Maximizers for the polynomial family in MO 441947

Supplement to the exact value and limiting family theorem.
The existence question for the best positive integer n at fixed A
is addressed separately here. No asymptotic formula for this integer
is assumed. All computations use ordinary kernel-checked proofs.
-/

/-!
# A tent under the Gaussian

For the supplementary existence argument in MO 441947 we need a supporting
line to the Gaussian from (0,1). Its contact lies between 0.71 and 1.2.
The explicit gap beyond 1.2 will permit a small horizontal compression.
-/

noncomputable section
namespace Lobe.Fixed
open Set Real

def g (x : ℝ) := exp (-(x^2))

theorem g_pos (x : ℝ) : 0 < g x := exp_pos _
theorem g_le (x : ℝ) : g x ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg x))
theorem g_lt {x : ℝ} (hx : 0 < x) : g x < 1 :=
  exp_lt_one_iff.mpr (by simpa only [neg_neg_iff_pos] using (sq_pos_of_pos hx))

private lemma first_contact : g (9/8) ≤ 283/1000 := by
  have h := pow_le_pow_left₀ (by norm_num : 0 ≤ (81:ℝ)/16384+1)
    (add_one_le_exp ((81:ℝ)/16384)) 256
  rw [← exp_nat_mul,show (256:ℕ)*(81/16384:ℝ)=(9/8:ℝ)^2 by norm_num] at h
  rw [g,exp_neg]
  apply (inv_le_iff_one_le_mul₀ (exp_pos _)).2
  linarith only [h]

private lemma second_contact : 2359/10000 ≤ g (6/5) := by
  have h := pow_le_pow_left₀ (by norm_num : 0 ≤ (-(9:ℝ)/1600)+1)
    (add_one_le_exp ((-(9:ℝ))/1600)) 256
  rw [← exp_nat_mul,show (256:ℕ)*(-9/1600:ℝ)=-((6/5:ℝ)^2) by norm_num] at h
  exact le_trans (by norm_num) h

structure Contact (x w : ℝ) : Prop where
  lo : 71/100 ≤ x
  hi : x ≤ 6/5
  positive : 0 < w
  top : w ≤ 157/100
  touch : (1-g x)*w = x
  below : ∀ y ∈ Icc (0:ℝ) (6/5), 1-y/w ≤ g y
  gap : ∀ y ∈ Icc (6/5:ℝ) w, 1-y/w + 1/10000 ≤ g y

private lemma small {w y : ℝ} (hw : 0 < w) (hw' : w ≤ 157/100)
    (hy : y ∈ Icc (0:ℝ) (71/100)) : 1-y/w ≤ g y := by
  have he : (1-y^2/2)^2 ≤ g y := by
    have hl : 0 ≤ 1-y^2/2 := by nlinarith [hy.1,hy.2]
    have h := pow_le_pow_left₀ hl
      (show 1-y^2/2 ≤ exp (-(y^2)/2) by linarith only [add_one_le_exp (-(y^2)/2)]) 2
    rw [← exp_nat_mul,show (2:ℕ)*(-(y^2)/2:ℝ)=-(y^2) by push_cast; ring] at h
    exact h
  have hm : (100:ℝ)/157 ≤ 1/w := by
    field_simp
    linarith
  have hh : y-y^3/4 ≤ 100/157 := by
    have hP : 0 ≤ 1-(y^2+y*(71/100)+(71/100)^2)/4 := by nlinarith [hy.1,hy.2]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hy.2) hP]
  have he' := mul_le_mul_of_nonneg_left (hh.trans hm) hy.1
  rw [show y/w = y*(1/w) by ring]
  exact le_trans (by linarith only [he']) he

private lemma large {w y : ℝ} (hw : 0 < w) (hw' : w ≤ 157/100)
    (hy : y ∈ Icc (6/5:ℝ) w) : 1-y/w + 1/10000 ≤ g y := by
  let z := y-6/5
  have hz : 0 ≤ z := sub_nonneg.mpr hy.1
  have ha : z ≤ 37/100 := by dsimp [z]; linarith [hy.2]
  have hp : 0 ≤ 1-(y^2-(6/5)^2)/2 := by nlinarith [hy.1,hy.2]
  have h₁ : 1-12/5*z ≤ exp (-(y^2)+(6/5)^2) := by
    have h := pow_le_pow_left₀ hp
      (show 1-(y^2-(6/5)^2)/2 ≤ exp ((-(y^2)+(6/5)^2)/2)
        by linarith only [add_one_le_exp ((-(y^2)+(6/5)^2)/2)]) 2
    rw [← exp_nat_mul, show (2:ℕ)*((-(y^2)+(6/5)^2)/2:ℝ)=-(y^2)+(6/5)^2
      by push_cast; ring] at h
    apply le_trans _ h
    rw [show y=z+6/5 by dsimp [z]; ring]
    linarith only [sq_nonneg z,pow_nonneg hz 3,pow_nonneg hz 4]
  have h₂ : 2359/10000*(1-12/5*z) ≤ g y := by
    have hs := mul_le_mul second_contact h₁ (by linarith only [ha]) (g_pos _).le
    rw [g,← exp_add,show -((6/5:ℝ)^2)+(-(y^2)+(6/5)^2) = -(y^2) by ring] at hs
    exact hs
  have hl : y*(100/157) ≤ y/w := by
    rw [show y/w = y*(1/w) by ring]
    apply mul_le_mul_of_nonneg_left _ (by linarith [hy.1])
    field_simp
    linarith
  dsimp [z] at h₂
  linarith only [hl,h₂,hy.1]

theorem contact_exists : ∃ x w : ℝ, Contact x w := by
  let f := fun x : ℝ => x/(1-g x)
  have hf : ContinuousOn f (Icc (71/100:ℝ) (6/5)) := by
    refine continuousOn_id.div (continuousOn_const.sub
      (show ContinuousOn g _ from (by unfold g; fun_prop : Continuous g).continuousOn)) ?_
    intro y hy
    exact (sub_pos.mpr (g_lt (by linarith [hy.1] : (0:ℝ) < y))).ne'
  have hi : (9/8:ℝ) ∈ Icc (71/100:ℝ) (6/5) := ⟨by norm_num,by norm_num⟩
  obtain ⟨x,hx,hmin⟩ := isCompact_Icc.exists_isMinOn ⟨_,hi⟩ hf
  let w := f x
  have hx' : 0 < x := by linarith [hx.1]
  have hw : 0 < w := div_pos hx' (sub_pos.mpr (g_lt hx'))
  have hw' : w ≤ 157/100 := by
    apply (hmin hi).trans
    rw [show f (9/8) = 9/8/(1-g (9/8)) from rfl,div_le_iff₀ (sub_pos.mpr (g_lt (by norm_num)))]
    linarith only [first_contact]
  refine ⟨x,w,hx.1,hx.2,hw,hw',mul_div_cancel₀ _ (sub_pos.mpr (g_lt hx')).ne',?_,
    fun _ h => large hw hw' h⟩
  intro y hy
  rcases le_total y (71/100) with h|h
  · exact small hw hw' ⟨hy.1,h⟩
  have hm : w ≤ y/(1-g y) := hmin (show y ∈ Icc (71/100:ℝ) (6/5) from ⟨h,hy.2⟩)
  rw [le_div_iff₀ (sub_pos.mpr (g_lt (by linarith)))] at hm
  have hy' : 1-g y ≤ y/w := (le_div_iff₀ hw).mpr (by linarith only [hm])
  linarith only [hy']

/-- The Gaussian limits every admissible horizontal section at the contact height. -/
theorem Contact.section_bound {x w h d : ℝ} (c : Contact x w) (hh : h ≤ 1) (hd : 0 ≤ d)
    (hs : g x*h ≤ g ((1-g x)*d)) : d*h ≤ w := by
  let y := (1-g x)*d
  have hx : 0 < x := by linarith [c.lo]
  have h₁ : 0 < 1-g x := sub_pos.mpr (g_lt hx)
  have hy : y*h ≤ x := by
    rcases le_total y x with hle|hle
    · exact (mul_le_of_le_one_right (mul_nonneg h₁.le hd) hh).trans hle
    have he : g y*(1+(y^2-x^2)) ≤ g x := by
      have h := mul_le_mul_of_nonneg_left (add_one_le_exp (y^2-x^2)) (g_pos y).le
      rw [g,← exp_add,show -(y^2)+(y^2-x^2)=-(x^2) by ring] at h
      rw [add_comm 1]
      exact h
    have hb : y ≤ x*(1+(y^2-x^2)) := by
      have ha : 0 ≤ x*(y+x)-1 := by nlinarith [c.lo, mul_nonneg hx.le (sub_nonneg.mpr hle)]
      linarith only [mul_nonneg (sub_nonneg.mpr hle) ha]
    apply le_of_mul_le_mul_left _ (g_pos x)
    calc
      g x*(y*h) = (g x*h)*y := by ring
      _ ≤ g y*y := mul_le_mul_of_nonneg_right hs (hx.le.trans hle)
      _ ≤ g y*(x*(1+(y^2-x^2))) := mul_le_mul_of_nonneg_left hb (g_pos _).le
      _ = (g y*(1+(y^2-x^2)))*x := by ring
      _ ≤ g x*x := mul_le_mul_of_nonneg_right he hx.le
  apply le_of_mul_le_mul_left _ h₁
  rw [c.touch,← mul_assoc]
  exact hy

end Lobe.Fixed
end

/-!
# The rescaled polynomial at a fixed outer root

Write B = A², b = 1/(n+B), a = B b and s² = 1/a. The cap on
[-s,s] is (1-a x²)(1-b x²)ⁿ. In particular a + n b = 1.
The estimates below are only needed far out in the tail, where a² ≤ b/100000.
-/

noncomputable section
namespace Lobe.Fixed
open Set Real

def cap (n : ℕ) (a b x : ℝ) := (1-a*x^2)*(1-b*x^2)^n
def shrink (b : ℝ) := 1-37/100*b

structure Scaled (n : ℕ) (a b s : ℝ) : Prop where
  bp : 0 < b
  ba : b ≤ a
  sm : a^2 ≤ b/100000
  norm : a+n*b = 1
  sp : 0 < s
  endpt : a*s^2 = 1

private lemma factor_upper {z : ℝ} (hz : 0 ≤ z) :
    1-z ≤ exp (-z-z^2/2) := by
  let f := fun t : ℝ => (1-t)*exp t + t^2/2
  have hd (t : ℝ) : HasDerivAt f (t*(1-exp t)) t := by
    have d := (((hasDerivAt_id' t).const_sub 1).mul (hasDerivAt_exp t)).add
      (((hasDerivAt_id' t).pow 2).div_const 2)
    rw [show t*(1-exp t) = -1*exp t+(1-t)*exp t+((2:ℕ):ℝ)*t^(2-1:ℕ)*1/2 by
      push_cast
      ring]
    exact d
  have ha : AntitoneOn f (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
    · exact (show Continuous f from by dsimp [f]; fun_prop).continuousOn
    · exact fun t _ => (hd t).differentiableAt.differentiableWithinAt
    intro t ht
    have ht' : 0 ≤ t := interior_subset ht
    rw [(hd t).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos ht' (sub_nonpos.mpr (one_le_exp ht'))
  have h := ha (show (0:ℝ) ∈ Ici 0 from mem_Ici.mpr le_rfl) (show z ∈ Ici 0 from hz) hz
  dsimp [f] at h
  rw [exp_zero] at h
  apply le_of_mul_le_mul_right _ (exp_pos z)
  rw [← exp_add,show -z-z^2/2+z=-(z^2)/2 by ring]
  linarith only [h,add_one_le_exp (-(z^2)/2)]

private lemma factor_lower {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1/250) :
    exp (-z-101/200*z^2) ≤ 1-z := by
  let u := z+101/200*z^2
  have hu : z ≤ u := by dsimp [u]; nlinarith
  have hu' : 1+z+201/200*z^2 ≤ exp u := by
    have hq := quadratic_le_exp_of_nonneg (hz.trans hu)
    have hs := pow_le_pow_left₀ hz hu 2
    dsimp [u] at *
    linarith only [hq,hs]
  apply le_of_mul_le_mul_right _ (exp_pos u)
  rw [← exp_add, show -z-101/200*z^2+u=0 by dsimp [u]; ring,exp_zero]
  apply le_trans _ (mul_le_mul_of_nonneg_left hu' (show 0 ≤ 1-z by linarith))
  have he := mul_nonneg (show 0 ≤ 1/200-201/200*z by linarith) (sq_nonneg z)
  linarith only [he]

namespace Scaled
variable {n : ℕ} {a b s : ℝ} (p : Scaled n a b s)
include p

theorem ap : 0 < a := p.bp.trans_le p.ba

theorem a_le : a ≤ 1/100000 := by
  apply le_of_mul_le_mul_left _ p.ap
  linarith only [p.sm,p.ba]

theorem b_le : b ≤ 1/100000 := p.ba.trans p.a_le

theorem s_ge : 100 ≤ s := by
  by_contra! h
  have h' : s^2 < 100^2 := by nlinarith [p.sp]
  linarith only [p.endpt,mul_lt_mul_of_pos_left h' p.ap,p.a_le]

theorem bound {x : ℝ} (hx : x ∈ Icc (-s) s) : a*x^2 ≤ 1 := by
  have hs : x^2 ≤ s^2 := by nlinarith [hx.1,hx.2]
  exact (mul_le_mul_of_nonneg_left hs p.ap.le).trans_eq p.endpt

theorem nonneg {x : ℝ} (hx : x ∈ Icc (-s) s) : 0 ≤ cap n a b x := by
  have ha := p.bound hx
  have hb := (mul_le_mul_of_nonneg_right p.ba (sq_nonneg x)).trans ha
  exact mul_nonneg (sub_nonneg.mpr ha) (pow_nonneg (sub_nonneg.mpr hb) _)

theorem upper {x : ℝ} (hx : x ∈ Icc (-s) s) :
    cap n a b x ≤ exp (-(x^2) - b*x^4/2) := by
  have hb := (mul_le_mul_of_nonneg_right p.ba (sq_nonneg x)).trans (p.bound hx)
  have hh := mul_le_mul (factor_upper (mul_nonneg p.ap.le (sq_nonneg x)))
    (pow_le_pow_left₀ (sub_nonneg.mpr hb)
      (factor_upper (mul_nonneg p.bp.le (sq_nonneg x))) n)
    (pow_nonneg (sub_nonneg.mpr hb) _) (exp_pos _).le
  rw [← exp_nat_mul,← exp_add] at hh
  apply hh.trans
  rw [exp_le_exp]
  have he : b ≤ a^2+n*b^2 := by
    linarith only [mul_nonneg p.ap.le (sub_nonneg.mpr p.ba),congrArg (fun y : ℝ => y*b) p.norm]
  linarith only [mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ x^4),
    congrArg (fun y : ℝ => y*x^2) p.norm]

theorem gaussian {x : ℝ} (hx : x ∈ Icc (-s) s) : cap n a b x ≤ g x :=
  (p.upper hx).trans (exp_le_exp.mpr (sub_le_self _ (div_nonneg
    (mul_nonneg p.bp.le (by positivity)) (by norm_num))))

theorem lower {x : ℝ} (hx : b*x^4 ≤ 1) :
    exp (-(x^2)-51/100*b*x^4) ≤ cap n a b x := by
  have hax : a*x^2 ≤ 1/250 := by
    have ha := mul_le_mul_of_nonneg_right p.sm (by positivity : 0 ≤ x^4)
    nlinarith only [ha,hx,sq_nonneg (a*x^2-1/250)]
  have hbx := (mul_le_mul_of_nonneg_right p.ba (sq_nonneg x)).trans hax
  have hh := mul_le_mul (factor_lower (mul_nonneg p.ap.le (sq_nonneg x)) hax)
    (pow_le_pow_left₀ (exp_pos _).le (factor_lower (mul_nonneg p.bp.le (sq_nonneg x)) hbx) n)
    (pow_nonneg (exp_pos _).le _) (by linarith only [hax])
  rw [← exp_nat_mul,← exp_add] at hh
  apply le_trans _ hh
  rw [exp_le_exp]
  have he : 101/200*(a^2+n*b^2) ≤ 51/100*b := by
    linarith only [p.sm, mul_nonneg p.ap.le p.bp.le,p.bp,congrArg (fun y : ℝ => y*b) p.norm]
  linarith only [mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ x^4),
    congrArg (fun y : ℝ => y*x^2) p.norm]

theorem lower_poly {x : ℝ} (hx : x ∈ Icc (-s) s) :
    g x - b*(x^4*g x) ≤ cap n a b x := by
  rcases le_total (b*x^4) 1 with h|h
  · apply le_trans _ (p.lower h)
    rw [sub_eq_add_neg (-(x^2)),exp_add]
    have hm := mul_le_mul_of_nonneg_left (add_one_le_exp (-(51/100*b*x^4))) (g_pos x).le
    have he := mul_nonneg (mul_nonneg p.bp.le (by positivity : 0 ≤ x^4)) (g_pos x).le
    unfold g at *
    linarith only [hm,he]
  · exact le_trans (by linarith only [mul_le_mul_of_nonneg_right h (g_pos x).le]) (p.nonneg hx)

theorem upper_poly {x : ℝ} (hx : x ∈ Icc (-s) s) :
    cap n a b x ≤ (g x-b/2*(x^4*g x))+b^2/4*(x^8*g x) := by
  let v := b*x^4/2
  have hv : 0 ≤ v := div_nonneg (mul_nonneg p.bp.le (by positivity)) (by norm_num)
  have he : exp (-v) ≤ 1-v+v^2 := by
    have hv' : 0 ≤ 1-v+v^2 := by nlinarith [sq_nonneg (v-1/2)]
    apply le_of_mul_le_mul_right _ (exp_pos v)
    rw [← exp_add,neg_add_cancel,exp_zero]
    apply le_trans _ (mul_le_mul_of_nonneg_left (add_one_le_exp v) hv')
    linarith only [pow_nonneg hv 3]
  apply (p.upper hx).trans
  rw [sub_eq_add_neg (-(x^2)),exp_add]
  apply (mul_le_mul_of_nonneg_left he (g_pos x).le).trans
  dsimp [v,g]
  exact le_of_eq (by ring)

theorem shrink_bounds : 0 < shrink b ∧ shrink b ≤ 1 := by
  unfold shrink
  constructor <;> linarith only [p.bp,p.b_le]

theorem supports {t w : ℝ} (c : Contact t w) {x : ℝ} (hx : x ∈ Icc (0:ℝ) w) :
    1-x/w ≤ cap n a b (shrink b*x) := by
  let y := shrink b*x
  have hy : 0 ≤ y := mul_nonneg p.shrink_bounds.1.le hx.1
  have hxy : y ≤ x := mul_le_of_le_one_left hx.1 p.shrink_bounds.2
  have hy' : y ≤ 2 := by linarith only [hxy,hx.2,c.top]
  have h₄ : y^4 ≤ 16 := by linarith only [pow_le_pow_left₀ hy hy' 4]
  have hr : b*y^4 ≤ 1 := by linarith only [mul_le_mul_of_nonneg_left h₄ p.bp.le,p.b_le]
  apply le_trans _ (p.lower hr)
  rcases le_total x (6/5) with hh|hh
  · apply (c.below _ ⟨hx.1,hh⟩).trans
    apply exp_le_exp.mpr
    have hx' : x^2 ≤ 36/25 := by nlinarith [hx.1]
    have ha : y^4 ≤ (36/25)*x^2 := by
      have hz := pow_le_pow_left₀ hy hxy 2
      linarith only [mul_le_mul_of_nonneg_left (hz.trans hx') (sq_nonneg y),hz]
    have hb : shrink b^2 ≤ 1-739/1000*b := by
      unfold shrink
      linarith only [mul_le_mul_of_nonneg_left p.b_le p.bp.le,p.bp]
    rw [show y^2 = shrink b^2*x^2 by dsimp [y];ring]
    linarith only [mul_le_mul_of_nonneg_left ha p.bp.le,
      mul_le_mul_of_nonneg_right hb (sq_nonneg x),mul_nonneg p.bp.le (sq_nonneg x)]
  · have hd : -(x^2)-1/10000 ≤ -(y^2)-51/100*b*y^4 := by
      linarith only [pow_le_pow_left₀ hy hxy 2,mul_le_mul_of_nonneg_left h₄ p.bp.le,p.b_le]
    apply le_trans _ (exp_le_exp.mpr hd)
    rw [sub_eq_add_neg (-(x^2)),exp_add]
    have he := mul_le_mul_of_nonneg_left (add_one_le_exp (-(1/10000:ℝ))) (g_pos x).le
    have hp := c.gap x ⟨hh,hx.2⟩
    have hg := g_le x
    unfold g at hp he hg
    linarith only [he,hp,hg]

end Scaled
end Lobe.Fixed
end

/-!
# Area comparison on a finite interval

Only the fourth and eighth moments are needed. We keep the normalizing
Gaussian integral on the same finite interval, avoiding any limit theorem
for improper integrals.
-/

noncomputable section
namespace Lobe.Fixed
open Set Real intervalIntegral

def mass (f : ℝ → ℝ) (s : ℝ) := ∫ x in -s..s, f x
def moment (k : ℕ) (s : ℝ) := mass (fun x => x^k*g x) s

lemma gc : Continuous g := by unfold g; fun_prop

lemma mc (k : ℕ) : Continuous fun x : ℝ => x^k*g x :=
  (continuous_id.pow _).mul gc

theorem mass_mono {s t : ℝ} (hs : 0 ≤ s) (ht : s ≤ t) : mass g s ≤ mass g t :=
  integral_mono_interval (neg_le_neg ht) (neg_le_self hs) ht
    (Filter.Eventually.of_forall fun x => (g_pos x).le) (gc.intervalIntegrable _ _)

theorem mass_min {s : ℝ} (hs : 1/2 ≤ s) : (3:ℝ)/4 ≤ mass g s := by
  apply le_trans _ (mass_mono (by norm_num) hs)
  have h : (∫ _x in (-(1/2):ℝ)..1/2, (3:ℝ)/4)=3/4 := by
    rw [intervalIntegral.integral_const,smul_eq_mul];norm_num
  rw [← h]
  apply integral_mono_on (by norm_num) intervalIntegrable_const (gc.intervalIntegrable _ _)
  intro x hx
  have hx' : x^2 ≤ 1/4 := by nlinarith [hx.1,hx.2]
  exact le_trans (by linarith only [hx']) (add_one_le_exp (-(x^2)))

lemma moment_step (k : ℕ) (s : ℝ) :
    (k+1:ℕ)*moment k s-2*moment (k+2) s =
      s^(k+1)*g s-(-s)^(k+1)*g (-s) := by
  let F := fun x : ℝ => x^(k+1)*g x
  let f := fun x : ℝ => ((k+1:ℕ):ℝ)*(x^k*g x)-2*(x^(k+2)*g x)
  have hg (x : ℝ) : HasDerivAt g (-2*x*g x) x := by
    rw [show -2*x*g x = g x*(-(((2:ℕ):ℝ)*x^(2-1:ℕ)*1)) by push_cast; ring]
    exact (((hasDerivAt_id' x).pow 2).neg.exp)
  have hd (x : ℝ) : HasDerivAt F (f x) x := by
    rw [show f x = ((k+1:ℕ):ℝ)*x^(k+1-1)*1*g x+x^(k+1)*(-2*x*g x) by
      dsimp [f]
      ring]
    exact (((hasDerivAt_id' x).pow (k+1)).mul (hg x))
  have h := integral_eq_sub_of_hasDerivAt (a:=-s) (b:=s) (f:=F) (f':=f)
    (fun x _ => hd x)
    ((((mc k).const_mul _).sub ((mc (k+2)).const_mul _)).intervalIntegrable _ _)
  simp only [f,F,integral_sub ((mc k).const_mul _ |>.intervalIntegrable _ _)
    ((mc (k+2)).const_mul _ |>.intervalIntegrable _ _), integral_const_mul] at h
  exact h

lemma fourth (s : ℝ) :
    moment 4 s = 3/4*mass g s-(s^3+3/2*s)*g s := by
  have h₀ := moment_step 0 s
  have h₂ := moment_step 2 s
  have he : g (-s) = g s := by simp [g]
  have hz : moment 0 s = mass g s := by simp [moment]
  norm_num [he,hz] at h₀ h₂
  linarith only [h₀,h₂]

lemma moments {s : ℝ} (hs : 100 ≤ s) :
    749/1000*mass g s ≤ moment 4 s ∧ moment 4 s ≤ 3/4*mass g s ∧
    moment 8 s ≤ 7*mass g s := by
  have hp : 0 < s := by linarith
  have hM := mass_min (show (1:ℝ)/2 ≤ s by linarith)
  have h₀ : 0 ≤ (s^3+3/2*s)*g s := mul_nonneg (by positivity) (g_pos _).le
  have h₁ : (s^3+3/2*s)*g s ≤ 1/2000 := by
    rw [g,exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
    have hl : (s^2/4)^4 ≤ exp (s^2) := by
      have h := pow_le_pow_left₀ (show 0 ≤ s^2/4 by positivity)
        (show s^2/4 ≤ exp (s^2/4) by linarith only [add_one_le_exp (s^2/4)]) 4
      rw [← exp_nat_mul,show (4:ℕ)*(s^2/4:ℝ)=s^2 by push_cast;ring] at h
      exact h
    have h₅ := pow_le_pow_left₀ (by norm_num) hs 5
    have h₂ := pow_le_pow_left₀ (by norm_num) hs 2
    linarith only [hl,mul_le_mul_of_nonneg_right h₅ (pow_nonneg hp.le 3),
      mul_le_mul_of_nonneg_right h₂ hp.le,hp]
  have he : g (-s) = g s := by simp [g]
  have h₄ := moment_step 4 s
  have h₆ := moment_step 6 s
  norm_num [he] at h₄ h₆
  refine ⟨by linarith only [fourth s,h₁,hM],by linarith only [fourth s,h₀],?_⟩
  linarith only [h₄,h₆,fourth s,h₀,hM,mul_nonneg (pow_nonneg hp.le 5) (g_pos s).le,
    mul_nonneg (pow_nonneg hp.le 7) (g_pos s).le]

lemma cap_cont (n : ℕ) (a b : ℝ) : Continuous (cap n a b) := by unfold cap; fun_prop

theorem Scaled.area {n : ℕ} {a b s : ℝ} (p : Scaled n a b s) :
    (1-b)*mass g s ≤ mass (cap n a b) s ∧
    mass (cap n a b) s ≤ (1-373/1000*b)*mass g s := by
  have mi (k : ℕ) (v : ℝ) := ((mc k).const_mul v).intervalIntegrable (μ:=MeasureTheory.volume) (-s) s
  have gi := gc.intervalIntegrable (μ:=MeasureTheory.volume) (-s) s
  have ci := (cap_cont n a b).intervalIntegrable (μ:=MeasureTheory.volume) (-s) s
  have hs := neg_le_self p.sp.le
  have hM := mass_min (show (1:ℝ)/2 ≤ s by linarith only [p.s_ge])
  obtain ⟨hl,hu,he⟩ := moments p.s_ge
  constructor
  · have h := integral_mono_on hs (gi.sub (mi 4 b)) ci (fun _ hx => p.lower_poly hx)
    rw [integral_sub gi (mi 4 b),integral_const_mul] at h
    change mass g s - b*moment 4 s ≤ mass (cap n a b) s at h
    linarith only [h,mul_le_mul_of_nonneg_left hu p.bp.le,
      mul_nonneg p.bp.le (show 0 ≤ mass g s by linarith only [hM])]
  · have h := integral_mono_on hs ci ((gi.sub (mi 4 (b/2))).add (mi 8 (b^2/4)))
      (fun _ hx => p.upper_poly hx)
    rw [integral_add (gi.sub (mi 4 (b/2))) (mi 8 (b^2/4)),integral_sub gi (mi 4 (b/2)),
      integral_const_mul,integral_const_mul] at h
    change mass (cap n a b) s ≤ mass g s-b/2*moment 4 s+b^2/4*moment 8 s at h
    have hP : 0 ≤ b*mass g s := mul_nonneg p.bp.le (by linarith only [hM])
    linarith only [h,mul_le_mul_of_nonneg_left hl p.bp.le,
      mul_le_mul_of_nonneg_left he (sq_nonneg b),mul_le_mul_of_nonneg_right p.b_le hP,hP]

end Lobe.Fixed
end

/-!
# Existence of an optimizing exponent for every fixed A > 1

A degree bound suffices. At n₀ = ceil(100000 A⁴) compress the Gaussian
tent horizontally by a factor 1 − 0.370 b₀. The normalized area of the
polynomial lobe is at most 1 − 0.373 b₀ times the Gaussian area on the
same interval. Once n exceeds 2000 n₀ even the Gaussian upper bound for
a triangle cannot match this ratio. What remains is a finite union of
compact maximization problems.
-/

noncomputable section
namespace Lobe.Fixed
open Set Real intervalIntegral

def curve (A : ℝ) (n : ℕ) (x : ℝ) := (1-x^2)*(1-(x/A)^2)^n
def den (A : ℝ) (n : ℕ) := mass (curve A n) 1
def score (A : ℝ) (n : ℕ) (p : ℝ × ℝ) := p.1*p.2/den A n

def tents (A : ℝ) (n : ℕ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Icc (0:ℝ) 1 ∧ p.2 ∈ Icc (0:ℝ) 1 ∧
    ∀ t ∈ Icc (0:ℝ) 1, t*p.2 ≤ curve A n ((1-t)*p.1)}

lemma curve_cont (A : ℝ) (n : ℕ) : Continuous (curve A n) := by unfold curve; fun_prop

lemma curve_nonneg {A x : ℝ} (hA : 1 < A) (n : ℕ) (hx : x ∈ Icc (-1:ℝ) 1) :
    0 ≤ curve A n x := by
  have ha : 0 < A := by linarith
  have hi : x^2 ≤ 1 := by nlinarith [hx.1,hx.2]
  have hj : (x/A)^2 ≤ 1 := by
    rw [div_pow,div_le_iff₀ (sq_pos_of_pos ha)]
    nlinarith
  exact mul_nonneg (sub_nonneg.mpr hi) (pow_nonneg (sub_nonneg.mpr hj) _)

lemma den_pos {A : ℝ} (hA : 1 < A) (n : ℕ) : 0 < den A n := by
  apply integral_pos (by norm_num) (curve_cont A n).continuousOn
    (fun _ hx => curve_nonneg hA n ⟨hx.1.le,hx.2⟩)
  exact ⟨0,⟨by norm_num,by norm_num⟩,by simp [curve]⟩

lemma compact_tents (A : ℝ) (n : ℕ) : IsCompact (tents A n) := by
  let T := fun t : ℝ => {p : ℝ × ℝ | t*p.2 ≤ curve A n ((1-t)*p.1)}
  have cl (t : ℝ) : IsClosed (T t) :=
    isClosed_le (by fun_prop) ((curve_cont A n).comp (by fun_prop : Continuous (fun p : ℝ × ℝ => (1-t)*p.1)))
  have he : tents A n = (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) ∩ ⋂ t ∈ Icc (0:ℝ) 1, T t := by
    ext p
    simp only [tents,T,mem_ofPred_eq,mem_inter_iff,mem_prod,mem_iInter,and_assoc]
  rw [he]
  exact (isCompact_Icc.prod isCompact_Icc).inter_right (isClosed_biInter (fun t _ => cl t))

private def dist2 (A : ℝ) (n : ℕ) := A^2+(n:ℝ)
private def smallA (A : ℝ) (n : ℕ) := A^2/dist2 A n
private def smallB (A : ℝ) (n : ℕ) := 1/dist2 A n
private def rad (A : ℝ) (n : ℕ) := √(dist2 A n/A^2)

private lemma scaled {A : ℝ} (hA : 1 < A) {n : ℕ} (hn : 100000*A^4 ≤ n) :
    Scaled n (smallA A n) (smallB A n) (rad A n) := by
  have ha : 0 < A := by linarith
  have hd : 0 < dist2 A n := by unfold dist2;positivity
  unfold smallA smallB rad
  refine ⟨by positivity,div_le_div_of_nonneg_right (by nlinarith) hd.le,?_,?_,
    by positivity,?_⟩
  · field_simp
    unfold dist2
    linarith only [hn,sq_nonneg A]
  · field_simp
    unfold dist2
    ring
  · rw [Real.sq_sqrt (by positivity)]
    field_simp

private lemma scaled_score {A : ℝ} (hA : 1 < A) {n : ℕ}
    (q : Scaled n (smallA A n) (smallB A n) (rad A n)) :
    (∀ x : ℝ, curve A n x = cap n (smallA A n) (smallB A n) (rad A n*x)) ∧
    mass (cap n (smallA A n) (smallB A n)) (rad A n) = rad A n*den A n := by
  have ha : 0 < A := by linarith
  have hd : 0 < dist2 A n := by unfold dist2;positivity
  have hb : smallB A n * (rad A n)^2 = 1/A^2 := by
    unfold smallB rad
    rw [Real.sq_sqrt (by positivity)]
    field_simp
  have he (x : ℝ) : curve A n x = cap n (smallA A n) (smallB A n) (rad A n*x) := by
    unfold curve cap
    rw [mul_pow,← mul_assoc,← mul_assoc,q.endpt,hb,div_pow]
    ring
  refine ⟨he,?_⟩
  unfold den mass
  simp_rw [he]
  rw [← smul_eq_mul,smul_integral_comp_mul_left,mul_neg_one,mul_one]

private lemma compressed {A x w : ℝ} {n : ℕ} (hA : 1 < A)
    (q : Scaled n (smallA A n) (smallB A n) (rad A n)) (c : Contact x w) :
    ∃ z ∈ tents A n, 0 < score A n z ∧
      score A n z = (shrink (smallB A n)*w) /
        mass (cap n (smallA A n) (smallB A n)) (rad A n) := by
  let d := shrink (smallB A n)*w
  let u := d/rad A n
  have hd : 0 < d := mul_pos q.shrink_bounds.1 c.positive
  have hu : 0 < u := div_pos hd q.sp
  have hs : rad A n*u = d := mul_div_cancel₀ _ q.sp.ne'
  have hu' : u ≤ 1 := by
    have hm : d ≤ w := mul_le_of_le_one_left c.positive.le q.shrink_bounds.2
    exact (div_le_one q.sp).2 (by linarith only [hm,c.top,q.s_ge])
  obtain ⟨he,hi⟩ := scaled_score hA q
  refine ⟨(u,1),⟨⟨hu.le,hu'⟩,⟨zero_le_one,le_rfl⟩,?_⟩,div_pos (mul_pos hu one_pos) (den_pos hA _),?_⟩
  · intro t ht
    change t*1 ≤ curve A n ((1-t)*u)
    have hc : (1-t)*w ∈ Icc 0 w := ⟨mul_nonneg (sub_nonneg.mpr ht.2) c.positive.le,
      mul_le_of_le_one_left c.positive.le (sub_le_self _ ht.1)⟩
    rw [he,mul_one,mul_left_comm,hs,
      show (1-t)*d = shrink (smallB A n)*((1-t)*w) by dsimp [d];ring]
    simpa only [mul_div_cancel_right₀ _ c.positive.ne', sub_sub_cancel] using q.supports c hc
  · change u*1/den A n = d/_
    rw [hi,mul_one]
    dsimp [u]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring

private lemma gaussian_bound {A x w : ℝ} {n : ℕ} (hA : 1 < A)
    (q : Scaled n (smallA A n) (smallB A n) (rad A n)) (c : Contact x w)
    {z : ℝ × ℝ} (hz : z ∈ tents A n) :
    score A n z ≤ w / mass (cap n (smallA A n) (smallB A n)) (rad A n) := by
  obtain ⟨he,hi⟩ := scaled_score hA q
  let d := rad A n*z.1
  have hd : 0 ≤ d := mul_nonneg q.sp.le hz.1.1
  have hd' : d ≤ rad A n := mul_le_of_le_one_right q.sp.le hz.1.2
  have hv := hz.2.2 (g x) ⟨(g_pos _).le,g_le _⟩
  have ht : (1-g x)*d ∈ Icc (-(rad A n)) (rad A n) :=
    ⟨(neg_nonpos.mpr q.sp.le).trans (mul_nonneg (sub_nonneg.mpr (g_le _)) hd),
      (mul_le_of_le_one_left hd (sub_le_self _ (g_pos _).le)).trans hd'⟩
  rw [he,mul_left_comm] at hv
  have hm := c.section_bound hz.2.1.2 hd (hv.trans (q.gaussian ht))
  rw [score,hi,div_le_div_iff₀ (den_pos hA n) (mul_pos q.sp (den_pos hA n))]
  dsimp [d] at hm
  linarith only [mul_le_mul_of_nonneg_right hm (den_pos hA n).le]

private lemma two_scales {n k : ℕ} {a b s a' b' s' : ℝ}
    (p : Scaled k a b s) (q : Scaled n a' b' s') (hs : s ≤ s') (hb : 1000*b' ≤ b)
    {w : ℝ} (hw : 0 < w) :
    w / mass (cap n a' b') s' < (shrink b*w) / mass (cap k a b) s := by
  have hm := mass_mono p.sp.le hs
  have hp : 0 < mass g s :=
    lt_of_lt_of_le (by norm_num) (mass_min (show (1:ℝ)/2 ≤ s by linarith only [p.s_ge]))
  have hq : 0 < 1-b' := by linarith only [q.b_le]
  have h₁ := (mul_pos (show 0 < 1-b by linarith only [p.b_le]) hp).trans_le p.area.1
  have h₂ := (mul_pos hq (hp.trans_le hm)).trans_le q.area.1
  have h₃ : 1-373/1000*b < shrink b*(1-b') := by
    unfold shrink
    linarith only [hb,p.bp,mul_nonneg p.bp.le q.bp.le]
  have he : mass (cap k a b) s < shrink b*mass (cap n a' b') s' := by
    apply lt_of_le_of_lt p.area.2
    apply (mul_lt_mul_of_pos_right h₃ hp).trans_le
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hm hq.le).trans q.area.1)
      p.shrink_bounds.1.le
  rw [div_lt_div_iff₀ h₂ h₁]
  linarith only [mul_lt_mul_of_pos_left he hw]

def threshold (A : ℝ) := ⌈100000*A^4⌉₊

lemma threshold_pos {A : ℝ} (hA : 1 < A) : 0 < threshold A := by
  have ha : 0 < A := by linarith
  exact Nat.ceil_pos.mpr (by positivity)

/-- A concrete, positive competitor beats every exponent above the cutoff. -/
theorem tail {A : ℝ} (hA : 1 < A) :
    ∃ z ∈ tents A (threshold A), 0 < score A (threshold A) z ∧
    ∀ n : ℕ, 2000*threshold A < n → ∀ p ∈ tents A n, score A n p < score A (threshold A) z := by
  obtain ⟨x,w,c⟩ := contact_exists
  let k := threshold A
  have hk : 100000*A^4 ≤ (k:ℝ) := Nat.le_ceil _
  have q := scaled hA hk
  obtain ⟨z,hz,hp,he⟩ := compressed hA q c
  refine ⟨z,hz,hp,?_⟩
  intro n hn p h
  have hn' : 2000*(k:ℝ) < (n:ℝ) := by exact_mod_cast hn
  have ha : 0 < A := by linarith
  have hka : A^2 ≤ (k:ℝ) := by
    have hai : 1 ≤ A^2 := by nlinarith
    have hj := mul_le_mul_of_nonneg_left hai (sq_nonneg A)
    linarith only [hk,hj,sq_nonneg A]
  have hkn : (k:ℝ) ≤ n := by linarith only [hn',hka,sq_nonneg A]
  have r := scaled hA (hk.trans hkn)
  have hs : rad A k ≤ rad A n := Real.sqrt_le_sqrt
    (div_le_div_of_nonneg_right (add_le_add_right hkn _) (sq_nonneg A))
  have hb : 1000*smallB A n ≤ smallB A k := by
    have hd : 0 < dist2 A n := by unfold dist2;positivity
    have hd' : 0 < dist2 A k := by unfold dist2;positivity
    unfold smallB
    field_simp
    unfold dist2
    linarith only [hka,hn',sq_nonneg A]
  rw [he]
  exact (gaussian_bound hA r c h).trans_lt (two_scales q r hs hb c.positive)

def bestSet (A : ℝ) := ⋃ n ∈ Icc 1 (2000*threshold A), score A n '' tents A n

theorem best {A : ℝ} (hA : 1 < A) :
    ∃ n : ℕ, n ∈ Icc 1 (2000*threshold A) ∧ ∃ z ∈ tents A n,
      0 < z.1 ∧ 0 < z.2 ∧ ∀ m : ℕ, 0 < m → ∀ p ∈ tents A m, score A m p ≤ score A n z := by
  obtain ⟨z,hz,hz',ht⟩ := tail hA
  have hk := threshold_pos hA
  have hc : IsCompact (bestSet A) := by
    apply (finite_Icc _ _).isCompact_biUnion
    intro n _
    exact (compact_tents A n).image (by unfold score;fun_prop)
  have hm : score A (threshold A) z ∈ bestSet A := by
    exact mem_biUnion (show threshold A ∈ Icc 1 (2000*threshold A) from ⟨hk,by omega⟩)
      (mem_image_of_mem _ hz)
  obtain ⟨r,hr,hmax⟩ := hc.exists_isMaxOn ⟨_,hm⟩ continuousOn_id
  have hp : 0 < r := hz'.trans_le (hmax hm)
  unfold bestSet at hr
  obtain ⟨n,hn,v,hv,rfl⟩ := mem_iUnion₂.mp hr
  have hv' : 0 < v.1*v.2 := pos_of_mul_pos_left
    (show 0 < v.1*v.2*(den A n)⁻¹ by rw [← div_eq_mul_inv];exact hp) (inv_nonneg.mpr (den_pos hA n).le)
  refine ⟨n,hn,v,hv,pos_of_mul_pos_left hv' hv.2.1.1,pos_of_mul_pos_right hv' hv.1.1,?_⟩
  intro m hm' p h
  rcases le_or_gt m (2000*threshold A) with hu|hu
  · exact hmax (show score A m p ∈ bestSet A from mem_biUnion
      (show m ∈ Icc 1 (2000*threshold A) from ⟨hm',hu⟩) (mem_image_of_mem _ h))
  · exact (ht m hu p h).le.trans (hmax hm)

end Lobe.Fixed
end

/-!
# Choosing the actual maximizing integer and triangle

Centering every horizontal slice preserves its length and only reduces the
largest absolute abscissa. Thus the same optimization describes the two
sloping edges in the platform formulation and the filled triangle of the
original question, including triangles whose apex overhangs the base.
-/

noncomputable section
namespace Lobe.Fixed
open Set Real MeasureTheory Filter
open Lobe.Dual.Plane (band area_band triangle area_triangle)
open OMA.S_mo_441947 (family familyRatios)
open scoped Topology

lemma decreasing {A x y : ℝ} (hA : 1 < A) (n : ℕ) (hy : y ∈ Icc (-1:ℝ) 1)
    (hxy : |x| ≤ |y|) : curve A n y ≤ curve A n x := by
  have ha : 0 < A := by linarith
  have hy₂ : y^2 ≤ 1 := by nlinarith [hy.1,hy.2]
  have hx₂ : x^2 ≤ y^2 := sq_le_sq.mpr hxy
  have hi : (y/A)^2 ≤ 1 := by
    rw [div_pow,div_le_iff₀ (sq_pos_of_pos ha)]
    nlinarith
  have hj : (x/A)^2 ≤ (y/A)^2 := by
    rw [div_pow,div_pow]
    exact div_le_div_of_nonneg_right hx₂ (sq_nonneg A)
  exact mul_le_mul (sub_le_sub_left hx₂ _)
    (pow_le_pow_left₀ (sub_nonneg.mpr hi) (sub_le_sub_left hj _) _)
    (pow_nonneg (sub_nonneg.mpr hi) _) (sub_nonneg.mpr (hx₂.trans hy₂))

private lemma middle {A l u a h : ℝ} {n : ℕ} (hA : 1 < A)
    (hl : -1 ≤ l) (hu : u ≤ 1) (hlu : l < u) (hh : 0 < h)
    (h₁ : ∀ t ∈ Icc (0:ℝ) 1, (1-t)*l+t*a ∈ Icc (-1:ℝ) 1 ∧
      t*h ≤ curve A n ((1-t)*l+t*a))
    (h₂ : ∀ t ∈ Icc (0:ℝ) 1, (1-t)*u+t*a ∈ Icc (-1:ℝ) 1 ∧
      t*h ≤ curve A n ((1-t)*u+t*a)) :
    ((u-l)/2,h) ∈ tents A n := by
  have hz := h₁ 1 ⟨zero_le_one,le_rfl⟩
  have ht := decreasing hA n hz.1 (x:=0) (by simp)
  have hh' := hz.2.trans ht
  norm_num [curve] at hh'
  refine ⟨⟨by change 0 ≤ (u-l)/2;linarith,by change (u-l)/2 ≤ 1;linarith⟩,⟨hh.le,hh'⟩,?_⟩
  intro t ht
  let r := (1-t)*((u-l)/2)
  let y := (1-t)*l+t*a
  let z := (1-t)*u+t*a
  have hr : 0 ≤ r := mul_nonneg (sub_nonneg.mpr ht.2) (by linarith)
  have he : z-y=2*r := by dsimp [r,y,z];ring
  rcases le_total r z with h|h
  · exact (h₂ t ht).2.trans (decreasing hA n (h₂ t ht).1
      ((abs_of_nonneg hr).le.trans (h.trans (le_abs_self z))))
  · have h' : r ≤ -y := by linarith only [he,h]
    exact (h₁ t ht).2.trans (decreasing hA n (h₁ t ht).1
      ((abs_of_nonneg hr).le.trans (h'.trans (neg_le_abs y))))

private lemma centered_section {A : ℝ} {n : ℕ} (hA : 1 < A) {z : ℝ × ℝ}
    (hz : z ∈ tents A n) {v t : ℝ} (hv : v ∈ Icc (-z.1) z.1) (ht : t ∈ Icc (0:ℝ) 1) :
    (1-t)*v ∈ Icc (-1:ℝ) 1 ∧ t*z.2 ≤ curve A n ((1-t)*v) := by
  have ht' := sub_nonneg.mpr ht.2
  have hu : (1-t)*z.1 ≤ 1 := (mul_le_of_le_one_left hz.1.1 (sub_le_self _ ht.1)).trans hz.1.2
  have hp := mul_nonneg ht' hz.1.1
  have hr : |(1-t)*v| ≤ (1-t)*z.1 := by
    rw [abs_mul,abs_of_nonneg ht']
    exact mul_le_mul_of_nonneg_left (abs_le.mpr hv) ht'
  refine ⟨abs_le.mp (hr.trans hu), (hz.2.2 t ht).trans (decreasing hA n ⟨?_,hu⟩ ?_)⟩
  · linarith
  · rwa [abs_of_nonneg hp]

lemma center_site {A r : ℝ} (hA : 1 < A) (hr : r ∈ familyRatios A) :
    ∃ n : ℕ, 0 < n ∧ ∃ z ∈ tents A n, 0 < z.1 ∧ 0 < z.2 ∧ r = score A n z := by
  obtain ⟨n,l,u,a,h,hn,hl,hlu,hu,ha,hh,h₁,h₂,rfl⟩ := hr
  have hleft : l ∈ Icc (-1:ℝ) 1 := ⟨hl,hlu.le.trans hu⟩
  have hright : u ∈ Icc (-1:ℝ) 1 := ⟨hl.trans hlu.le,hu⟩
  have ha' : a ∈ Icc (-1:ℝ) 1 := ⟨hl.trans ha.1,ha.2.trans hu⟩
  have sub (v : ℝ) (hv : v ∈ Icc (-1:ℝ) 1) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      (1-t)*v+t*a ∈ Icc (-1:ℝ) 1 :=
    convex_Icc (𝕜:=ℝ) _ _ hv ha' (sub_nonneg.mpr ht.2) ht.1 (by ring)
  refine ⟨n,hn,((u-l)/2,h),middle hA hl hu hlu hh
    (fun t ht => ⟨sub _ hleft t ht,h₁ t ht⟩)
    (fun t ht => ⟨sub _ hright t ht,h₂ t ht⟩),?_,hh,?_⟩
  · change 0 < (u-l)/2
    linarith
  · rw [show (u-l)*h/2 = (u-l)/2*h by ring]
    rfl

lemma make_site {A : ℝ} {n : ℕ} (hA : 1 < A) (hn : 0 < n) {z : ℝ × ℝ}
    (hz : z ∈ tents A n) (hw : 0 < z.1) (hh : 0 < z.2) : score A n z ∈ familyRatios A := by
  refine ⟨n,-z.1,z.1,0,z.2,hn,neg_le_neg hz.1.2,neg_lt_self hw,hz.1.2,
    ⟨neg_nonpos.mpr hw.le,hw.le⟩,hh,?_,?_,?_⟩
  · intro t ht
    rw [mul_zero,add_zero]
    exact (centered_section hA hz (left_mem_Icc.mpr (neg_le_self hw.le)) ht).2
  · intro t ht
    rw [mul_zero,add_zero]
    exact hz.2.2 t ht
  · rw [show (z.1 - -z.1)*z.2/2 = z.1*z.2 by ring]
    rfl

/-- The expression in Dan's post, with the exponent and both signs as written there. -/
def posted (A : ℝ) (n : ℕ) (x : ℝ) :=
  (-1:ℝ)^(n-1)*(x^2-1)*((x/A)^2-1)^n

theorem posted_eq (A : ℝ) {n : ℕ} (hn : 0 < n) : posted A n = curve A n := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  funext x
  simp only [posted,curve,Nat.succ_sub_one]
  rw [show (x/A)^2-1= -1*(1-(x/A)^2) by ring,mul_pow,
    pow_succ (-1:ℝ),show x^2-1= -(1-x^2) by ring]
  have hs : (-1:ℝ)^m*(-1)^m = 1 := by rw [← mul_pow];simp
  linear_combination ((1-x^2)*(1-(x/A)^2)^m.succ)*hs

def region (A : ℝ) (n : ℕ) := band (-1) 1 (fun _ => 0) (posted A n)

def planeFamily (A : ℝ) : Set ℝ :=
  {r | ∃ (n : ℕ) (l u a d : ℝ), 0 < n ∧ l < u ∧ d ≠ 0 ∧
    triangle l u a d ⊆ region A n ∧
    r = volume.real (triangle l u a d) / volume.real (region A n)}

lemma region_area {A : ℝ} {n : ℕ} (hA : 1 < A) (hn : 0 < n) :
    volume.real (region A n) = den A n := by
  unfold region
  rw [posted_eq A hn,area_band (by norm_num) continuous_const (curve_cont A n)
    (fun _ hx => curve_nonneg hA n hx)]
  simp [den,mass]

/-- Ratios attainable at a fixed outer zero and a fixed exponent. -/
def slice (A : ℝ) (n : ℕ) : Set ℝ :=
  {r | ∃ l u a d, l < u ∧ d ≠ 0 ∧ triangle l u a d ⊆ region A n ∧
    r = volume.real (triangle l u a d) / volume.real (region A n)}

lemma center_member {A r : ℝ} {n : ℕ} (hA : 1 < A) (hn : 0 < n) (hr : r ∈ slice A n) :
    ∃ z ∈ tents A n, 0 < z.1 ∧ 0 < z.2 ∧ r = score A n z := by
  obtain ⟨l,u,a,d,hlu,hd,hi,rfl⟩ := hr
  have he (v : ℝ) (hv : v ∈ Icc l u) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      (1-t)*v+t*a ∈ Icc (-1:ℝ) 1 ∧ t*d ∈ Icc 0 (curve A n ((1-t)*v+t*a)) := by
    have h := hi (show ((1-t)*v+t*a,t*d) ∈ triangle l u a d from ⟨v,hv,t,ht,rfl⟩)
    unfold region at h
    rwa [posted_eq A hn] at h
  have hl := he l ⟨le_rfl,hlu.le⟩
  have hu := he u ⟨hlu.le,le_rfl⟩
  have hl' : -1 ≤ l := by simpa using (hl 0 ⟨le_rfl,zero_le_one⟩).1.1
  have hu' : u ≤ 1 := by simpa using (hu 0 ⟨le_rfl,zero_le_one⟩).1.2
  have hd' : 0 < d := lt_of_le_of_ne (by simpa using (hl 1 ⟨zero_le_one,le_rfl⟩).2.1) hd.symm
  have ht := middle (n:=n) (a:=a) hA hl' hu' hlu hd'
    (fun t h => ⟨(hl t h).1,(hl t h).2.2⟩) (fun t h => ⟨(hu t h).1,(hu t h).2.2⟩)
  refine ⟨_,ht,?_,hd',?_⟩
  · change 0 < (u-l)/2
    linarith
  · rw [area_triangle hlu.le hd,abs_of_pos hd',region_area hA hn,
      show (u-l)*d/2=(u-l)/2*d by ring]
    rfl

lemma center_plane {A r : ℝ} (hA : 1 < A) (hr : r ∈ planeFamily A) :
    ∃ n : ℕ, 0 < n ∧ ∃ z ∈ tents A n, 0 < z.1 ∧ 0 < z.2 ∧ r = score A n z := by
  obtain ⟨n,l,u,a,d,hn,hlu,hd,hi,hr⟩ := hr
  exact ⟨n,hn,center_member hA hn ⟨l,u,a,d,hlu,hd,hi,hr⟩⟩

lemma make_plane {A : ℝ} {n : ℕ} (hA : 1 < A) (hn : 0 < n) {z : ℝ × ℝ}
    (hz : z ∈ tents A n) (hw : 0 < z.1) (hh : 0 < z.2) :
    triangle (-z.1) z.1 0 z.2 ⊆ region A n ∧
    score A n z = volume.real (triangle (-z.1) z.1 0 z.2) / volume.real (region A n) := by
  constructor
  · rintro _ ⟨v,hv,t,ht,rfl⟩
    obtain ⟨hl,hu⟩ := centered_section hA hz hv ht
    unfold region
    rw [posted_eq A hn,mul_zero,add_zero]
    exact ⟨hl,mul_nonneg ht.1 hh.le,hu⟩
  · rw [area_triangle (neg_le_self hw.le) hh.ne',abs_of_pos hh, region_area hA hn,
      show (z.1 - -z.1)*z.2/2=z.1*z.2 by ring]
    rfl

/-- Equality of the full sets of attained ratios, for each fixed outer root. -/
theorem same_family {A : ℝ} (hA : 1 < A) : planeFamily A = familyRatios A := by
  ext r
  constructor
  · intro h
    obtain ⟨n,hn,z,hz,hw,hh,rfl⟩ := center_plane hA h
    exact make_site hA hn hz hw hh
  · intro h
    obtain ⟨n,hn,z,hz,hw,hh,rfl⟩ := center_site hA h
    obtain ⟨hi,he⟩ := make_plane hA hn hz hw hh
    exact ⟨n,-z.1,z.1,0,z.2,hn,neg_lt_self hw,hh.ne',hi,he⟩

/-- The integer and the triangle can be chosen to realize the supremum. -/
theorem maximum {A : ℝ} (hA : 1 < A) :
    ∃ (n : ℕ) (w h : ℝ), 0 < n ∧ n ≤ 2000 * ⌈100000*A^4⌉₊ ∧ 0 < w ∧ 0 < h ∧
    triangle (-w) w 0 h ⊆ region A n ∧
    IsGreatest (planeFamily A) (volume.real (triangle (-w) w 0 h) / volume.real (region A n)) := by
  obtain ⟨n,hn,z,hz,hw,hh,hm⟩ := best hA
  obtain ⟨hi,he⟩ := make_plane hA hn.1 hz hw hh
  refine ⟨n,z.1,z.2,hn.1,hn.2,hw,hh,hi,
    ⟨n,-z.1,z.1,0,z.2,hn.1,neg_lt_self hw,hh.ne',hi,rfl⟩,?_⟩
  intro r hr
  obtain ⟨m,hmp,p,hp,_,_,rfl⟩ := center_plane hA hr
  rw [← he]
  exact hm m hmp p hp

theorem site_maximum {A : ℝ} (hA : 1 < A) : IsGreatest (familyRatios A) (sSup (familyRatios A)) := by
  obtain ⟨_,_,_,_,_,_,_,_,hm⟩ := maximum hA
  rw [← same_family hA,hm.csSup_eq]
  exact hm

open Polynomial
open scoped Polynomial

lemma curve_poly (A : ℝ) (n : ℕ) :
    ∃ P : ℝ[X], P.Splits ∧ ∀ x, P.eval x = curve A n x := by
  let P : ℝ[X] := (1-X)*(1+X) * ((1-C (1/A)*X)*(1+C (1/A)*X))^n
  have hsplits : P.Splits := by
    have hm (c : ℝ) : (1-C c*X : ℝ[X]).Splits := by
      apply Splits.of_natDegree_le_one
      compute_degree
    have hp (c : ℝ) : (1+C c*X : ℝ[X]).Splits := by
      apply Splits.of_natDegree_le_one
      compute_degree
    have h₁ := (hm 1).mul (hp 1)
    simp only [map_one,one_mul] at h₁
    exact h₁.mul (((hm (1/A)).mul (hp (1/A))).pow n)
  have eP (x : ℝ) : P.eval x = curve A n x := by
    simp only [P,curve,eval_mul,eval_sub,eval_add,eval_one,eval_C,eval_X,eval_pow]
    rw [show (1-x)*(1+x) = 1-x^2 by ring,show (1-1/A*x)*(1+1/A*x) = 1-(x/A)^2 by ring]
  exact ⟨P,hsplits,eP⟩

lemma curve_pos {A x : ℝ} (hA : 1 < A) (n : ℕ) (hx : x ∈ Ioo (-1:ℝ) 1) :
    0 < curve A n x := by
  have ha : 0 < A := by linarith
  have hi : x^2 < 1 := by nlinarith [hx.1,hx.2]
  have hj : (x/A)^2 < 1 := by
    rw [div_pow,div_lt_iff₀ (sq_pos_of_pos ha)]
    nlinarith
  exact mul_pos (sub_pos.mpr hi) (pow_pos (sub_pos.mpr hj) n)

theorem plane_subset {A : ℝ} (hA : 1 < A) : planeFamily A ⊆ Lobe.Dual.Plane.ratios := by
  intro r hr
  obtain ⟨n,l,u,a,d,hn,hlu,hd,hi,rfl⟩ := hr
  obtain ⟨P,hsplits,eP⟩ := curve_poly A n
  have eg : region A n = Lobe.Dual.Plane.lobe P (-1) 1 := by
    unfold region Lobe.Dual.Plane.lobe
    rw [posted_eq A hn]
    ext p
    simp only [band,mem_ofPred_eq,eP]
    constructor
    · intro hp
      have he := curve_nonneg hA n hp.1
      rw [min_eq_left he,max_eq_right he]
      exact hp
    · intro hp
      have he := curve_nonneg hA n hp.1
      rw [min_eq_left he,max_eq_right he] at hp
      exact hp
  refine ⟨P,-1,1,l,u,a,d,hsplits,?_,?_,?_,hlu,hd,eg ▸ hi,by rw [eg]⟩
  · simp [eP,curve]
  · simp [eP,curve]
  · intro x hx
    rw [eP]
    exact (curve_pos hA n hx).ne'

theorem answer :
    (∀ A : ℝ, 1 < A → IsGreatest (planeFamily A) (sSup (planeFamily A))) ∧
    (∀ A : ℝ, 1 < A → sSup (planeFamily A) < sSup Lobe.Dual.Plane.ratios) ∧
    Tendsto (fun A => sSup (planeFamily A)) atTop (𝓝 (sSup Lobe.Dual.Plane.ratios)) := by
  have att (A : ℝ) (hA : 1 < A) : IsGreatest (planeFamily A) (sSup (planeFamily A)) := by
    rw [same_family hA]
    exact site_maximum hA
  refine ⟨att,?_,?_⟩
  · intro A hA
    have he := plane_subset hA (att A hA).1
    rw [Lobe.Dual.Plane.same_ratios] at he ⊢
    exact Lobe.Dual.Geometry.strict he
  · apply Lobe.Dual.Plane.answer.2.2.2.congr'
    filter_upwards [eventually_gt_atTop (1:ℝ)] with A hA
    rw [same_family hA]

end Lobe.Fixed
end
