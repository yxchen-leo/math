module

public import Mathlib

-- Reorganized for Lean 4.35.0. See NOTICE for sources and credits.

@[expose] public section

/-!
# Triangles inscribed in a lobe of a real-rooted polynomial

Source: https://mathoverflow.net/questions/441947
Credit: @strickvl

The global supremum is taken after the affine normalization sending the two
base endpoints to -1 and 1 and the height to 1. An overhanging apex can first
be included in the base by extending the base to its vertical projection.
For the proposed extremizing family the roots defining the lobe stay at ±1
and the inscribed triangle is free to vary.
-/
namespace OMA.S_mo_441947

open Set Filter Polynomial
open scoped Interval Topology Polynomial

noncomputable def shoulder (w s : ℝ) : ℝ := if 0 < w then max 0 (1 - s / w) else 0

noncomputable def ratios : Set ℝ :=
  {r | ∃ (p : ℝ[X]) (a L U : ℝ), p.Splits ∧ a ∈ Icc (-1 : ℝ) 1 ∧ L ≤ -1 ∧ 1 ≤ U ∧
    p.eval L = 0 ∧ p.eval U = 0 ∧ (∀ x ∈ Ioo L U, 0 < p.eval x) ∧ 1 ≤ p.eval a ∧
    (∀ s ∈ Icc 0 (a-L), shoulder (a+1) s ≤ p.eval (a-s)) ∧
    (∀ s ∈ Icc 0 (U-a), shoulder (1-a) s ≤ p.eval (a+s)) ∧
    r = 1 / (∫ x in L..U, p.eval x)}

noncomputable def family (A : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  (1 - x^2) * (1 - (x/A)^2)^n

noncomputable def familyRatios (A : ℝ) : Set ℝ :=
  {r | ∃ (n : ℕ) (l u a h : ℝ), 0 < n ∧ -1 ≤ l ∧ l < u ∧ u ≤ 1 ∧ a ∈ Icc l u ∧ 0 < h ∧
    (∀ t ∈ Icc (0 : ℝ) 1, t*h ≤ family A n ((1-t)*l+t*a)) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, t*h ≤ family A n ((1-t)*u+t*a)) ∧
    r = ((u-l)*h/2)/(∫ x in (-1:ℝ)..1, family A n x)}

def FullStatement : Prop := sSup ratios < 1 ∧
    Tendsto (fun A => sSup (familyRatios A)) atTop (𝓝 (sSup ratios))

end OMA.S_mo_441947


-- Credit: @yxchen-leo with Codex (GPT-6).
-- Source: https://mathoverflow.net/questions/441947
-- The affine inclusion and Gaussian approximation use work by other
-- contributors. The comparisons and attributions are detailed below.

/-!
# The sharp triangle-to-lobe area ratio (MO 441947)

For the affine normalization in the statement the supremum is W/J, between
0.895530951208 and 0.895530951210. Here J is the area under the kernel
(1-x²) exp(-D x²) on [-1,1]. The parameter D and the contact point T are
chosen by the two contact equations and the second moment identity.

* For the lower bound, transfer the centered tent from this kernel to the
  polynomial family. The affine change of variables is adapted from
  @bigdegenenergy (#256823). The transfer argument is adapted from
  @para1lel (#261786), building on @ordinarybob (note 2398627).
* Earlier work by Zinc-acetate on even lobes (notes 1020063 and 1021684)
  and the contact analysis of yuka30240 (notes 2510500 to 2510507) helped
  identify the sharp comparison. The proof here directly handles arbitrary
  asymmetric configurations without reducing the number of distinct roots.
* For the upper bound, normalize an inner interval of a lobe and factor the
  polynomial. Its logarithm is a sum of elementary concave functions. Test
  these against a cubic squared times the kernel. A three-node rule, with
  a tangent at the middle node, leads to the bound in `gain_suffices`.
* The central region, which contains equality, uses a quadratic form with
  rigorously bounded remainders. The other regions use the finite cover in
  `Survey`. The kernel checks all bounds and all subdivisions. The data
  contain no assumed values of integrals, derivatives, or minima.

See `Lobe.Dual.compare_lobe` for the bound on a single polynomial and
`Lobe.Dual.sharp_value` for the value of the supremum.
-/

namespace Lobe

open Set Filter Polynomial
open OMA.S_mo_441947 (shoulder ratios family familyRatios)
open scoped Interval Topology Polynomial

/-- Convert an interpolated edge bound into a bound by the truncated shoulder. -/
private lemma shoulder_from_edge {w v : ℝ} {f : ℝ → ℝ}
    (hn : ∀ s ∈ Icc 0 v, 0 ≤ f s) (he : ∀ t ∈ Icc (0 : ℝ) 1, t ≤ f ((1-t)*w)) :
    ∀ s ∈ Icc 0 v, shoulder w s ≤ f s := by
  intro s hs
  by_cases hw : 0 < w
  · rw [shoulder, ite_eq_left hw, max_le_iff]
    refine ⟨hn s hs, ?_⟩
    by_cases hsw : s ≤ w
    · have hdiv0 := div_nonneg hs.1 hw.le
      have hdiv1 : s/w ≤ 1 := (div_le_iff₀ hw).2 (by simpa using hsw)
      have hh := he (1-s/w) ⟨by linarith, by linarith⟩
      have hx : (1-(1-s/w))*w = s := by field_simp; ring
      rwa [hx] at hh
    · have hh : 1 ≤ s/w := (le_div_iff₀ hw).2 (by simpa using (le_of_not_ge hsw))
      exact (sub_nonpos.mpr hh).trans (hn s hs)
  · simpa [shoulder, hw] using hn s hs

/-- Affine normalization places every family triangle among the global competitors. -/
lemma family_subset {A : ℝ} (hA : 1 < A) : familyRatios A ⊆ ratios := by
  intro r hr
  obtain ⟨n, l, u, a, h, _, hl, hlu, hu, ha, hh, hleft, hright, rfl⟩ := hr
  let d := (u-l)/2
  let m := (l+u)/2
  have hd : 0 < d := by dsimp [d]; linarith
  let L := (-1-m)/d
  let U := (1-m)/d
  let b := (a-m)/d
  have affine_inv (y : ℝ) : d*((y-m)/d)+m = y := by field_simp; ring
  have eL : d*L+m = -1 := affine_inv _
  have eU : d*U+m = 1 := affine_inv _
  have eb : d*b+m = a := affine_inv _
  have el : d*(-1)+m = l := by dsimp [d, m]; ring
  have eu : d*1+m = u := by dsimp [d, m]; ring
  have hmono : StrictMono (fun z : ℝ => d*z+m) :=
    fun _ _ hxy => add_lt_add_left (mul_lt_mul_of_pos_left hxy hd) _
  have hL : L ≤ -1 := hmono.le_iff_le.mp (show d*L+m ≤ d*(-1)+m by rwa [eL, el])
  have hU : 1 ≤ U := hmono.le_iff_le.mp (show d*1+m ≤ d*U+m by rwa [eu, eU])
  have hb : b ∈ Icc (-1 : ℝ) 1 :=
    ⟨hmono.le_iff_le.mp (show d*(-1)+m ≤ d*b+m by rw [el, eb]; exact ha.1),
      hmono.le_iff_le.mp (show d*b+m ≤ d*1+m by rw [eb, eu]; exact ha.2)⟩
  let Q : ℝ[X] := C d * X + C m
  let P : ℝ[X] := (1-X)*(1+X) * ((1-C (1/A)*X)*(1+C (1/A)*X))^n
  let p : ℝ[X] := C (1/h) * P.comp Q
  have hsplits : P.Splits := by
    have hminus (c : ℝ) : (1 - C c * X : ℝ[X]).Splits := by
      apply Splits.of_natDegree_le_one
      compute_degree
    have hplus (c : ℝ) : (1 + C c * X : ℝ[X]).Splits := by
      apply Splits.of_natDegree_le_one
      compute_degree
    have h₁ := (hminus 1).mul (hplus 1)
    simp only [map_one, one_mul] at h₁
    exact h₁.mul (((hminus (1/A)).mul (hplus (1/A))).pow n)
  have hq : Q.natDegree ≤ 1 := by dsimp [Q]; compute_degree
  have hp : p.Splits := (Splits.C _).mul (hsplits.comp_of_natDegree_le_one hq)
  have eP (x : ℝ) : P.eval x = family A n x := by
    simp only [P, family, eval_mul, eval_sub, eval_add, eval_one, eval_C, eval_X, eval_pow]
    have h₁ : (1-x)*(1+x) = 1-x^2 := by ring
    have h₂ : (1-1/A*x)*(1+1/A*x) = 1-(x/A)^2 := by ring
    rw [h₁, h₂]
  have ep (z : ℝ) : p.eval z = family A n (d*z+m)/h := by
    simp only [p, eval_mul, eval_C, eval_comp, eP, Q, eval_add, eval_X]
    ring
  have hAf : 0 < A := by linarith
  have hfactor (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 1) : 0 < 1-(x/A)^2 := by
    have hs : x/A < 1 := (div_lt_iff₀ hAf).2 (by linarith [hx.2])
    have ht : -1 < x/A := (lt_div_iff₀ hAf).2 (by linarith [hx.1])
    nlinarith only [mul_pos (show 0 < 1-x/A by linarith) (show 0 < 1+x/A by linarith)]
  have hf (z : ℝ) (hz : z ∈ Icc L U) : 0 ≤ p.eval z := by
    have hxl : -1 ≤ d*z+m := eL ▸ hmono.monotone hz.1
    have hxu : d*z+m ≤ 1 := eU ▸ hmono.monotone hz.2
    have hnon : 0 ≤ 1-(d*z+m)^2 := by
      nlinarith only [mul_nonneg (show 0 ≤ 1-(d*z+m) by linarith)
        (show 0 ≤ 1+(d*z+m) by linarith)]
    rw [ep, family]
    exact div_nonneg (mul_nonneg hnon (pow_nonneg (hfactor _ ⟨hxl, hxu⟩).le _)) hh.le
  have hevalL : p.eval L = 0 := by rw [ep, eL]; simp [family]
  have hevalU : p.eval U = 0 := by rw [ep, eU]; simp [family]
  refine ⟨p, b, L, U, hp, hb, hL, hU, hevalL, hevalU, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    have hxl : -1 < d*z+m := eL ▸ hmono hz.1
    have hxu : d*z+m < 1 := eU ▸ hmono hz.2
    have hpos : 0 < 1-(d*z+m)^2 := by
      nlinarith only [mul_pos (show 0 < 1-(d*z+m) by linarith)
        (show 0 < 1+(d*z+m) by linarith)]
    rw [ep, family]
    exact div_pos (mul_pos hpos (pow_pos (hfactor _ ⟨hxl.le, hxu.le⟩) _)) hh
  · rw [ep, eb, le_div_iff₀ hh]
    simpa using hleft 1 ⟨by norm_num, le_rfl⟩
  · apply shoulder_from_edge (f := fun s => p.eval (b-s))
    · intro s hs
      exact hf _ ⟨by linarith [hs.2], by linarith [hb.2, hU, hs.1]⟩
    · intro t ht
      have e : d*(b-(1-t)*(b+1))+m = (1-t)*l+t*a := by
        calc
          _ = (1-t)*(d*(-1)+m)+t*(d*b+m) := by ring
          _ = _ := by rw [el, eb]
      simpa only [ep, e, le_div_iff₀ hh] using hleft t ht
  · apply shoulder_from_edge (f := fun s => p.eval (b+s))
    · intro s hs
      exact hf _ ⟨by linarith [hs.1, hb.1, hL], by linarith [hs.2]⟩
    · intro t ht
      have e : d*(b+(1-t)*(1-b))+m = (1-t)*u+t*a := by
        calc
          _ = (1-t)*(d*1+m)+t*(d*b+m) := by ring
          _ = _ := by rw [eu, eb]
      simpa only [ep, e, le_div_iff₀ hh] using hright t ht
  · simp_rw [ep]
    rw [intervalIntegral.integral_div,
      intervalIntegral.integral_comp_mul_add (family A n) hd.ne' m, eL, eU, smul_eq_mul]
    rw [show (u-l)*h/2 = d*h by dsimp [d]; ring]
    simp only [div_eq_mul_inv, mul_inv_rev, inv_inv, one_mul]
    ring

end Lobe

-- Adapted from @para1lel, PR #261786.
namespace Lobe.Convergence
-- Step mo-441947.R2.H4
-- Credit: @para1lel
-- Thanks to @ordinarybob (note #2398627) for the two-sided exponential comparison.

open Set Filter intervalIntegral OMA.S_mo_441947
open scoped Topology

noncomputable def area (f : ℝ → ℝ) := ∫ x in (-1:ℝ)..1, f x
private def Cap (f : ℝ → ℝ) := Continuous f ∧ ∀ x ∈ Icc (-1:ℝ) 1, 0 ≤ f x
def Triangle (f : ℝ → ℝ) (r l u a h : ℝ) :=
  -1 ≤ l ∧ l < u ∧ u ≤ 1 ∧ a ∈ Icc l u ∧ 0 < h ∧
  (∀ t ∈ Icc (0:ℝ) 1, t*h ≤ f ((1-t)*l+t*a)) ∧
  (∀ t ∈ Icc (0:ℝ) 1, t*h ≤ f ((1-t)*u+t*a)) ∧
  r = ((u-l)*h/2)/area f

noncomputable def bell (c x : ℝ) := (1-x^2)*Real.exp (-c*x^2)
def G : Set ℝ := {r | ∃ c l u a h : ℝ, 0 ≤ c ∧ Triangle (bell c) r l u a h}

private lemma area_subinterval {f : ℝ → ℝ} (hf : Cap f) {l u : ℝ}
    (hl : -1 ≤ l) (hlu : l ≤ u) (hu : u ≤ 1) : (∫ x in l..u, f x) ≤ area f := by
  have hi : 0 ≤ ∫ x in (-1:ℝ)..l, f x :=
    integral_nonneg hl fun x hx => hf.2 x ⟨hx.1,hx.2.trans (hlu.trans hu)⟩
  have hj : 0 ≤ ∫ x in u..1, f x :=
    integral_nonneg hu fun x hx => hf.2 x ⟨(hl.trans hlu).trans hx.1,hx.2⟩
  unfold area
  rw [← integral_add_adjacent_intervals (hf.1.intervalIntegrable (-1) u)
      (hf.1.intervalIntegrable u 1),
    ← integral_add_adjacent_intervals (hf.1.intervalIntegrable (-1) l)
      (hf.1.intervalIntegrable l u)]
  linarith only [hi,hj]

private lemma area_triangle {f : ℝ → ℝ} (hf : Cap f) {r l u a h : ℝ}
    (ht : Triangle f r l u a h) : 0 < area f ∧ r ≤ 1 := by
  obtain ⟨hl,hlu,hu,ha,hh,hL,hU,rfl⟩ := ht
  have edge (b : ℝ) (he : ∀ t ∈ Icc (0:ℝ) 1, t*h ≤ f ((1-t)*b+t*a)) :
      h/2 ≤ ∫ t in (0:ℝ)..1, f ((a-b)*t+b) := by
    have ht : h/2 = ∫ t in (0:ℝ)..1, t*h := by
      rw [integral_mul_const h (fun t : ℝ => t), integral_id]; ring
    rw [ht]
    apply integral_mono_on zero_le_one (Continuous.intervalIntegrable (by fun_prop) _ _)
      ((hf.1.comp (by fun_prop : Continuous (fun t => (a-b)*t+b))).intervalIntegrable _ _)
    intro t hm
    rw [Function.comp_apply, show (a-b)*t+b = (1-t)*b+t*a by ring]
    exact he t hm
  have eq (b : ℝ) : (a-b)*(∫ t in (0:ℝ)..1, f ((a-b)*t+b)) = ∫ x in b..a, f x := by
    simpa only [smul_eq_mul, mul_zero, zero_add, mul_one, sub_add_cancel] using
      (smul_integral_comp_mul_add (a := (0:ℝ)) (b := 1) f (a-b) b)
  have le := mul_le_mul_of_nonneg_left (edge l hL) (sub_nonneg.mpr ha.1)
  have ge := mul_le_mul_of_nonpos_left (edge u hU) (sub_nonpos.mpr ha.2)
  rw [eq] at le
  rw [eq, integral_symm a u] at ge
  have ha' : (u-l)*h/2 ≤ area f := by
    apply le_trans _ (area_subinterval hf hl hlu.le hu)
    rw [← integral_add_adjacent_intervals (hf.1.intervalIntegrable l a) (hf.1.intervalIntegrable a u)]
    linarith only [le,ge]
  have hp := lt_of_lt_of_le (show 0 < (u-l)*h/2 by positivity) ha'
  exact ⟨hp, (div_le_one hp).mpr ha'⟩

/-- Horizontally and vertically rescale the same triangle. The area comparison
accounts separately for the changing denominator of the ratio. -/
private lemma transfer {f g : ℝ → ℝ} (hf : Cap f) (hg : Cap g) {r l u a h : ℝ}
    (ht : Triangle f r l u a h) {d m k : ℝ} (hd : 0 < d) (hd₁ : d ≤ 1)
    (hm : 0 < m) (hc : ∀ x ∈ Icc (-1:ℝ) 1, m*f x ≤ g (d*x))
    (hi : k*area g ≤ area f) :
    ∃ s, Triangle g s (d*l) (d*u) (d*a) (m*h) ∧ d*m*k*r ≤ s := by
  have hf₀ := (area_triangle hf ht).1
  obtain ⟨hl,hlu,hu,ha,hh,hL,hU,rfl⟩ := ht
  have edge (b : ℝ) (hb : b ∈ Icc (-1:ℝ) 1)
      (he : ∀ t ∈ Icc (0:ℝ) 1, t*h ≤ f ((1-t)*b+t*a)) :
      ∀ t ∈ Icc (0:ℝ) 1, t*(m*h) ≤ g ((1-t)*(d*b)+t*(d*a)) := by
    intro t ht
    have hx : (1-t)*b+t*a ∈ Icc (-1:ℝ) 1 :=
      convex_Icc (𝕜 := ℝ) _ _ hb ⟨hl.trans ha.1,ha.2.trans hu⟩
        (sub_nonneg.mpr ht.2) ht.1 (by ring)
    rw [show (1-t)*(d*b)+t*(d*a) = d*((1-t)*b+t*a) by ring,
      show t*(m*h) = m*(t*h) by ring]
    exact (mul_le_mul_of_nonneg_left (he t ht) hm.le).trans (hc _ hx)
  have hs : Triangle g (((d*u-d*l)*(m*h)/2)/area g) (d*l) (d*u) (d*a) (m*h) := by
    refine ⟨?_, mul_lt_mul_of_pos_left hlu hd, ?_,
      ⟨mul_le_mul_of_nonneg_left ha.1 hd.le,mul_le_mul_of_nonneg_left ha.2 hd.le⟩,
      mul_pos hm hh, edge l ⟨hl,hlu.le.trans hu⟩ hL, edge u ⟨hl.trans hlu.le,hu⟩ hU, rfl⟩
    · linarith only [mul_le_mul_of_nonneg_left hl hd.le,hd₁]
    · linarith only [mul_le_mul_of_nonneg_left hu hd.le,hd₁]
  refine ⟨_,hs,?_⟩
  have hg₀ := (area_triangle hg hs).1
  rw [← mul_div_assoc, div_le_div_iff₀ hf₀ hg₀]
  have hp : 0 ≤ d*m*((u-l)*h/2) := by positivity
  linarith only [mul_le_mul_of_nonneg_left hi hp]

private lemma sq_le_one' {x : ℝ} (hx : x ∈ Icc (-1:ℝ) 1) : x^2 ≤ 1 := by
  nlinarith [hx.1,hx.2]

private lemma bell_cap (c : ℝ) : Cap (bell c) := by
  refine ⟨by unfold bell; fun_prop, fun x hx => ?_⟩
  exact mul_nonneg (sub_nonneg.mpr (sq_le_one' hx)) (Real.exp_pos _).le

private lemma family_cap {A : ℝ} (hA : 1 < A) (n : ℕ) : Cap (family A n) := by
  refine ⟨by unfold family; fun_prop, fun x hx => ?_⟩
  have ha : 0 < A := by linarith
  have hn : (x/A)^2 ≤ 1 := by
    rw [div_pow, div_le_one (by positivity)]
    nlinarith [sq_le_one' hx]
  exact mul_nonneg (sub_nonneg.mpr (sq_le_one' hx)) (pow_nonneg (sub_nonneg.mpr hn) _)

private lemma scaled_exp {w d : ℝ} (hw : 0 ≤ w) (hd : 0 ≤ d) (hw₁ : w ≤ 1-d) :
    Real.exp (-w) ≤ 1-d^2*w := by
  have hd₁ : d ≤ 1 := by linarith
  have hd₂ : d^2 ≤ d := by nlinarith
  have hprod : d^2*(w+1) ≤ 1 := by
    nlinarith only [mul_le_mul_of_nonneg_right hd₂ (by linarith : 0 ≤ w+1),
      mul_le_mul_of_nonneg_left hw₁ hd, sq_nonneg (1-d)]
  rw [Real.exp_neg, ← one_div]
  apply (one_div_le_one_div_of_le (by linarith : 0 < w+1) (Real.add_one_le_exp w)).trans
  rw [div_le_iff₀ (by linarith : 0 < w+1)]
  nlinarith only [mul_le_mul_of_nonneg_left hprod hw]

noncomputable def scale (A : ℝ) := 1-1/A^2

private lemma scale_bounds {A : ℝ} (hA : 1 < A) : 0 < scale A ∧ scale A ≤ 1 := by
  have ha : 0 < A := by linarith
  unfold scale
  exact ⟨sub_pos.mpr ((div_lt_one (by positivity)).mpr (by nlinarith)),
    sub_le_self _ (by positivity)⟩

/-- Both inequalities are uniform in the exponent n. -/
private lemma sandwich {A : ℝ} (hA : 1 < A) (n : ℕ) {x : ℝ} (hx : x ∈ Icc (-1:ℝ) 1) :
    family A n x ≤ bell (n/A^2) x ∧ bell (n/A^2) x ≤ family A n (scale A*x) := by
  have ha : 0 < A := by linarith
  have hd := scale_bounds hA
  have hw : (x/A)^2 ≤ 1-scale A := by
    unfold scale
    rw [sub_sub_cancel, div_pow]
    exact div_le_div_of_nonneg_right (sq_le_one' hx) (sq_nonneg _)
  have he : Real.exp (-((n:ℝ)/A^2)*x^2) = Real.exp (-((x/A)^2)) ^ n := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hx₀ := sub_nonneg.mpr (sq_le_one' hx)
  unfold family bell
  rw [he]
  constructor
  · apply mul_le_mul_of_nonneg_left _ hx₀
    apply pow_le_pow_left₀ (by linarith [hd.1]) _
    linarith only [Real.add_one_le_exp (-((x/A)^2))]
  · have hs := scaled_exp (sq_nonneg (x/A)) hd.1.le hw
    rw [mul_div_assoc, mul_pow (scale A) (x/A)]
    have h1 : (scale A*x)^2 ≤ x^2 := by
      rw [mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [hd.1,hd.2])
    exact mul_le_mul (sub_le_sub_left h1 1) (pow_le_pow_left₀ (Real.exp_pos _).le hs n)
      (by positivity) (hx₀.trans (sub_le_sub_left h1 1))

/-- Round upwards, including at zero. The exponent error costs at most a factor
`scale A` in height, independently of the Gaussian parameter. -/
private lemma rounded {c A : ℝ} (hc : 0 ≤ c) (hA : 1 < A) :
    ∃ n : ℕ, 0 < n ∧ ∀ x ∈ Icc (-1:ℝ) 1,
      family A n x ≤ bell c x ∧ scale A*bell c x ≤ family A n (scale A*x) := by
  have hA₂ : 0 < A^2 := by
    have : 0 < A := by linarith
    positivity
  let n := ⌊c*A^2⌋₊ + 1
  have hn : (n:ℝ) = (⌊c*A^2⌋₊:ℝ)+1 := by simp [n]
  have hlo : c ≤ (n:ℝ)/A^2 := by
    rw [le_div_iff₀ hA₂, hn]
    exact (Nat.lt_floor_add_one _).le
  have hhi : (n:ℝ)/A^2 ≤ c+1/A^2 := by
    rw [div_le_iff₀ hA₂, add_mul, div_mul_cancel₀ _ hA₂.ne', hn]
    exact add_le_add_left (Nat.floor_le (mul_nonneg hc hA₂.le)) _
  refine ⟨n,Nat.succ_pos _,?_⟩
  intro x hx
  obtain ⟨h₁,h₂⟩ := sandwich hA n hx
  have hx' := sub_nonneg.mpr (sq_le_one' hx)
  constructor
  · apply h₁.trans
    apply mul_le_mul_of_nonneg_left _ hx'
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hlo) (sq_nonneg x))
  · apply le_trans _ h₂
    unfold bell
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ hx'
    have he : scale A ≤ Real.exp (-(1/A^2)) := by
      unfold scale
      linarith only [Real.add_one_le_exp (-(1/A^2))]
    apply (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le).trans
    rw [← Real.exp_add, Real.exp_le_exp]
    have hmul := mul_le_mul_of_nonneg_right hhi (sq_nonneg x)
    have hx₁ := mul_le_mul_of_nonneg_left (sq_le_one' hx) (by positivity : 0 ≤ 1/A^2)
    linarith only [hmul,hx₁]

lemma from_gaussian {A r : ℝ} (hA : 1 < A) (hr : r ∈ G) :
    ∃ s ∈ familyRatios A, (scale A)^2*r ≤ s := by
  obtain ⟨c,l,u,a,h,hc,ht⟩ := hr
  obtain ⟨n,hn,hw⟩ := rounded hc hA
  have hf := family_cap hA n
  have hg := bell_cap c
  have hi : 1*area (family A n) ≤ area (bell c) := by
    rw [one_mul]
    exact integral_mono_on (by norm_num) (hf.1.intervalIntegrable _ _) (hg.1.intervalIntegrable _ _)
      (fun _ hx => (hw _ hx).1)
  obtain ⟨hd,hd₁⟩ := scale_bounds hA
  obtain ⟨s,hs,hle⟩ := transfer hg hf ht hd hd₁ hd (fun _ hx => (hw _ hx).2) hi
  exact ⟨s,⟨n,_,_,_,_,hn,hs⟩,by simpa only [sq,mul_one] using hle⟩

end Lobe.Convergence
