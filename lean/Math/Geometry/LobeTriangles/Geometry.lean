module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Geometry.LobeTriangles.Nonattainment

-- Reorganized for Lean 4.35.0. See NOTICE for sources and credits.

@[expose] public section

/-!
# The triangle problem in unscaled coordinates

For an arbitrary lobe of a real-rooted polynomial we use the absolute value
of the ordinate, so both signs of the polynomial are allowed. The projection
of the apex need not lie on the base. Containment tests *every point* of the
filled triangle. The ratio is its usual area divided by the integral of the
absolute value over the lobe.

The affine map is adapted from the family argument in MO441947 (following
@bigdegenenergy, PR #256823). Here it is applied to any admissible lobe.
-/

noncomputable section
namespace Lobe.Dual.Geometry
open Set Polynomial MeasureTheory Filter
open OMA.S_mo_441947 (ratios shoulder familyRatios)
open scoped Interval Topology Polynomial

/-- The base is [l,u]. The third vertex has abscissa a and height h above
or below the base, on the side of the given lobe. -/
def triangles : Set ℝ :=
  { r | ∃ (P : ℝ[X]) (L U l u a h : ℝ), P.Splits ∧
      P.eval L = 0 ∧ P.eval U = 0 ∧ (∀ x ∈ Ioo L U, P.eval x ≠ 0) ∧
      L ≤ l ∧ l < u ∧ u ≤ U ∧ a ∈ Icc L U ∧ 0 < h ∧
      (∀ z ∈ Icc l u, ∀ t ∈ Icc (0:ℝ) 1,
        t*h ≤ |P.eval ((1-t)*z+t*a)|) ∧
      r = ((u-l)*h/2)/(∫ x in L..U, |P.eval x|) }

lemma closed_nonneg {P : ℝ[X]} {L U : ℝ} (hL : P.eval L = 0) (hU : P.eval U = 0)
    (hy : ∀ x ∈ Ioo L U, 0 < P.eval x) {x : ℝ} (hx : x ∈ Icc L U) :
    0 ≤ P.eval x := by
  rcases hx.1.eq_or_lt with e|e
  · rw [← e,hL]
  rcases hx.2.eq_or_lt with e'|e'
  · rw [e',hU]
  exact (hy x ⟨e,e'⟩).le

lemma orient {P : ℝ[X]} {L U : ℝ} (h : P.Splits) (hL : P.eval L = 0) (hU : P.eval U = 0)
    (hy : ∀ x ∈ Ioo L U, P.eval x ≠ 0) :
    ∃ Q : ℝ[X], Q.Splits ∧ Q.eval L = 0 ∧ Q.eval U = 0 ∧
      (∀ x ∈ Ioo L U, 0 < Q.eval x) ∧
      EqOn (fun x => |P.eval x|) (fun x => Q.eval x) (Icc L U) := by
  by_cases hp : ∀ x ∈ Ioo L U, 0 < P.eval x
  · exact ⟨P,h,hL,hU,hp,fun _ hx => abs_of_nonneg (closed_nonneg hL hU hp hx)⟩
  push Not at hp
  obtain ⟨v,hv,hv'⟩ := hp
  have h₁ : (-P).eval L = 0 := by simp [hL]
  have h₂ : (-P).eval U = 0 := by simp [hU]
  have hn : ∀ x ∈ Ioo L U, 0 < (-P).eval x := by
    intro x hx
    rw [eval_neg, neg_pos]
    by_contra! hx'
    obtain ⟨w,hw,hw'⟩ := isPreconnected_Ioo.intermediate_value hv hx P.continuous.continuousOn
      (show (0:ℝ) ∈ Icc (P.eval v) (P.eval x) from ⟨hv',hx'⟩)
    exact hy w hw hw'
  refine ⟨-P,h.neg,h₁,h₂,hn,?_⟩
  intro x hx
  have he := closed_nonneg h₁ h₂ hn hx
  rw [eval_neg] at he
  change |P.eval x| = (-P).eval x
  rw [eval_neg,abs_of_nonpos (by linarith)]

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

/-- Transfer an arbitrary upright lobe, with the projection of the apex on
the base, to the coordinates used by the platform statement. -/
lemma normalize {P : ℝ[X]} {α β l u a h : ℝ} (hsplits : P.Splits)
    (hα : P.eval α = 0) (hβ : P.eval β = 0) (hy : ∀ x ∈ Ioo α β, 0 < P.eval x)
    (hl : α ≤ l) (hlu : l < u) (hu : u ≤ β) (ha : a ∈ Icc l u) (hh : 0 < h)
    (hleft : ∀ t ∈ Icc (0:ℝ) 1, t*h ≤ P.eval ((1-t)*l+t*a))
    (hright : ∀ t ∈ Icc (0:ℝ) 1, t*h ≤ P.eval ((1-t)*u+t*a)) :
    ((u-l)*h/2)/(∫ x in α..β, P.eval x) ∈ ratios := by
  let d := (u-l)/2
  let m := (l+u)/2
  have hd : 0 < d := by dsimp [d]; linarith
  let L := (α-m)/d
  let U := (β-m)/d
  let b := (a-m)/d
  have affine_inv (y : ℝ) : d*((y-m)/d)+m = y := by field_simp; ring
  have eL : d*L+m = α := affine_inv _
  have eU : d*U+m = β := affine_inv _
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
  let p : ℝ[X] := C (1/h) * P.comp Q
  have hq : Q.natDegree ≤ 1 := by dsimp [Q]; compute_degree
  have hp : p.Splits := (Splits.C _).mul (hsplits.comp_of_natDegree_le_one hq)
  have ep (z : ℝ) : p.eval z = P.eval (d*z+m)/h := by
    simp only [p,eval_mul,eval_C,eval_comp,Q,eval_add,eval_X]
    ring
  have hevalL : p.eval L = 0 := by rw [ep,eL,hα,zero_div]
  have hevalU : p.eval U = 0 := by rw [ep,eU,hβ,zero_div]
  have hpos (z : ℝ) (hz : z ∈ Ioo L U) : 0 < p.eval z := by
    have hxl : α < d*z+m := eL ▸ hmono hz.1
    have hxu : d*z+m < β := eU ▸ hmono hz.2
    rw [ep]
    exact div_pos (hy _ ⟨hxl,hxu⟩) hh
  have hf (z : ℝ) (hz : z ∈ Icc L U) := closed_nonneg hevalL hevalU hpos hz
  refine ⟨p,b,L,U,hp,hb,hL,hU,hevalL,hevalU,hpos,?_,?_,?_,?_⟩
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
      intervalIntegral.integral_comp_mul_add (fun x => P.eval x) hd.ne' m, eL, eU, smul_eq_mul]
    rw [show (u-l)*h/2 = d*h by dsimp [d]; ring]
    simp only [div_eq_mul_inv, mul_inv_rev, inv_inv, one_mul]
    ring

/-- A triangle with an overhanging apex is dominated by a normalized one.
The new base is obtained by adjoining the projection of the apex. -/
theorem cofinal {r : ℝ} (hr : r ∈ triangles) : ∃ v ∈ ratios, r ≤ v := by
  obtain ⟨P,L,U,l,u,a,h,hs,hL,hU,hy,hl,hlu,hu,ha,hh,ht,rfl⟩ := hr
  have hLU : L < U := hl.trans_lt (hlu.trans_le hu)
  obtain ⟨Q,hq,h₁,h₂,hpos,he⟩ := orient hs hL hU hy
  have hi : (∫ x in L..U, |P.eval x|) = ∫ x in L..U, Q.eval x :=
    intervalIntegral.integral_congr (by rw [uIcc_of_le hLU.le]; exact he)
  have hp : 0 < ∫ x in L..U, Q.eval x :=
    intervalIntegral.integral_pos hLU Q.continuous.continuousOn
      (fun _ hx => closed_nonneg h₁ h₂ hpos ⟨hx.1.le,hx.2⟩)
      ⟨(L+U)/2,⟨by linarith,by linarith⟩,hpos _ ⟨by linarith,by linarith⟩⟩
  have hedge (z : ℝ) (hz : z ∈ Icc l u) (t : ℝ) (ht' : t ∈ Icc (0:ℝ) 1) :
      t*h ≤ Q.eval ((1-t)*z+t*a) := by
    have hz' : z ∈ Icc L U := ⟨hl.trans hz.1, hz.2.trans hu⟩
    have hi' : (1-t)*z+t*a ∈ Icc L U := by
      simpa only [smul_eq_mul] using (convex_Icc L U : Convex ℝ (Icc L U)) hz' ha
        (sub_nonneg.mpr ht'.2) ht'.1 (sub_add_cancel 1 t)
    exact (ht z hz t ht').trans_eq (he hi')
  have hv (t : ℝ) (ht' : t ∈ Icc (0:ℝ) 1) : t*h ≤ Q.eval ((1-t)*a+t*a) := by
    have h₀ := hedge l ⟨le_rfl,hlu.le⟩ 1 ⟨zero_le_one,le_rfl⟩
    simp only [one_mul,sub_self,zero_mul,zero_add] at h₀
    rw [show (1-t)*a+t*a=a by ring]
    exact (mul_le_of_le_one_left hh.le ht'.2).trans h₀
  have hw : min l a < max u a := (min_le_left l a).trans_lt (hlu.trans_le (le_max_left u a))
  refine ⟨_,normalize hq h₁ h₂ hpos (le_min hl ha.1) hw (max_le hu ha.2)
    ⟨min_le_right l a,le_max_right u a⟩ hh ?_ ?_,?_⟩
  · rcases le_total l a with hla|hal
    · rw [min_eq_left hla]
      exact hedge _ ⟨le_rfl,hlu.le⟩
    · rw [min_eq_right hal]
      exact hv
  · rcases le_total a u with hau|hua
    · rw [max_eq_left hau]
      exact hedge _ ⟨hlu.le,le_rfl⟩
    · rw [max_eq_right hua]
      exact hv
  · rw [hi]
    exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (sub_le_sub (le_max_left u a) (min_le_left l a)) hh.le)
        (by norm_num)) hp.le

/-- Recover the whole filled triangle from a shoulder inequality, including
the zero-width case when the apex lies above an endpoint of the base. -/
lemma filled {w v z t : ℝ} {f : ℝ → ℝ} (hw : w ≤ v) (hz : z ∈ Icc 0 w)
    (ht : t ∈ Icc (0:ℝ) 1) (h₀ : 1 ≤ f 0) (h : ∀ r ∈ Icc 0 v, shoulder w r ≤ f r) :
    t ≤ f ((1-t)*z) := by
  have hp := sub_nonneg.mpr ht.2
  rcases (hz.1.trans hz.2).eq_or_lt with e|e
  · have hze : z = 0 := by linarith [hz.1,hz.2]
    rw [hze,mul_zero]
    exact ht.2.trans h₀
  have he := mul_le_mul_of_nonneg_left hz.2 hp
  have hv : (1-t)*z ≤ v := he.trans ((mul_le_of_le_one_left e.le
    (sub_le_self _ ht.1)).trans hw)
  refine le_trans ?_ (h _ ⟨mul_nonneg hp hz.1,hv⟩)
  rw [shoulder,ite_eq_left e]
  exact le_max_of_le_right (by linarith only [(div_le_iff₀ e).mpr he])

theorem includes : ratios ⊆ triangles := by
  intro r hr
  obtain ⟨P,a,L,U,hs,ha,h₁,h₂,hL,hU,hy,hg,hl,hu,rfl⟩ := hr
  refine ⟨P,L,U,-1,1,a,1,hs,hL,hU,fun x hx => (hy x hx).ne',h₁,by norm_num,h₂,
    ⟨h₁.trans ha.1,ha.2.trans h₂⟩,zero_lt_one,?_,?_⟩
  · intro z hz t ht
    rw [mul_one]
    apply le_trans _ (le_abs_self _)
    rcases le_total z a with e|e
    · rw [show (1-t)*z+t*a=a-(1-t)*(a-z) by ring]
      exact filled (f:=fun s => P.eval (a-s)) (by linarith : a+1 ≤ a-L)
        ⟨sub_nonneg.mpr e,by linarith [hz.1]⟩ ht (by simpa using hg) hl
    · rw [show (1-t)*z+t*a=a+(1-t)*(z-a) by ring]
      exact filled (f:=fun s => P.eval (a+s)) (by linarith : 1-a ≤ U-a)
        ⟨sub_nonneg.mpr e,by linarith [hz.2]⟩ ht (by simpa using hg) hu
  · have he : (∫ x in L..U, |P.eval x|) = ∫ x in L..U, P.eval x := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le (show L ≤ U by linarith)]
      exact fun _ hx => abs_of_nonneg (closed_nonneg hL hU hy hx)
    rw [he]
    norm_num

theorem same_supremum : sSup triangles = sSup ratios := by
  have hb : BddAbove ratios := ⟨_,bound_all Survey.complete⟩
  have hn : ratios.Nonempty := by
    by_contra! h
    have ht := sharp_value.2.1
    rw [h,Real.sSup_empty] at ht
    norm_num at ht
  have h : sSup ratios ∈ upperBounds triangles := by
    intro r hr
    obtain ⟨v,hv,hle⟩ := cofinal hr
    exact hle.trans (le_csSup hb hv)
  exact le_antisymm (csSup_le (hn.mono includes) h) (csSup_le_csSup ⟨_,h⟩ hn includes)

theorem strict {r : ℝ} (hr : r ∈ triangles) : r < sSup triangles := by
  obtain ⟨v,hv,hle⟩ := cofinal hr
  rw [same_supremum]
  exact hle.trans_lt (Strict.strict_upper hv)

theorem improved {r : ℝ} (hr : r ∈ triangles) :
    ∀ᶠ A : ℝ in atTop, ∃ u ∈ familyRatios A, r < u := by
  obtain ⟨v,hv,hle⟩ := cofinal hr
  filter_upwards [Strict.eventually_improved hv] with A hA
  obtain ⟨u,hu,he⟩ := hA
  exact ⟨u,hu,hle.trans_lt he⟩

theorem answer : sSup triangles = W.v/J.v ∧ sSup triangles < 1 ∧
    sSup triangles ∉ triangles ∧
    Tendsto (fun A => sSup (familyRatios A)) atTop (𝓝 (sSup triangles)) := by
  have hh : sSup triangles ∉ triangles := fun h => lt_irrefl _ (strict h)
  refine ⟨same_supremum.trans sharp_value.1,?_,hh,?_⟩
  · rw [same_supremum]
    exact sharp_value.2.2.trans (by norm_num)
  · rw [same_supremum,sharp_value.1]
    exact (sharp Survey.complete).2

end Lobe.Dual.Geometry
end
