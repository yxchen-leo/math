module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Geometry.LobeTriangles.ExponentLimit

/-!
# Global and fixed-family ranges

The normalized catalogue problem and the planar problem have the same
attainable ratios. The common global range is open at both ends. For
a fixed outer root, with or without a fixed positive exponent, the
right endpoint is included. The catalogue question only asks for the
strict bound below one and convergence of suprema.
-/

@[expose] public section
noncomputable section

namespace Lobe.Dual.Geometry
open Set Filter OMA.S_mo_441947 Polynomial MeasureTheory
open scoped Topology Interval Polynomial

lemma ratio_pos {r : ℝ} (hr : r ∈ triangles) : 0 < r := by
  obtain ⟨P,L,U,l,u,a,h,_,_,_,hy,hl,hlu,hu,_,hh,_,rfl⟩ := hr
  have hLU := hl.trans_lt (hlu.trans_le hu)
  refine div_pos (div_pos (mul_pos (sub_pos.mpr hlu) hh) (by norm_num)) ?_
  exact intervalIntegral.integral_pos hLU P.continuous.abs.continuousOn
    (fun _ _ => abs_nonneg _)
    ⟨(L+U)/2,⟨by linarith,by linarith⟩,abs_pos.mpr (hy _ ⟨by linarith,by linarith⟩)⟩

lemma shoulder_nonneg (x y : ℝ) : 0 ≤ shoulder x y := by
  unfold shoulder
  split
  · exact le_max_left _ _
  exact le_rfl

/-- Reduce a normalized ratio by increasing the ordinate of the entire
polynomial. This allows us to recover the original ratio even after the
projection of an overhanging apex has enlarged the base. -/
lemma lower {r v : ℝ} (hr : 0 < r) (hle : r ≤ v) (hv : v ∈ ratios) : r ∈ ratios := by
  let c := v/r
  have hc : 1 ≤ c := (one_le_div hr).2 hle
  obtain ⟨P,a,L,U,hP,ha,hL,hU,hl,hu,hy,hp,h₁,h₂,hv⟩ := hv
  let Q := C c * P
  have e (x : ℝ) : Q.eval x = c * P.eval x := by simp only [Q,eval_mul,eval_C]
  have he {b x : ℝ} (hb : 0 ≤ b) (hx : b ≤ P.eval x) : b ≤ Q.eval x := by
    rw [e]
    exact hx.trans (le_mul_of_one_le_left (hb.trans hx) hc)
  refine ⟨Q,a,L,U,(Splits.C c).mul hP,ha,hL,hU,by rw [e,hl,mul_zero],by rw [e,hu,mul_zero],
    fun x hx => (hy x hx).trans_le (he (hy x hx).le le_rfl), he zero_le_one hp,
    fun s hs => he (shoulder_nonneg _ _) (h₁ s hs),
    fun s hs => he (shoulder_nonneg _ _) (h₂ s hs), ?_⟩
  simp_rw [e]
  rw [intervalIntegral.integral_const_mul,mul_comm c,← div_div,← hv]
  exact (div_div_cancel₀ (hr.trans_le hle).ne').symm

/-- Equality holds before taking either supremum. -/
theorem all_ratios : Plane.ratios = ratios := by
  rw [Plane.same_ratios]
  refine Subset.antisymm ?_ includes
  intro r hr
  obtain ⟨v,hv,hle⟩ := cofinal hr
  exact lower (ratio_pos hr) hle hv

theorem range_all : Plane.ratios = Ioo (0:ℝ) (sSup Plane.ratios) := by
  rw [all_ratios]
  ext r
  constructor
  · intro hr
    exact ⟨ratio_pos (includes hr),Strict.strict_upper hr⟩
  intro hr
  have hn : ratios.Nonempty := by
    by_contra! h
    have he := hr.2
    rw [h,Real.sSup_empty] at he
    exact hr.1.not_ge he.le
  obtain ⟨v,hv,hle⟩ := exists_lt_of_lt_csSup hn hr.2
  exact lower hr.1 hle.le hv

theorem catalogue_from_plane (h : sSup Plane.ratios < 1 ∧
    Tendsto (fun A => sSup (Lobe.Fixed.planeFamily A)) atTop (𝓝 (sSup Plane.ratios))) :
    FullStatement := by
  rw [all_ratios] at h
  refine ⟨h.1,h.2.congr' ?_⟩
  filter_upwards [eventually_gt_atTop (1:ℝ)] with A hA using
    congrArg sSup (Lobe.Fixed.same_family hA)

theorem catalogue : FullStatement := catalogue_from_plane
  ⟨Plane.answer.2.1,Lobe.Fixed.answer.2.2⟩

end Lobe.Dual.Geometry

namespace Lobe.Fixed
open Set Real Filter MeasureTheory OMA.S_mo_441947
open scoped Topology Interval

lemma lower_tent {A r : ℝ} {n : ℕ} (hA : 1 < A) (hn : 0 < n)
    (hr : 0 < r) {z : ℝ × ℝ} (hz : z ∈ tents A n) (hw : 0 < z.1)
    (hle : r ≤ score A n z) : r ∈ slice A n := by
  let h := r * den A n / z.1
  have hp := den_pos hA n
  have hh' : 0 < h := div_pos (mul_pos hr hp) hw
  have hle' : h ≤ z.2 := by
    rw [show h = r * den A n / z.1 from rfl,div_le_iff₀ hw,mul_comm z.2]
    exact (le_div_iff₀ hp).mp hle
  have hu : (z.1,h) ∈ tents A n := ⟨hz.1,⟨hh'.le,hle'.trans hz.2.1.2⟩,fun t ht =>
    (mul_le_mul_of_nonneg_left hle' ht.1).trans (hz.2.2 t ht)⟩
  obtain ⟨hi,he⟩ := make_plane hA hn hu hw hh'
  refine ⟨-z.1,z.1,0,h,neg_lt_self hw,hh'.ne',hi,Eq.trans ?_ he⟩
  change r = z.1 * (r * den A n / z.1) / den A n
  field_simp

theorem range_slice {A : ℝ} {n : ℕ} (hA : 1 < A) (hn : 0 < n) :
    slice A n = Ioc (0:ℝ) (sSup (slice A n)) := by
  obtain ⟨z,hz,hw,_,hm⟩ := slice_maximum hA hn
  rw [hm.csSup_eq]
  ext r
  refine ⟨fun hr => ⟨?_,hm.2 hr⟩, fun hr => lower_tent hA hn hr.1 hz hw hr.2⟩
  obtain ⟨x,_,hx,hx',rfl⟩ := center_member hA hn hr
  exact div_pos (mul_pos hx hx') (den_pos hA n)

theorem range_family {A : ℝ} (hA : 1 < A) :
    planeFamily A = Ioc (0:ℝ) (sSup (planeFamily A)) := by
  have hm := Lobe.Fixed.answer.1 A hA
  ext r
  refine ⟨fun hr => ⟨?_,hm.2 hr⟩, ?_⟩
  · obtain ⟨_,_,x,_,hx,hx',rfl⟩ := center_plane hA hr
    exact div_pos (mul_pos hx hx') (den_pos hA _)
  intro hr
  obtain ⟨n,hn,z,hz,hw,_,he⟩ := center_plane hA hm.1
  obtain ⟨l,u,a,d,hl,hd,hi,he'⟩ := lower_tent hA hn hr.1 hz hw (hr.2.trans_eq he)
  exact ⟨n,l,u,a,d,hn,hl,hd,hi,he'⟩

open Lobe.Dual in
theorem eventually_realized {r : ℝ} (hr : r ∈ Plane.ratios) :
    ∀ᶠ A : ℝ in atTop, r ∈ planeFamily A := by
  have hp := (Geometry.range_all ▸ hr : r ∈ Ioo (0:ℝ) (sSup Plane.ratios))
  filter_upwards [eventually_gt_atTop (1:ℝ),Lobe.Fixed.answer.2.2.eventually
    (lt_mem_nhds hp.2)] with A hA ha
  rw [range_family hA]
  exact ⟨hp.1,le_of_lt ha⟩

end Lobe.Fixed
end
