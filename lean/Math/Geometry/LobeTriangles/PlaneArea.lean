module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Geometry.LobeTriangles.Geometry

-- Reorganized for Lean 4.35.0. See NOTICE for sources and credits.

@[expose] public section

/-!
# Triangle and lobe as subsets of the real plane

A direct version of MO 441947 using two-dimensional Lebesgue measure. The
ordinate of the third vertex can have either sign. We impose set inclusion
for the filled triangle and compute both areas by sections, including the
case of an overhanging apex.
-/

noncomputable section
namespace Lobe.Dual.Plane
open Set Polynomial MeasureTheory Filter
open OMA.S_mo_441947 (familyRatios)
open scoped Interval Topology Polynomial

def band (L U : ℝ) (f g : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Icc L U ∧ p.2 ∈ Icc (f p.1) (g p.1)}

lemma band_meas {L U : ℝ} {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    MeasurableSet (band L U f g) :=
  measurableSet_region_between_cc hf.measurable hg.measurable measurableSet_Icc

/-- Endpoints in the fibres do not affect planar area. -/
lemma area_band {L U : ℝ} {f g : ℝ → ℝ} (hLU : L ≤ U)
    (hf : Continuous f) (hg : Continuous g) (hfg : ∀ x ∈ Icc L U, f x ≤ g x) :
    volume.real (band L U f g) = ∫ x in L..U, (g x - f x) := by
  have hm : volume (band L U f g) =
      (volume : Measure ℝ).prod volume (regionBetween f g (Icc L U)) := by
    rw [Measure.volume_eq_prod,Measure.prod_apply (band_meas hf hg),
      Measure.prod_apply (measurableSet_regionBetween hf.measurable hg.measurable measurableSet_Icc)]
    apply lintegral_congr
    intro x
    change volume {y | x ∈ Icc L U ∧ y ∈ Icc (f x) (g x)} =
      volume {y | x ∈ Icc L U ∧ y ∈ Ioo (f x) (g x)}
    by_cases hx : x ∈ Icc L U
    · simp only [hx,true_and,ofPred_mem_eq,Real.volume_Icc,Real.volume_Ioo]
    · simp [hx]
  have hp := intervalIntegral.integral_nonneg (μ:=volume) hLU
    (f:=fun x => g x - f x) (fun x hx => sub_nonneg.mpr (hfg x hx))
  rw [measureReal_def,hm,volume_regionBetween_eq_integral
    hf.continuousOn.integrableOn_Icc hg.continuousOn.integrableOn_Icc measurableSet_Icc hfg,
    integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hLU]
  exact ENNReal.toReal_ofReal hp

/-- The region between the graph and the horizontal axis, with either sign. -/
def lobe (P : ℝ[X]) (L U : ℝ) : Set (ℝ × ℝ) :=
  band L U (fun x => min 0 (P.eval x)) (fun x => max 0 (P.eval x))

theorem area_lobe (P : ℝ[X]) {L U : ℝ} (hLU : L ≤ U) :
    volume.real (lobe P L U) = ∫ x in L..U, |P.eval x| := by
  unfold lobe
  rw [area_band hLU (continuous_const.min P.continuous) (continuous_const.max P.continuous)
    (fun _ _ => (min_le_left _ _).trans (le_max_left _ _))]
  apply intervalIntegral.integral_congr
  intro x _
  change max 0 (P.eval x) - min 0 (P.eval x) = |P.eval x|
  rcases le_total 0 (P.eval x) with h|h
  · rw [max_eq_right h,min_eq_left h,sub_zero,abs_of_nonneg h]
  · rw [max_eq_left h,min_eq_right h,zero_sub,abs_of_nonpos h]

/-- All segments from the base to the third vertex (a,d). -/
def triangle (l u a d : ℝ) : Set (ℝ × ℝ) :=
  {p | ∃ z ∈ Icc l u, ∃ t ∈ Icc (0:ℝ) 1, p = ((1-t)*z+t*a,t*d)}

def edge (z a d y : ℝ) := (1-y/d)*z+y/d*a

lemma edge_cont (z a d : ℝ) : Continuous (edge z a d) := by
  unfold edge
  fun_prop

lemma ordinate {y d : ℝ} (hd : d ≠ 0) :
    y ∈ Icc (min 0 d) (max 0 d) ↔ y/d ∈ Icc (0:ℝ) 1 := by
  rw [mem_Icc,mem_Icc]
  rcases hd.lt_or_gt with h|h
  · rw [min_eq_right h.le,max_eq_left h.le,le_div_iff_of_neg h,div_le_iff_of_neg h,
      one_mul,zero_mul,and_comm]
  · rw [min_eq_left h.le,max_eq_right h.le,le_div_iff₀ h,div_le_iff₀ h,zero_mul,one_mul]

lemma triangle_slice {l u d : ℝ} (hlu : l ≤ u) (hd : d ≠ 0) (a : ℝ) :
    triangle l u a d = Prod.swap ⁻¹' band (min 0 d) (max 0 d) (edge l a d) (edge u a d) := by
  ext p
  constructor
  · rintro ⟨z,hz,t,ht,rfl⟩
    change t*d ∈ Icc (min 0 d) (max 0 d) ∧
      (1-t)*z+t*a ∈ Icc (edge l a d (t*d)) (edge u a d (t*d))
    rw [ordinate hd]
    unfold edge
    rw [mul_div_cancel_right₀ _ hd]
    have hp := sub_nonneg.mpr ht.2
    exact ⟨ht,add_le_add_left (mul_le_mul_of_nonneg_left hz.1 hp) _,
      add_le_add_left (mul_le_mul_of_nonneg_left hz.2 hp) _⟩
  · change p.2 ∈ Icc (min 0 d) (max 0 d) ∧
      p.1 ∈ Icc (edge l a d p.2) (edge u a d p.2) → _
    rintro ⟨hy,hx₁,hx₂⟩
    have ht := (ordinate hd).mp hy
    unfold edge at hx₁ hx₂
    rcases (sub_nonneg.mpr ht.2).eq_or_lt with e|e
    · refine ⟨l,⟨le_rfl,hlu⟩,p.2/d,ht,Prod.ext ?_ ?_⟩
      · dsimp only
        rw [← e,zero_mul,zero_add] at hx₁ hx₂ ⊢
        exact le_antisymm hx₂ hx₁
      · exact (div_mul_cancel₀ _ hd).symm
    · refine ⟨(p.1-p.2/d*a)/(1-p.2/d),⟨?_,?_⟩,p.2/d,ht,Prod.ext ?_ ?_⟩
      · rw [le_div_iff₀ e,mul_comm]
        linarith only [hx₁]
      · rw [div_le_iff₀ e,mul_comm u]
        linarith only [hx₂]
      · dsimp only
        rw [mul_div_cancel₀ _ e.ne',sub_add_cancel]
      · exact (div_mul_cancel₀ _ hd).symm

theorem area_triangle {l u d : ℝ} (hlu : l ≤ u) (hd : d ≠ 0) (a : ℝ) :
    volume.real (triangle l u a d) = (u-l)*|d|/2 := by
  let s := min 0 d
  let t := max 0 d
  have hst : s ≤ t := (min_le_left 0 d).trans (le_max_left _ _)
  have hle (y : ℝ) (hy : y ∈ Icc s t) : edge l a d y ≤ edge u a d y := by
    have hp := sub_nonneg.mpr ((ordinate hd).mp hy).2
    exact add_le_add_left (mul_le_mul_of_nonneg_left hlu hp) _
  have hvol : volume (triangle l u a d) =
      volume (band s t (edge l a d) (edge u a d)) := by
    rw [triangle_slice hlu hd,Measure.volume_eq_prod]
    rw [← Measure.map_apply measurable_swap (band_meas (edge_cont ..) (edge_cont ..)),Measure.prod_swap]
  have he : (fun y => edge u a d y - edge l a d y) =
      (fun y => (1-y/d)*(u-l)) := by
    funext y
    unfold edge
    ring
  have hi : IntervalIntegrable (fun y : ℝ => y/d) volume s t :=
    (continuous_id.div_const d).intervalIntegrable _ _
  rw [measureReal_def,hvol,← measureReal_def,
    area_band hst (edge_cont ..) (edge_cont ..) hle,he,
    intervalIntegral.integral_mul_const,intervalIntegral.integral_sub intervalIntegrable_const hi,
    intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_div,integral_id]
  dsimp [s,t]
  rcases hd.lt_or_gt with h|h
  · rw [min_eq_right h.le,max_eq_left h.le,abs_of_neg h]
    field_simp
    ring
  · rw [min_eq_left h.le,max_eq_right h.le,abs_of_pos h]
    field_simp
    ring

/-- No normalization or choice of the sign of the ordinate is assumed. -/
def ratios : Set ℝ :=
  {r | ∃ (P : ℝ[X]) (L U l u a d : ℝ), P.Splits ∧
    P.eval L = 0 ∧ P.eval U = 0 ∧ (∀ x ∈ Ioo L U, P.eval x ≠ 0) ∧
    l < u ∧ d ≠ 0 ∧ triangle l u a d ⊆ lobe P L U ∧
    r = volume.real (triangle l u a d) / volume.real (lobe P L U)}

lemma height_bound {x y : ℝ} (h : y ∈ Icc (min 0 x) (max 0 x)) : |y| ≤ |x| := by
  rcases le_total 0 x with hx|hx
  · rw [min_eq_left hx,max_eq_right hx] at h
    rw [abs_of_nonneg h.1,abs_of_nonneg hx]
    exact h.2
  · rw [min_eq_right hx,max_eq_left hx] at h
    rw [abs_of_nonpos h.2,abs_of_nonpos hx]
    exact neg_le_neg h.1

theorem to_coordinates : ratios ⊆ Geometry.triangles := by
  intro r hr
  obtain ⟨P,L,U,l,u,a,d,hs,hL,hU,hy,hlu,hd,hin,rfl⟩ := hr
  have hh (z : ℝ) (hz : z ∈ Icc l u) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      (1-t)*z+t*a ∈ Icc L U ∧ t*|d| ≤ |P.eval ((1-t)*z+t*a)| := by
    have hp := hin (show ((1-t)*z+t*a,t*d) ∈ triangle l u a d from ⟨z,hz,t,ht,rfl⟩)
    refine ⟨hp.1,?_⟩
    have hv : |t*d| ≤ |P.eval ((1-t)*z+t*a)| := height_bound hp.2
    rwa [abs_mul,abs_of_nonneg ht.1] at hv
  have hl : l ∈ Icc L U := by simpa using (hh l ⟨le_rfl,hlu.le⟩ 0 ⟨le_rfl,zero_le_one⟩).1
  have hu : u ∈ Icc L U := by simpa using (hh u ⟨hlu.le,le_rfl⟩ 0 ⟨le_rfl,zero_le_one⟩).1
  have ha : a ∈ Icc L U := by simpa using (hh l ⟨le_rfl,hlu.le⟩ 1 ⟨zero_le_one,le_rfl⟩).1
  refine ⟨P,L,U,l,u,a,|d|,hs,hL,hU,hy,hl.1,hlu,hu.2,ha,abs_pos.mpr hd,
    fun z hz t ht => (hh z hz t ht).2,?_⟩
  rw [area_triangle hlu.le hd,area_lobe P (hl.1.trans hl.2)]

theorem from_coordinates : Geometry.triangles ⊆ ratios := by
  intro r hr
  obtain ⟨P,L,U,l,u,a,h,hs,hL,hU,hy,hl,hlu,hu,ha,hh,ht,rfl⟩ := hr
  have hLU : L ≤ U := hl.trans (hlu.le.trans hu)
  obtain ⟨Q,hq,h₁,h₂,hpos,he⟩ := Geometry.orient hs hL hU hy
  refine ⟨Q,L,U,l,u,a,h,hq,h₁,h₂,fun x hx => (hpos x hx).ne',hlu,hh.ne',?_,?_⟩
  · rintro _ ⟨z,hz,t,ht',rfl⟩
    have hz' : z ∈ Icc L U := ⟨hl.trans hz.1, hz.2.trans hu⟩
    have hx : (1-t)*z+t*a ∈ Icc L U := by
      simpa only [smul_eq_mul] using (convex_Icc L U : Convex ℝ (Icc L U)) hz' ha
        (sub_nonneg.mpr ht'.2) ht'.1 (sub_add_cancel 1 t)
    have hm := (ht z hz t ht').trans_eq (he hx)
    exact ⟨hx,(min_le_left _ _).trans (mul_nonneg ht'.1 hh.le),hm.trans (le_max_right _ _)⟩
  · rw [area_triangle hlu.le hh.ne',abs_of_pos hh,area_lobe Q hLU]
    congr 1
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hLU]
    intro x hx
    change |P.eval x| = |Q.eval x|
    rw [abs_of_nonneg (Geometry.closed_nonneg h₁ h₂ hpos hx)]
    exact he hx

theorem same_ratios : ratios = Geometry.triangles :=
  Subset.antisymm to_coordinates from_coordinates

theorem answer : sSup ratios = W.v/J.v ∧ sSup ratios < 1 ∧ sSup ratios ∉ ratios ∧
    Tendsto (fun A => sSup (familyRatios A)) atTop (𝓝 (sSup ratios)) := by
  rw [same_ratios]
  exact Geometry.answer

end Lobe.Dual.Plane
end
