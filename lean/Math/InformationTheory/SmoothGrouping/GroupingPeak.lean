module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.InformationTheory.SmoothGrouping.GroupingStrict
public import Mathlib.Topology.Bases

@[expose] public section
open Filter Topology
noncomputable section
namespace EntropyGrouping

variable {d k a : ℝ}

def bestFirst (d k : ℝ) : ℝ :=
  (1-k)^((d-1)⁻¹) * (k / (1 - (1-k)^Real.conjExponent d))

/-- The scalar maximum and the endpoint k = 1 use the same formula. -/
theorem bestFirst_spec (hd : 1 < d) (hk : 0 < k) (hk' : k ≤ 1) :
    0 ≤ bestFirst d k ∧ bestFirst d k < 1 ∧
    (k+(1-k)*bestFirst d k)^d - (bestFirst d k)^d = constantOf d k := by
  let e := Real.conjExponent d
  let t := (1-k)^((d-1)⁻¹)
  let w := 1 - (1-k)^e
  have ha := sub_nonneg.mpr hk'
  have ht : 0 ≤ t := Real.rpow_nonneg ha _
  have ht1 : t < 1 := Real.rpow_lt_one ha (by linarith) (inv_pos.mpr (by linarith))
  have he : 0 < e := (Real.HolderConjugate.conjExponent hd).right_pos
  have hw : 0 < w := sub_pos.mpr (Real.rpow_lt_one ha (by linarith) he)
  have htd : t^d = (1-k)^e := by
    unfold t e Real.conjExponent
    rw [← Real.rpow_mul ha, inv_mul_eq_div]
  have hprod : (1-k)*t = t^d := by
    have hr : t^(d-1) = 1-k := Real.rpow_inv_rpow ha (by linarith)
    rw [← hr, ← Real.rpow_add_one' ht (by linarith : d-1+1 ≠ 0), sub_add_cancel]
  have ew : w = 1 - (1-k)*t := by rw [hprod, htd]
  have hb : bestFirst d k = t * (k/w) := rfl
  have hd0 : 0 < d := by linarith
  rw [hb]
  refine ⟨by positivity, ?_, ?_⟩
  · rw [← mul_div_assoc, div_lt_one hw, ew]
    linarith
  have HA : k+(1-k)*(t*(k/w)) = k/w := by
    field_simp
    rw [ew]
    ring
  have hfrac : 1 - 1/e = 1/d := by
    unfold e Real.conjExponent
    have hm : d-1 ≠ 0 := by linarith
    field_simp
    ring
  have eq : k/w * w^(1/d) = k / w^(1/e) := by
    rw [← hfrac, Real.rpow_sub hw, Real.rpow_one]
    field_simp
  rw [HA, Real.mul_rpow ht (by positivity), ← one_sub_mul, htd]
  change w * (k/w)^d = (k / w^(1/e))^d
  rw [← eq, Real.mul_rpow (by positivity) (by positivity), one_div, Real.rpow_inv_rpow hw.le hd0.ne',mul_comm]

/-- On the line k y + (1-k) x = 1, the strictly convex function
x^d + C y^d attains the value 1 at most once. -/
private lemma contact_unique (hd : 1 < d) (hk : 0 < k) (hk' : k ≤ 1)
    (hc : 0 ≤ constantOf d k) {x y z w : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w)
    (hp : k*y+(1-k)*x = 1) (hq : k*w+(1-k)*z = 1)
    (hp' : x^d+constantOf d k*y^d = 1) (hq' : z^d+constantOf d k*w^d = 1) :
    x = z := by
  by_contra h
  have h₁ := (strictConvexOn_rpow hd).2
    (show x ∈ Set.Ici (0:ℝ) from hx) (show z ∈ Set.Ici (0:ℝ) from hz) h
    (show (0:ℝ) < 1/2 by norm_num) (show (0:ℝ) < 1/2 by norm_num) (by norm_num)
  have h₂ := (convexOn_rpow hd.le).2
    (show y ∈ Set.Ici (0:ℝ) from hy) (show w ∈ Set.Ici (0:ℝ) from hw)
    (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at h₁ h₂
  have mid := scalar_bound hd hk hk'
    (show 0 ≤ 1/2*y+1/2*w by positivity) (show 0 ≤ 1/2*x+1/2*z by positivity)
  rw [show k*(1/2*y+1/2*w)+(1-k)*(1/2*x+1/2*z) = 1 by linarith only [hp,hq],
      Real.one_rpow] at mid
  linarith only [h₁, mul_le_mul_of_nonneg_left h₂ hc,mid,hp',hq']

theorem scalar_unique (hd : 1 < d) (hk : 0 < k) (hk' : k ≤ 1)
    (hc : 0 ≤ constantOf d k) (ha : 0 ≤ a)
    (h : (k+(1-k)*a)^d-a^d = constantOf d k) :
    a = bestFirst d k := by
  obtain ⟨hb,_,he⟩ := bestFirst_spec hd hk hk'
  let A := fun v : ℝ => k+(1-k)*v
  have pos (v : ℝ) (hv : 0 ≤ v) : 0 < A v :=
    add_pos_of_pos_of_nonneg hk (mul_nonneg (sub_nonneg.mpr hk') hv)
  have line (v : ℝ) (hv : 0 ≤ v) : k*(1/A v)+(1-k)*(v/A v) = 1 := by
    have := pos v hv
    field_simp
    unfold A
    ring
  have equality (v : ℝ) (hv : 0 ≤ v) (heq : A v ^ d - v ^ d = constantOf d k) :
      (v/A v)^d + constantOf d k*(1/A v)^d = 1 := by
    have hv' := pos v hv
    have hpos := Real.rpow_pos_of_pos hv' d
    rw [Real.div_rpow hv hv'.le, Real.div_rpow zero_le_one hv'.le, Real.one_rpow,
      ← mul_div_assoc, ← add_div, div_eq_iff hpos.ne']
    linarith
  have h1 := pos a ha
  have h2 := pos _ hb
  have hx := contact_unique hd hk hk' hc (div_nonneg ha h1.le) (one_div_pos.mpr h1).le
    (div_nonneg hb h2.le) (one_div_pos.mpr h2).le (line _ ha) (line _ hb)
    (equality _ ha h) (equality _ hb he)
  have e := (div_eq_div_iff h1.ne' h2.ne').mp hx
  unfold A at e
  apply mul_left_cancel₀ hk.ne'
  linarith only [e]

end EntropyGrouping
