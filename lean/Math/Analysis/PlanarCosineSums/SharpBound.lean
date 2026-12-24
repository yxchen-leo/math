module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Analysis.PlanarCosineSums.Orbits

-- Reorganized for Lean 4.35.0. See NOTICE for sources and credits.

@[expose] public section

-- 18. The resulting upper bound of 795/1000 contradicts a lower bound of 797/1000.
noncomputable section
namespace HexWave
open Real Set Filter Finset
open scoped Topology

variable {s : Finset Plane} {c : Coefs} {u : Plane}

def score (c : Coefs) (u : Plane) : ℝ :=
  3*(‖c u‖^4+‖c (rot u)‖^4+‖c (rot (rot u))‖^4) +
  14*‖c u‖*‖c (rot u)‖*‖c (rot (rot u))‖

lemma trivial_score (hu : part c u ≤ 0) : 2*score c u ≤ 159/200*(3*part c u) := by
  unfold part at hu
  have a : ‖c u‖ = 0 := by nlinarith
  have b : ‖c (rot u)‖ = 0 := by nlinarith
  have d : ‖c (rot (rot u))‖ = 0 := by nlinarith
  norm_num [score,part,a,b,d]

lemma amp_bd (c : Coefs) (u : Plane) : amp c u ^ 2 ≤ 3*part c u := by
  unfold amp part
  nlinarith [sq_nonneg (‖c u‖-‖c (rot u)‖),sq_nonneg (‖c (rot u)‖-‖c (rot (rot u))‖),
    sq_nonneg (‖c (rot (rot u))‖-‖c u‖)]

set_option maxHeartbeats 1800000 in
lemma best_score (h : Shell s) (hr : ∀ v ∈ s, rot v ∈ s) (hc : Herm s c) (hu : u ∈ s)
    (hm : mass s c = 2/3) (low : ∀ z, -1 < val s c z)
    {A B D : ℝ} (F : Form u c A B D) (ht : 0 ≤ A+B+D) (ht' : A+B+D ≤ π)
    (hab : ‖c (rot u)‖ ≤ ‖c u‖) (had : ‖c (rot (rot u))‖ ≤ ‖c u‖) :
    2*score c u ≤ 159/200*(3*part c u) := by
  by_cases hl : part c u ≤ 0
  · exact trivial_score hl
  let x := √(3*part c u)
  have hx : 0 < x := Real.sqrt_pos.2 (by linarith)
  have he : x^2 = 3*part c u := Real.sq_sqrt (by linarith)
  have hv : mass (s \ orbit u) c = 2/3*(1-x^2) := by
    rw [mass_out h hr hc hu,hm,he]
    ring
  have hv' : 0 ≤ mass (s \ orbit u) c := sum_nonneg fun _ _ => sq_nonneg _
  have h1 : x ≤ 1 := by nlinarith
  have h2 : amp c u ≤ 1 := by nlinarith [amp_bd c u]
  let a := 3*‖c u‖/x
  let b := 3*‖c (rot u)‖/x
  let d := 3*‖c (rot (rot u))‖/x
  let w := amp c u/x
  have ha : 3*‖c u‖ = x*a := by unfold a; field_simp
  have hb : 3*‖c (rot u)‖ = x*b := by unfold b; field_simp
  have hd : 3*‖c (rot (rot u))‖ = x*d := by unfold d; field_simp
  have hw : amp c u = x*w := by unfold w; field_simp
  have e1 : a^2+b^2+d^2 = 3 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hx.ne')
    rw [mul_add,mul_add,← mul_pow,← mul_pow,← mul_pow,← ha,← hb,← hd,he]
    unfold part
    ring
  have e2 : 3*w = a+b+d := by
    apply mul_left_cancel₀ hx.ne'
    rw [mul_left_comm,mul_add,mul_add,← hw,← ha,← hb,← hd]
    unfold amp
    ring
  have ha0' : 0 ≤ a := by unfold a; positivity
  have hb0 : 0 ≤ b := by unfold b; positivity
  have hd0 : 0 ≤ d := by unfold d; positivity
  have hba : b ≤ a := (mul_le_mul_iff_right₀ hx).mp (by linarith only [ha,hb,hab])
  have hda : d ≤ a := (mul_le_mul_iff_right₀ hx).mp (by linarith only [ha,hd,had])
  have ham : 1 ≤ a := by
    nlinarith only [ha0',e1,mul_self_le_mul_self hb0 hba,mul_self_le_mul_self hd0 hda]
  have hcor := cor_bound h hr hc hu low F ht ht' hv h2
  rw [hw] at hcor
  have hi := spread h hr hc hu low F ha hb hd hx.le hb0 hd0 hv
  have hsm := class_large ham hb0 hd0 hba hda e1 e2 hx h1 hi hcor
  have hscore := class_small ha0' hb0 hd0 e1 e2 hx.le hsm hcor
  have hscaled := mul_le_mul_of_nonneg_left hscore (sq_nonneg x)
  have hs : 2*score c u =
      x^2*(2/3*x^2*((a^4+b^4+d^4)/9)+28/27*x*(a*b*d)) := by
    unfold score
    rw [show ‖c u‖ = x*a/3 by linarith only [ha],
        show ‖c (rot u)‖ = x*b/3 by linarith only [hb],
        show ‖c (rot (rot u))‖ = x*d/3 by linarith only [hd]]
    ring
  exact hs.trans_le (hscaled.trans_eq (by rw [he,mul_comm]))

lemma max_score (h : Shell s) (hr : ∀ v ∈ s, rot v ∈ s) (hc : Herm s c) (hu : u ∈ s)
    (hm : mass s c = 2/3) (low : ∀ z, -1 < val s c z)
    (hab : ‖c (rot u)‖ ≤ ‖c u‖) (had : ‖c (rot (rot u))‖ ≤ ‖c u‖) :
    2*score c u ≤ 159/200*(3*part c u) := by
  obtain ⟨w,hw,h1,h2,h3,A,B,D,F,hl,hh⟩ := orient h hr hc hu
  have e := best_score h hr hc hw hm low F hl hh (by rwa [h1,h2]) (by rwa [h1,h3])
  simpa only [score,part,h1,h2,h3] using e

lemma rot_score (c : Coefs) (u : Plane) : score c (rot u) = score c u := by
  simp only [score,rot3]
  ring

lemma rot_part (c : Coefs) (u : Plane) : part c (rot u) = part c u := by
  simp only [part,rot3]
  ring

lemma all_score (h : Shell s) (hr : ∀ v ∈ s, rot v ∈ s) (hc : Herm s c) (hu : u ∈ s)
    (hm : mass s c = 2/3) (low : ∀ z, -1 < val s c z) :
    2*score c u ≤ 159/200*(3*part c u) := by
  rcases le_total ‖c (rot u)‖ ‖c u‖ with hab|hba
  · rcases le_total ‖c (rot (rot u))‖ ‖c u‖ with had|hda
    · exact max_score h hr hc hu hm low hab had
    simpa only [rot_score,rot_part] using max_score h hr hc (hr _ (hr _ hu)) hm low
      (by rw [rot3]; exact hda) (by rw [rot3]; exact hab.trans hda)
  rcases le_total ‖c (rot (rot u))‖ ‖c (rot u)‖ with hbd|hdb
  · simpa only [rot_score,rot_part] using max_score h hr hc (hr _ hu) hm low
      hbd (by rw [rot3]; exact hba)
  simpa only [rot_score,rot_part] using max_score h hr hc (hr _ (hr _ hu)) hm low
    (by rw [rot3]; exact hba.trans hdb) (by rw [rot3]; exact hdb)

lemma sum_triple (hr : ∀ v ∈ s, rot v ∈ s) (f : Plane → ℝ) :
    (∑ v ∈ s, (f v + f (rot v) + f (rot (rot v)))) = 3*∑ v ∈ s, f v := by
  rw [sum_add_distrib,sum_add_distrib,sum_rot hr (fun v => f (rot v)),sum_rot hr f]
  ring

lemma wave_point (h : Shell s) (hr : ∀ v ∈ s, rot v ∈ s) (hc : Herm s c)
    (hm : mass s c = 2/3) : ∃ z, val s c z ≤ -1 := by
  by_contra! low
  have ht := concentrated h hr hc hm low
  have hb := sum_le_sum (s := s) (fun v hv => all_score h hr hc hv hm low)
  rw [← mul_sum,← mul_sum,← mul_sum] at hb
  have hscore : (∑ v ∈ s, score c v) = 3*(∑ v ∈ s, contribution c v) := by
    rw [← sum_triple hr (contribution c)]
    refine sum_congr rfl ?_
    intro v _
    simp only [score,contribution,rot3]
    ring
  have hpart : (∑ v ∈ s, part c v) = 3*mass s c :=
    sum_triple hr (fun v => ‖c v‖^2)
  linarith only [ht,hb,hscore,hpart,hm]

lemma wave_bound (h : Shell s) (hr : ∀ v ∈ s, rot v ∈ s) (hc : Herm s c)
    (hm : mass s c = 2/3) {r : ℝ} (low : ∀ z, r ≤ val s c z) : r ≤ -1 := by
  obtain ⟨z,hz⟩ := wave_point h hr hc hm
  exact (low z).trans hz

end HexWave
end
