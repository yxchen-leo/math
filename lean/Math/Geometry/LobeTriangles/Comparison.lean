module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Geometry.LobeTriangles.Center

-- Reorganized for Lean 4.35.0. See NOTICE for sources and credits.

@[expose] public section

noncomputable section
namespace Lobe.Dual
open Set Real Polynomial MeasureTheory
open scoped Interval Topology
open intervalIntegral

/-! Apply the checked inequality after scaling to a possibly truncated
interval inside the lobe. Reflection permits an apex in the right half. -/
def Verified := ∀ i j side, Survey.sector i j side

lemma reflected {f : ℝ → ℝ} (h : Potential f) : Potential (fun x => f (-x)) := by
  induction h with
  | const a => exact Potential.const a
  | root t ht =>
    rw [show (fun x => lg t (-x)) = lg (-t) by funext; simp [lg] ]
    exact Potential.root _ ⟨by linarith [ht.2],by linarith [ht.1]⟩
  | plus _ _ a b => exact a.plus b

lemma reflected_log (f : ℝ → ℝ) (i j : Bool) :
    totalLog (fun x => f (-x)) j i = fun x => totalLog f i j (-x) := by
  funext x
  cases i <;> cases j <;> simp [totalLog,endLog,lg]; ring

lemma Over.flip {f : ℝ → ℝ} {s t y : ℝ} (h : Over f s t y) :
    Over (fun x => f (-x)) (-t) (-s) (-y) := by
  refine ⟨⟨by linarith [h.yi.2],by linarith [h.yi.1]⟩,neg_le_neg h.yr,neg_le_neg h.yl,
    by simpa using h.apex,?_,?_⟩
  · intro l hl
    have he := h.right (-l) ⟨by linarith [hl.2],by linarith [hl.1]⟩
    simpa only [show l - -t = t- -l by ring,show -y - -t=t-y by ring] using he
  · intro r hr
    have he := h.left (-r) ⟨by linarith [hr.2],by linarith [hr.1]⟩
    simpa only [show -s-r = -r-s by ring,show -s- -y=y-s by ring] using he

structure Window (i j : Bool) (s t y : ℝ) (g : ℝ → ℝ) : Prop where
  s0 : -1 ≤ s
  s1 : s ≤ -(4/5)
  t0 : 4/5 ≤ t
  t1 : t ≤ 1
  sl : i = false → s = -(4/5)
  tr : j = false → t = 4/5
  cont : Continuous g
  pos : ∀ x ∈ Ioo (-1:ℝ) 1, 0 < g x
  shape : ∃ f, Potential f ∧ (∀ x ∈ Ioo (-1:ℝ) 1, totalLog f i j x = log (g x)) ∧
     Over (totalLog f i j) s t y

lemma Window.mirror {i j : Bool} {s t y : ℝ} {g : ℝ → ℝ} (h : Window i j s t y g) :
    Window j i (-t) (-s) (-y) (fun x => g (-x)) := by
  refine ⟨neg_le_neg h.t1,neg_le_neg h.t0,by linarith [h.s1],by linarith [h.s0],
    fun k => congrArg Neg.neg (h.tr k),fun k => by linarith [h.sl k],
    h.cont.comp continuous_neg,fun x hx => h.pos _ ⟨by linarith [hx.2],by linarith [hx.1]⟩,?_⟩
  obtain ⟨f,hf,he,ho⟩ := h.shape
  refine ⟨_,reflected hf,?_⟩
  rw [reflected_log]
  exact ⟨fun x hx => he _ ⟨by linarith [hx.2],by linarith [hx.1]⟩,ho.flip⟩

lemma Window.integral_pos_side {i j : Bool} {s t y : ℝ} {g : ℝ → ℝ}
    (h : Window i j s t y g) (all : Verified) (hy : 0 ≤ y) :
    J.v ≤ 2*W.v/(t-s)*(∫ x in (-1:ℝ)..1, g x) := by
  obtain ⟨f,hf,he,ho⟩ := h.shape
  obtain ⟨p,hp,hg⟩ := Survey.survey all Center.center h.s0 h.t1 h.s1 h.t0 h.sl h.tr
    hy ho.yr f hf ho
  exact gain_suffices hp (by linarith [h.s1,h.t0]) h.pos he (hf.total i j)
     (h.cont.intervalIntegrable ..) hg

lemma Window.integral {i j : Bool} {s t y : ℝ} {g : ℝ → ℝ}
    (h : Window i j s t y g) (all : Verified) :
    J.v ≤ 2*W.v/(t-s)*(∫ x in (-1:ℝ)..1, g x) := by
  rcases le_total 0 y with hy|hy
  · exact h.integral_pos_side all hy
  have he := h.mirror.integral_pos_side all (neg_nonneg.mpr hy)
  rw [intervalIntegral.integral_comp_neg,neg_neg,show -s- -t=t-s by ring] at he
  exact he

def Far (c h r : ℝ) := r ≤ c-h ∨ c+h ≤ r

lemma Far.basic {c h r : ℝ} (hr : Far c h r) (hp : 0 < h) :
    c-r ≠ 0 ∧ h/(c-r) ∈ Icc (-1:ℝ) 1 := by
  rcases hr with a|a
  · have ha : 0 < c-r := by linarith
    exact ⟨ha.ne', (by linarith [(div_pos hp ha)]),
      (div_le_iff₀ ha).mpr (by linarith)⟩
  · have ha : c-r < 0 := by linarith
    exact ⟨ha.ne,(le_div_iff_of_neg ha).mpr (by linarith),
      (div_neg_of_pos_of_neg hp ha).le.trans zero_le_one⟩

lemma Far.open_ne {c h r x : ℝ} (hr : Far c h r) (hp : 0 < h)
    (hx : x ∈ Ioo (-1:ℝ) 1) : c+h*x-r ≠ 0 := by
  rcases hr with a|a
  · exact ne_of_gt (by nlinarith [hx.1])
  · exact ne_of_lt (by nlinarith [hx.2])

lemma Far.log_eq {c h r x : ℝ} (hr : Far c h r) (hp : 0 < h)
    (hx : x ∈ Ioo (-1:ℝ) 1) :
    log (c+h*x-r) = log (c-r) + lg (h/(c-r)) x := by
  obtain ⟨hn,ht⟩ := hr.basic hp
  rw [lg,← Real.log_mul hn (inner ht hx).ne']
  congr 1
  field_simp
  ring

lemma end_factor {c h r s : ℝ} {i : Bool} (hr : Far c h r) (hp : 0 < h)
    (he : i = true → h/(c-r) = s) :
    ∃ f, Potential f ∧ ∀ x ∈ Ioo (-1:ℝ) 1, log (c+h*x-r) = f x + endLog s i x := by
  cases i
  · refine ⟨_,(Potential.const (log (c-r))).plus (Potential.root _ (hr.basic hp).2),?_⟩
    intro x hx
    simp only [endLog,Bool.false_eq_true,ite_false,add_zero,hr.log_eq hp hx]
  · refine ⟨_,Potential.const (log (c-r)),?_⟩
    intro x hx
    rw [hr.log_eq hp hx,he rfl]; rfl

lemma other_factors {c h : ℝ} (hp : 0 < h) (rs : Multiset ℝ)
    (hs : ∀ r ∈ rs, Far c h r) :
    ∃ f, Potential f ∧ ∀ x ∈ Ioo (-1:ℝ) 1,
      let z := (rs.map (fun r => c+h*x-r)).prod
      z ≠ 0 ∧ log z = f x := by
  induction rs using Multiset.induction_on with
  | empty => exact ⟨_,Potential.const 0,by simp⟩
  | @cons r rs ih =>
    have hr := hs r (Multiset.mem_cons_self ..)
    obtain ⟨f,hf,he⟩ := ih (fun r h => hs r (Multiset.mem_cons_of_mem h))
    refine ⟨_,((Potential.const (log (c-r))).plus (Potential.root _ (hr.basic hp).2)).plus hf,?_⟩
    intro x hx
    obtain ⟨hn,hx'⟩ := he x hx
    simp only [Multiset.map_cons,Multiset.prod_cons]
    exact ⟨mul_ne_zero (hr.open_ne hp hx) hn,
      by rw [Real.log_mul (hr.open_ne hp hx) hn,hr.log_eq hp hx,hx']⟩

lemma polynomial_log {p : ℝ[X]} {c h L U : ℝ} {i j : Bool}
    (hs : p.Splits) (hL : p.eval L = 0) (hU : p.eval U = 0)
    (hy : ∀ x ∈ Ioo L U, 0 < p.eval x)
    (hp : 0 < h) (hl : L ≤ c-h) (hu : c+h ≤ U)
    (ei : i = true → L = c-h) (ej : j = true → U = c+h) :
    ∃ f, Potential f ∧ ∀ x ∈ Ioo (-1:ℝ) 1, totalLog f i j x = log (p.eval (c+h*x)) := by
  have hp₀ : p ≠ 0 := by
    have ha := hy c ⟨by linarith,by linarith⟩
    intro e
    simp [e] at ha
  have hne : U ≠ L := by linarith
  have h1 : L ∈ p.roots := (Polynomial.mem_roots hp₀).mpr hL
  have h2 : U ∈ p.roots := (Polynomial.mem_roots hp₀).mpr hU
  obtain ⟨us,hu'⟩ := Multiset.exists_cons_of_mem h1
  rw [hu',Multiset.mem_cons] at h2
  obtain ⟨rs,hr⟩ := Multiset.exists_cons_of_mem (h2.resolve_left hne)
  rw [hr] at hu'
  have hout : ∀ r ∈ rs, Far c h r := by
    intro r h
    have hh : r ∈ p.roots := by rw [hu']; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem h)
    have he : p.eval r = 0 := (Polynomial.mem_roots hp₀).mp hh
    unfold Far
    by_contra! e
    exact (hy r ⟨hl.trans_lt e.1,e.2.trans_le hu⟩).ne' he
  have hi : i = true → h/(c-L) = 1 := by
    intro e
    rw [ei e,sub_sub_cancel,div_self hp.ne']
  have hj : j = true → h/(c-U) = -1 := by
    intro e
    rw [ej e,show c-(c+h) = -h by ring,div_neg,div_self hp.ne']
  have ha : Far c h L := Or.inl hl
  have hb : Far c h U := Or.inr hu
  obtain ⟨f,hf,ef⟩ := other_factors hp rs hout
  obtain ⟨a,ha',ea⟩ := end_factor ha hp hi
  obtain ⟨b,hb',eb⟩ := end_factor hb hp hj
  refine ⟨_,(((Potential.const (log p.leadingCoeff)).plus ha').plus hb').plus hf,?_⟩
  intro x hx
  obtain ⟨hn,hx'⟩ := ef x hx
  have e₁ := ha.open_ne hp hx
  have e₂ := hb.open_ne hp hx
  rw [hs.eval_eq_prod_roots,hu',Multiset.map_cons,Multiset.map_cons,
      Multiset.prod_cons,Multiset.prod_cons,Real.log_mul (Polynomial.leadingCoeff_ne_zero.mpr hp₀)
      (mul_ne_zero e₁ (mul_ne_zero e₂ hn)),Real.log_mul e₁ (mul_ne_zero e₂ hn),
      Real.log_mul e₂ hn,hx',ea _ hx,eb _ hx]
  unfold totalLog
  ring

/- Truncate each outer margin at one fifth of the new half-width.
An untruncated end supplies a compulsory logarithm. -/
structure Frame (L U : ℝ) where
  c : ℝ
  h : ℝ
  s : ℝ
  t : ℝ
  i : Bool
  j : Bool
  hp : 0 < h
  lower : L ≤ c-h
  upper : c+h ≤ U
  baseL : c+h*s = -1
  baseR : c+h*t = 1
  sl : -1 ≤ s
  su : s ≤ -(4/5)
  tl : 4/5 ≤ t
  tu : t ≤ 1
  i₁ : i = true → L = c-h
  j₁ : j = true → U = c+h
  i₀ : i = false → s = -(4/5)
  j₀ : j = false → t = 4/5

lemma frame_exists {L U : ℝ} (hL : L ≤ -1) (hU : 1 ≤ U) : Nonempty (Frame L U) := by
  let f (h : ℝ) := 2*h-2-min (-1-L) (h/5)-min (U-1) (h/5)
  have hf : Continuous f := by unfold f; fun_prop
  have hb : 0 ∈ Icc (f 1) (f (5/4)) := by
    unfold f
    constructor
    · linarith [show (0:ℝ) ≤ min (-1-L) (1/5) from le_min (by linarith) (by norm_num),
        show (0:ℝ) ≤ min (U-1) (1/5) from le_min (by linarith) (by norm_num)]
    · linarith [min_le_right (-1-L) ((5/4)/5),min_le_right (U-1) ((5/4)/5)]
  obtain ⟨h,hh,e⟩ := intermediate_value_Icc (by norm_num : (1:ℝ) ≤ 5/4) hf.continuousOn hb
  have hp : 0 < h := by linarith [hh.1]
  let l := min (-1-L) (h/5)
  let r := min (U-1) (h/5)
  have he : 2*h-2-l-r = 0 := e
  let c := (r-l)/2
  have el : c-h = -1-l := by unfold c; linarith
  have er : c+h = 1+r := by unfold c; linarith
  have l₀ : 0 ≤ l := le_min (by linarith) (by positivity)
  have l₁ : l ≤ -1-L := min_le_left ..
  have l₂ : l ≤ h/5 := min_le_right ..
  have r₀ : 0 ≤ r := le_min (by linarith) (by positivity)
  have r₁ : r ≤ U-1 := min_le_left ..
  have r₂ : r ≤ h/5 := min_le_right ..
  refine ⟨⟨c,h,(-1-c)/h,(1-c)/h,decide (L = c-h),decide (U = c+h),hp,
    by linarith,by linarith,?_,?_,?_,?_,?_,?_,of_decide_eq_true,of_decide_eq_true,?_,?_⟩⟩
  · rw [mul_div_cancel₀ _ hp.ne']; ring
  · rw [mul_div_cancel₀ _ hp.ne']; ring
  · rw [le_div_iff₀ hp]; linarith
  · rw [div_le_iff₀ hp]; linarith
  · rw [le_div_iff₀ hp]; linarith
  · rw [div_le_iff₀ hp]; linarith
  · intro hdec
    have hn := of_decide_eq_false hdec
    have hk : l = h/5 := min_eq_right (show h/5 ≤ -1-L by
      exact le_of_not_gt (fun ha => hn (by
        have hi : l = -1-L := min_eq_left ha.le
        linarith)))
    rw [div_eq_iff hp.ne']; linarith
  · intro e
    have hn := of_decide_eq_false e
    have hk : r = h/5 := min_eq_right (le_of_not_gt (fun ha => hn (by
      have hi : r = U-1 := min_eq_left ha.le
      linarith)))
    rw [div_eq_iff hp.ne']; linarith

open OMA.S_mo_441947 (shoulder)

lemma shoulder_log {a b h z : ℝ} (ha : 0 < a) (hb : 0 < b) (hh : 0 < h)
    (he : shoulder (h*b) (h*(b-a)) ≤ z) : log a - log b ≤ log z := by
  rw [shoulder,ite_eq_left (mul_pos hh hb)] at he
  rw [← Real.log_div ha.ne' hb.ne']
  apply Real.log_le_log (div_pos ha hb)
  apply le_trans _ ((le_max_right _ _).trans he)
  exact le_of_eq (by field_simp; ring)

lemma to_window {p : ℝ[X]} {a L U : ℝ} (w : Frame L U) (hs : p.Splits)
    (ha : a ∈ Icc (-1:ℝ) 1) (hL : p.eval L = 0) (hU : p.eval U = 0)
    (hy : ∀ x ∈ Ioo L U, 0 < p.eval x) (hg : 1 ≤ p.eval a)
    (hl : ∀ r ∈ Icc 0 (a-L), shoulder (a+1) r ≤ p.eval (a-r))
    (hr : ∀ r ∈ Icc 0 (U-a), shoulder (1-a) r ≤ p.eval (a+r)) :
    Window w.i w.j w.s w.t ((a-w.c)/w.h) (fun x => p.eval (w.c+w.h*x)) := by
  let y := (a-w.c)/w.h
  have hp := w.hp
  have ey : w.c+w.h*y = a := by unfold y; rw [mul_div_cancel₀ _ hp.ne']; ring
  have he₁ := w.baseL
  have he₂ := w.baseR
  have hs' : w.s ≤ y := by
    apply le_of_mul_le_mul_left _ hp
    linarith [ha.1]
  have ht' : y ≤ w.t := by
    apply le_of_mul_le_mul_left _ hp
    linarith [ha.2]
  have yi : y ∈ Ioo (-1:ℝ) 1 := by
    constructor
    · rcases (w.sl.trans hs').eq_or_lt with h|h
      · have ei := w.i₁ (by
          cases hq : w.i with
          | true => rfl
          | false => linarith [w.i₀ hq])
        have : a = L := by rw [← h] at ey; linarith
        rw [this,hL] at hg
        linarith
      exact h
    · rcases (ht'.trans w.tu).eq_or_lt with h|h
      · have ei := w.j₁ (by
          cases hq : w.j with
          | true => rfl
          | false => linarith [w.j₀ hq])
        have : a = U := by rw [h] at ey; linarith
        rw [this,hU] at hg
        linarith
      exact h
  refine ⟨w.sl,w.su,w.tl,w.tu,w.i₀,w.j₀,p.continuous.comp (by fun_prop :
     Continuous (fun x => w.c+w.h*x)),?_,?_⟩
  · intro x hx
    apply hy
    exact ⟨w.lower.trans_lt (by nlinarith [hx.1]),lt_of_lt_of_le (by nlinarith [hx.2]) w.upper⟩
  obtain ⟨f,hf,he⟩ := polynomial_log hs hL hU hy hp w.lower w.upper w.i₁ w.j₁
  refine ⟨f,hf,he,yi,hs',ht',?_,?_,?_⟩
  · rw [he _ yi,ey]
    exact Real.log_nonneg hg
  · intro x hx
    have hh : w.s < x := hx.1
    have hxy : x < y := hx.2
    have hin := he x ⟨w.sl.trans_lt hh,hxy.trans yi.2⟩
    rw [hin]
    have h₁ := mul_lt_mul_of_pos_left hh hp
    have h₂ := mul_lt_mul_of_pos_left hxy hp
    have h₃ := mul_le_mul_of_nonneg_left w.sl hp.le
    have h0 := hl (a-(w.c+w.h*x)) ⟨by linarith,by linarith [w.lower]⟩
    rw [sub_sub_cancel] at h0
    apply shoulder_log (sub_pos.mpr hh) (sub_pos.mpr (hh.trans hxy)) hp
    rw [show w.h*(y-w.s) = a+1 by linarith,
        show w.h*(y-w.s-(x-w.s))=a-(w.c+w.h*x) by linarith]
    exact h0
  · intro x hx
    have hh : x < w.t := hx.2
    have hxy : y < x := hx.1
    have hin := he x ⟨yi.1.trans hxy,hh.trans_le w.tu⟩
    rw [hin]
    have h₁ := mul_lt_mul_of_pos_left hh hp
    have h₂ := mul_lt_mul_of_pos_left hxy hp
    have h₃ := mul_le_mul_of_nonneg_left w.tu hp.le
    have h0 := hr (w.c+w.h*x-a) ⟨by linarith,by linarith [w.upper]⟩
    rw [add_sub_cancel] at h0
    apply shoulder_log (sub_pos.mpr hh) (sub_pos.mpr (hxy.trans hh)) hp
    rw [show w.h*(w.t-y) = 1-a by linarith,
        show w.h*(w.t-y-(w.t-x))=w.c+w.h*x-a by linarith]
    exact h0

lemma compare_lobe (all : Verified) {p : ℝ[X]} {a L U : ℝ} (hs : p.Splits)
    (ha : a ∈ Icc (-1:ℝ) 1) (h₁ : L ≤ -1) (h₂ : 1 ≤ U)
    (hL : p.eval L = 0) (hU : p.eval U = 0) (hy : ∀ x ∈ Ioo L U, 0 < p.eval x)
    (hg : 1 ≤ p.eval a)
    (hl : ∀ r ∈ Icc 0 (a-L), shoulder (a+1) r ≤ p.eval (a-r))
    (hr : ∀ r ∈ Icc 0 (U-a), shoulder (1-a) r ≤ p.eval (a+r)) :
    1 / (∫ x in L..U, p.eval x) ≤ W.v/J.v := by
  obtain ⟨w⟩ := frame_exists h₁ h₂
  have hp := w.hp
  have ht : 0 < w.t-w.s := by linarith [w.su,w.tl]
  have hn : 0 ≤ᵐ[volume.restrict (Ioc L U)] (fun x => p.eval x) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    change 0 ≤ p.eval x
    rcases hx.2.eq_or_lt with e|h
    · rw [e,hU]
    exact (hy x ⟨hx.1,h⟩).le
  have hm := intervalIntegral.integral_mono_interval w.lower
    (show w.c-w.h ≤ w.c+w.h by linarith) w.upper hn (p.continuous.intervalIntegrable ..)
  have hh := (to_window w hs ha hL hU hy hg hl hr).integral all
  have he : 2*W.v/(w.t-w.s)*w.h⁻¹ = W.v := by
    field_simp
    linear_combination W.v*(w.baseL-w.baseR)
  rw [intervalIntegral.integral_comp_add_mul (fun x => p.eval x) hp.ne' w.c,smul_eq_mul,
    show w.c+w.h*(-1) = w.c-w.h by ring,mul_one,← mul_assoc,he] at hh
  have hu := hh.trans (mul_le_mul_of_nonneg_left hm wp.le)
  have hpos : 0 < ∫ x in L..U, p.eval x :=
    pos_of_mul_pos_right (jp.trans_le hu) wp.le
  rw [div_le_div_iff₀ hpos jp,one_mul]
  exact hu

open Filter
open OMA.S_mo_441947 (ratios familyRatios)
open Lobe.Convergence

lemma bound_all (all : Verified) : W.v/J.v ∈ upperBounds ratios := by
  rintro _ ⟨p,a,L,U,hs,ha,h₁,h₂,hL,hU,hy,hg,hl,hr,rfl⟩
  exact compare_lobe all hs ha h₁ h₂ hL hU hy hg hl hr

lemma sandwich_family (all : Verified) {A : ℝ} (hA : 1 < A) :
    (scale A)^2*(W.v/J.v) ≤ sSup (familyRatios A) ∧
    sSup (familyRatios A) ≤ sSup ratios ∧ sSup ratios ≤ W.v/J.v := by
  have hb := bound_all all
  have hs := Lobe.family_subset hA
  obtain ⟨r,hr,le⟩ := from_gaussian hA (r:=W.v/J.v) realized
  have hu : W.v/J.v ∈ upperBounds (familyRatios A) := fun _ h => hb (hs h)
  exact ⟨le.trans (le_csSup ⟨_,hu⟩ hr),
    csSup_le ⟨r,hr⟩ (fun _ h => le_csSup ⟨_,hb⟩ (hs h)),
    csSup_le ⟨r,hs hr⟩ hb⟩

theorem sharp (all : Verified) : sSup ratios = W.v/J.v ∧
    Tendsto (fun A => sSup (familyRatios A)) atTop (𝓝 (W.v/J.v)) := by
  have hd : Tendsto scale atTop (𝓝 1) := by
    have ht : Tendsto (fun A : ℝ => (A^2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by decide : 2 ≠ 0))
    change Tendsto (fun A : ℝ => 1-1/A^2) atTop (𝓝 1)
    simpa only [one_div,sub_zero] using (tendsto_const_nhds (x:=(1:ℝ))).sub ht
  have hl : Tendsto (fun A => scale A ^ 2 * (W.v/J.v)) atTop (𝓝 (W.v/J.v)) := by
    simpa using (hd.pow 2).mul (tendsto_const_nhds (x:=W.v/J.v))
  have hh := (eventually_gt_atTop (1:ℝ)).mono (fun _ h => sandwich_family all h)
  refine ⟨le_antisymm (sandwich_family all (A:=2) (by norm_num)).2.2
    (le_of_tendsto hl (hh.mono fun _ h => h.1.trans h.2.1)),?_⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
    (hh.mono fun _ h => h.1) (hh.mono fun _ h => h.2.1.trans h.2.2)

lemma answer (all : Verified) : OMA.S_mo_441947.FullStatement := by
  unfold OMA.S_mo_441947.FullStatement
  obtain ⟨he,ht⟩ := sharp all
  rw [he]
  exact ⟨enclose_value.2.trans (by norm_num),ht⟩

end Lobe.Dual
end
