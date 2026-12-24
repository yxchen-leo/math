module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Geometry.LobeTriangles.Quadrature

-- Reorganized for Lean 4.35.0. See NOTICE for sources and credits.

@[expose] public section

noncomputable section
namespace Lobe.Dual
open Set Real Polynomial MeasureTheory
open scoped Interval Topology
open intervalIntegral

/-! Covering all triangles. At a fixed apex we only have to test the corners
of each rectangle of base endpoints. Indeed the sign of the derivative in
one endpoint can only switch from positive to negative. -/
def arm (l c y x : ℝ) := log (l-x) - log (c-x) - (y-c)/(c-x)

def edge (k n u l c y t x : ℝ) :=
    k - n*log (t-x) + u*arm l c y x

def turn (l c y t x : ℝ) :=
  ((t-x)/(c-x))*((y-l+(c-l)^2/(l-x))/(c-x))

lemma edge_der (k n u l c y t x : ℝ) (hl : x < l) (hc : l < c) (ht : c < t) :
    HasDerivAt (edge k n u l c y t)
      ((n-u*turn l c y t x)/(t-x)) x := by
  have hL := sub_pos.mpr hl
  have hC := sub_pos.mpr (hl.trans hc)
  have hT := sub_pos.mpr ((hl.trans hc).trans ht)
  have hd (a : ℝ) : HasDerivAt (fun x : ℝ => a-x) (-1) x := (hasDerivAt_id' x).const_sub _
  have ha := (((hd l).log hL.ne').fun_sub ((hd c).log hC.ne')).fun_sub
     ((hasDerivAt_const x (y-c)).div (hd c) hC.ne')
  convert ((((hd t).log hT.ne').const_mul n).const_sub k).fun_add (ha.const_mul u) using 1
  all_goals try rfl
  unfold turn
  field_simp
  ring

lemma turn_mono {l c y t a b : ℝ} (hab : a ≤ b) (hl : b < l)
    (hc : l < c) (hy : l < y) (ht : c < t) : turn l c y t a ≤ turn l c y t b := by
  have hb := sub_pos.mpr hl
  have ha := sub_pos.mpr (hab.trans_lt hl)
  have hbc := sub_pos.mpr (hl.trans hc)
  have hac := sub_pos.mpr ((hab.trans_lt hl).trans hc)
  have hyt := sub_pos.mpr hy
  have hb' := sub_pos.mpr ((hl.trans hc).trans ht)
  unfold turn
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · rw [div_le_div_iff₀ hac hbc]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr ht.le)]
  · apply div_le_div₀
    · positivity
    · exact add_le_add le_rfl (div_le_div_of_nonneg_left (sq_nonneg _) hb (by linarith))
    · exact hbc
    · linarith

lemma edge_min {k n u l c y t a b x : ℝ} (hu : 0 ≤ u)
    (hl : b < l) (hc : l < c) (hy : l < y) (ht : c < t)
    (hx : x ∈ Icc a b) (ha : 0 ≤ edge k n u l c y t a) (hb : 0 ≤ edge k n u l c y t b) :
    0 ≤ edge k n u l c y t x := by
  by_contra! h
  obtain ⟨hax,hxb⟩ := hx
  rcases hax.eq_or_lt with e|hax
  · exact h.not_ge (e ▸ ha)
  rcases hxb.eq_or_lt with e|hxb
  · exact h.not_ge (e.symm ▸ hb)
  have slope {v w : ℝ} (hv : v < w) (hw : w ≤ b) :=
    exists_hasDerivAt_eq_slope (edge k n u l c y t) (fun z => (n-u*turn l c y t z)/(t-z))
      hv (fun z hz => (edge_der k n u l c y t z ((hz.2.trans hw).trans_lt hl)
        hc ht).continuousAt.continuousWithinAt)
      (fun z hz => edge_der k n u l c y t z ((hz.2.le.trans hw).trans_lt hl) hc ht)
  obtain ⟨v,hv,dv⟩ := slope hax hxb.le
  obtain ⟨w,hw,dw⟩ := slope hxb le_rfl
  have htv : 0 < t-v := by linarith [hv.2]
  have htw : 0 < t-w := by linarith [hw.2]
  have e₁ := (div_lt_iff₀ htv).mp (dv.trans_lt
    (div_neg_of_neg_of_pos (sub_neg.mpr (h.trans_le ha)) (sub_pos.mpr hax)))
  have e₂ := (lt_div_iff₀ htw).mp (dw.trans_gt
    (div_pos (sub_pos.mpr (h.trans_le hb)) (sub_pos.mpr hxb)))
  have e := turn_mono (hv.2.trans hw.1).le (hw.2.trans hl) hc hy ht
  linarith [mul_le_mul_of_nonneg_left e hu]

def Rule.score (b : Rule) (i j : Bool) (s t : ℝ) :=
  b.level i j s t + b.u.v*arm b.l.v b.c.v b.y.v s +
    b.v.v*arm (-b.r.v) (-b.c.v) (-b.y.v) (-t)

structure Box where
  s : V
  S : V
  t : V
  T : V
  y : V
  Y : V

def Box.mem (z : Box) (s t y : ℝ) : Prop :=
 s ∈ Icc z.s.v z.S.v ∧ t ∈ Icc z.t.v z.T.v ∧ y ∈ Icc z.y.v z.Y.v

def Rule.Corners (b : Rule) (z : Box) (i j : Bool) : Prop :=
  0 ≤ b.score i j z.s.v z.t.v ∧ 0 ≤ b.score i j z.s.v z.T.v ∧
  0 ≤ b.score i j z.S.v z.t.v ∧ 0 ≤ b.score i j z.S.v z.T.v

lemma level_eq (b : Rule) (i j : Bool) {s t : ℝ} (h : s < t) :
    b.level i j s t = b.base i j+b.p.N.v*log (2*W.v) - b.p.N.v*log (t-s) := by
  have := wp
  rw [Rule.level,Real.log_div (by positivity) (sub_ne_zero.mpr h.ne')]
  ring

lemma Rule.in_box {b : Rule} {z : Box} {i j : Bool} {s t : ℝ}
    (hb : b.Valid) (hl : z.S.v < b.l.v) (hr : b.r.v < z.t.v)
    (h₁ : b.l.v < b.c.v) (h₂ : b.c.v < b.r.v) (h₃ : b.l.v < b.y.v) (h₄ : b.y.v < b.r.v)
    (hs : s ∈ Icc z.s.v z.S.v) (ht : t ∈ Icc z.t.v z.T.v)
    (ha : b.Corners z i j) : 0 ≤ b.score i j s t := by
  let k := b.base i j+b.p.N.v*log (2*W.v)
  have hs' : z.S.v < b.c.v := hl.trans h₁
  have ht' : b.c.v < z.t.v := h₂.trans hr
  have row (r : ℝ) (h : z.t.v ≤ r)
      (h0 : 0 ≤ b.score i j z.s.v r) (h1 : 0 ≤ b.score i j z.S.v r) :
      0 ≤ b.score i j s r := by
    let w := k+b.v.v*arm (-b.r.v) (-b.c.v) (-b.y.v) (-r)
    have he (a : ℝ) (e : a ≤ z.S.v) :
        b.score i j a r = edge w b.p.N.v b.u.v b.l.v b.c.v b.y.v r a := by
      rw [Rule.score,level_eq _ _ _ ((e.trans_lt hs').trans (ht'.trans_le h))]
      unfold edge w k
      ring
    rw [he _ (hs.1.trans hs.2)] at h0
    rw [he _ le_rfl] at h1
    rw [he _ hs.2]
    exact edge_min hb.posL hl h₁ h₃ (ht'.trans_le h) hs h0 h1
  have a := row _ le_rfl ha.1 ha.2.2.1
  have d := row _ (ht.1.trans ht.2) ha.2.1 ha.2.2.2
  let w := k+b.u.v*arm b.l.v b.c.v b.y.v s
  have he (r : ℝ) (e : z.t.v ≤ r) :
      b.score i j s r = edge w b.p.N.v b.v.v (-b.r.v) (-b.c.v) (-b.y.v) (-s) (-r) := by
    rw [Rule.score,level_eq _ _ _ ((hs.2.trans_lt hs').trans (ht'.trans_le e))]
    unfold edge w k
    rw [show -s - -r = r-s by ring]
    ring
  rw [he _ le_rfl] at a
  rw [he _ (ht.1.trans ht.2)] at d
  rw [he _ ht.1]
  exact edge_min hb.posR (neg_lt_neg hr) (neg_lt_neg h₂) (neg_lt_neg h₄)
    (neg_lt_neg (hs.2.trans_lt hs')) ⟨neg_le_neg ht.2,neg_le_neg ht.1⟩ d a

structure Over (F : ℝ → ℝ) (s t y : ℝ) : Prop where
  yi : y ∈ Ioo (-1:ℝ) 1
  yl : s ≤ y
  yr : y ≤ t
  apex : 0 ≤ F y
  left : ∀ l ∈ Ioo s y, log (l-s) - log (y-s) ≤ F l
  right : ∀ r ∈ Ioo y t, log (t-r) - log (t-y) ≤ F r

def Certifies (i j : Bool) (s t y : ℝ) : Prop :=
 ∀ f, Potential f → Over (totalLog f i j) s t y →
   ∃ p : Trial, (∀ x ∈ Ioo (-1:ℝ) 1, -1 ≤ p.val x) ∧ 0 ≤ gain p s t (totalLog f i j)

lemma arm_tan {s y l c : ℝ} (hy : s < y) (hc : s < c) :
    arm l c y s ≤ log (l-s) - log (y-s) := by
  have hY := sub_pos.mpr hy
  have hC := sub_pos.mpr hc
  have h := Real.log_le_sub_one_of_pos (div_pos hY hC)
  rw [Real.log_div hY.ne' hC.ne',div_sub_one hC.ne',sub_sub_sub_cancel_right] at h
  unfold arm
  linarith

def Rule.rate (b : Rule) (s t m : ℝ) :=
  b.e.v*m + b.u.v/(b.c.v-s)-b.v.v/(t-b.c.v)

lemma Rule.gain_mid {i j : Bool} {b : Rule} {s t y m : ℝ} {F : ℝ → ℝ}
    (hb : b.Valid) (hl : b.l.v ∈ Ioo s y) (hr : b.r.v ∈ Ioo y t)
    (hc : b.c.v ∈ Ioo s t) (h : Over F s t y) (hm : Tangent F b.c.v m)
    (he : b.level i j s t + b.atNodes F m ≤ gain b.p s t F)
    (ha : 0 ≤ b.score i j s t) (hd : 0 ≤ (b.y.v-y)*b.rate s t m) :
    0 ≤ gain b.p s t F := by
  have hu := (arm_tan (l:=b.l.v) (hl.1.trans hl.2) hc.1).trans (h.left _ hl)
  have hv : arm (-b.r.v) (-b.c.v) (-y) (-t) ≤ F b.r.v := by
    have hg := arm_tan (l:=-b.r.v) (neg_lt_neg (hr.1.trans hr.2)) (neg_lt_neg hc.2)
    rw [show -b.r.v - -t = t-b.r.v by ring,show -y - -t = t-y by ring] at hg
    exact hg.trans (h.right _ hr)
  have hw : 0 ≤ F b.c.v + (y-b.c.v)*m := h.apex.trans (hm _ h.yi)
  apply le_trans _ he
  simp only [Rule.score,Rule.rate,Rule.atNodes,arm,show -b.c.v - -t = t-b.c.v by ring,
    div_eq_mul_inv] at ha hd hu hv ⊢
  have h₁ := hb.posL
  have h₂ := hb.posR
  have h₃ := hb.posE
  linear_combination ha+hd+b.u.v*hu+b.v.v*hv+b.e.v*hw

lemma choose_rate {a b : Rule} {s t y : ℝ} (m : ℝ)
    (h : a.c.v ∈ Ioo s t) (hc : b.c.v=a.c.v)
    (hy : y ∈ Icc a.y.v b.y.v) (ha : 0 < a.e.v) (hb : 0 < b.e.v)
    (hl : a.u.v*b.e.v ≤ b.u.v*a.e.v) (hr : b.v.v*a.e.v ≤ a.v.v*b.e.v) :
    0 ≤ (a.y.v-y)*a.rate s t m ∨ 0 ≤ (b.y.v-y)*b.rate s t m := by
  rcases le_total (a.rate s t m) 0 with hu|hu
  · exact Or.inl (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hy.1) hu)
  right
  apply mul_nonneg (sub_nonneg.mpr hy.2)
  apply nonneg_of_mul_nonneg_left _ ha
  have h1 := div_le_div_of_nonneg_right hl (sub_nonneg.mpr h.1.le)
  have h2 := div_le_div_of_nonneg_right hr (sub_nonneg.mpr h.2.le)
  simp only [Rule.rate,hc,div_eq_mul_inv] at hu h1 h2 ⊢
  linear_combination b.e.v*hu + h1 + h2

def Rule.basV (b : Rule) (i j : Bool) : V :=
 let f (u : V) (k : Bool) :=
   if k then b.u*(1+u*b.l).ln+b.v*(1+u*b.r).ln+
     b.e*((1+u*b.c).ln+(b.y-b.c)*(u/(1+u*b.c))) else b.p.ml u
 b.p.cost+D*b.p.mom 2-f 1 i-f (-1) j

lemma Rule.basV_eq (b : Rule) (i j : Bool) : (b.basV i j).v = b.base i j := by
  have he := b.p.ml_eq 1 (Or.inl V.one_v)
  have hm := b.p.ml_eq (-1) (by simp)
  cases i <;> cases j <;>
    simp only [basV,base,corr,nodeLog,atNodes,V.sub_v,V.add_v,V.mul_v,V.div_v,
      V.ln_v,he,hm,V.neg_v,V.one_v,lg,Bool.false_eq_true,ite_false,ite_true]

def Rule.levV (b : Rule) (i j : Bool) (s t : V) : V :=
  b.basV i j + b.p.N * (2*W/(t-s)).ln

lemma Rule.levV_eq (b : Rule) (i j : Bool) (s t : V) :
    (b.levV i j s t).v = b.level i j s.v t.v := by
  simp only [levV,level,basV_eq,V.add_v,V.mul_v,V.ln_v,V.div_v,V.v2,V.sub_v]

def Rule.scoreV (b : Rule) (i j : Bool) (s t : V) : V :=
  b.levV i j s t + b.u*((b.l-s).ln-(b.c-s).ln-(b.y-b.c)/(b.c-s)) +
    b.v*((t-b.r).ln-(t-b.c).ln+(b.y-b.c)/(t-b.c))

lemma Rule.scoreV_eq (b : Rule) (i j : Bool) (s t : V) :
    (b.scoreV i j s t).v = b.score i j s.v t.v := by
  simp only [scoreV,score,levV_eq,arm,V.sub_v,V.add_v,V.mul_v,V.ln_v,V.div_v]
  rw [show -b.r.v - -t.v = t.v-b.r.v by ring,show -b.c.v - -t.v = t.v-b.c.v by ring]
  ring

def Rule.corners (b : Rule) (z : Box) (i j : Bool) :=
  (b.scoreV i j z.s z.t).good && (b.scoreV i j z.s z.T).good &&
  (b.scoreV i j z.S z.t).good && (b.scoreV i j z.S z.T).good
lemma Rule.corners_spec {b : Rule} {z : Box} {i j : Bool} (h : b.corners z i j) :
    b.Corners z i j := by
  simp only [corners,Bool.and_eq_true] at h
  simpa only [scoreV_eq,Corners] using
    And.intro (V.good_spec h.1.1.1) (And.intro (V.good_spec h.1.1.2)
      (And.intro (V.good_spec h.1.2) (V.good_spec h.2)))

def Box.mid (z : Box) := (z.y+z.Y)/2

structure Sample where
  p : Trial
  l : V
  r : V
  e : V
  E : V
  m : ℕ
  n : ℕ
  m' : ℕ
  n' : ℕ

def Sample.mid (x : Sample) (z : Box) (i j : Bool) :=
 let a := blend x.p x.l x.r z.mid z.y x.e
 let b := blend x.p x.l x.r z.mid z.Y x.E
 z.S.lt x.l && x.r.lt z.t && x.l.lt z.y && z.Y.lt x.r && x.l.lt x.r &&
   x.e.pos && x.E.pos && (a.u*x.E).below (b.u*x.e) && (b.v*x.e).below (a.v*x.E) &&
   PolyCheck.check a x.m x.n && PolyCheck.check b x.m' x.n' &&
   a.corners z i j && b.corners z i j

set_option maxRecDepth 4000 in
lemma Sample.mid_spec {x : Sample} {z : Box} {i j : Bool}
    (h : x.mid z i j) {s t y : ℝ} (hz : z.mem s t y) : Certifies i j s t y := by
  let a := blend x.p x.l x.r z.mid z.y x.e
  let b := blend x.p x.l x.r z.mid z.Y x.E
  simp only [mid,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩,hlr⟩,he⟩,hE⟩,hr₁⟩,hr₂⟩,va⟩,vb⟩,ca⟩,cb⟩ := h
  have ha : a.Valid := blend_spec hlr va
  have hb : b.Valid := blend_spec hlr vb
  have hl := V.lt_of h₁
  have hr := V.lt_of h₂
  have hly := V.lt_of h₃
  have hry := V.lt_of h₄
  obtain ⟨hs,ht,hy⟩ := hz
  have hy' := hy.1.trans hy.2
  have hc₁ : x.l.v < z.mid.v := by rw [Box.mid,V.div_v,V.add_v,V.v2]; linarith
  have hc₂ : z.mid.v < x.r.v := by rw [Box.mid,V.div_v,V.add_v,V.v2]; linarith
  have hc : z.mid.v ∈ Ioo s t :=
    ⟨(hs.2.trans_lt hl).trans hc₁,hc₂.trans (hr.trans_le ht.1)⟩
  have hh : x.l.v ∈ Ioo s y := ⟨hs.2.trans_lt hl,hly.trans_le hy.1⟩
  have hk : x.r.v ∈ Ioo y t := ⟨hy.2.trans_lt hry,hr.trans_le ht.1⟩
  intro f hf ho
  obtain ⟨m,hm,hg⟩ := hf.total_bound ha.cen i j
  have e₁ := V.le_of hr₁
  have e₂ := V.le_of hr₂
  rw [V.mul_v,V.mul_v] at e₁ e₂
  refine ⟨x.p,ha.support,?_⟩
  rcases choose_rate (a:=a) (b:=b) m hc rfl (y:=y) hy (V.pos_spec he) (V.pos_spec hE)
      e₁ e₂ with h|h
  · have hw := Rule.in_box ha hl hr hc₁ hc₂ hly (hy'.trans_lt hry) hs ht
      (Rule.corners_spec ca)
    exact Rule.gain_mid (i:=i) (j:=j) (b:=a) ha hh hk hc ho hm (hg a s t ha rfl) hw h
  · have hw := Rule.in_box hb hl hr hc₁ hc₂ (hly.trans_le hy') hry hs ht
      (Rule.corners_spec cb)
    exact Rule.gain_mid (i:=i) (j:=j) (b:=b) hb hh hk hc ho hm (hg b s t hb rfl) hw h

lemma Over.side {F : ℝ → ℝ} {s t y x a b : ℝ} (h : Over F s t y)
    (hs : s ≤ a) (hx : a < x) (hxy : x ≤ y) (hy : y ≤ b) :
    log (x-a)-log (b-a) ≤ F x := by
  have Ha := sub_pos.mpr hx
  have Hb := sub_pos.mpr (hx.trans_le (hxy.trans hy))
  have Hs := sub_pos.mpr (hs.trans_lt hx)
  have Hy := sub_pos.mpr ((hs.trans_lt hx).trans_le hxy)
  have hv : (x-a)/(b-a) ≤ (x-s)/(y-s) := by
    rw [div_le_div_iff₀ Hb Hy]
    nlinarith only [mul_nonneg Hs.le (sub_nonneg.mpr hy),
       mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hxy)]
  have hu := Real.log_le_log (div_pos Ha Hb) hv
  rw [Real.log_div Ha.ne' Hb.ne',Real.log_div Hs.ne' Hy.ne'] at hu
  refine hu.trans ?_
  rcases hxy.eq_or_lt with he|he
  · rw [he,sub_self]
    exact h.apex
  exact h.left x ⟨hs.trans_lt hx,he⟩

def Sample.side (x : Sample) (z : Box) (i j : Bool) :=
 let b := blend x.p x.l x.r z.y z.y 0
 z.S.lt x.l && x.r.below z.y && x.l.lt x.r &&
   PolyCheck.check b x.m x.n &&
   (b.levV i j z.s z.T + b.u*((x.l-z.S).ln-(z.Y-z.S).ln) +
                         b.v*((x.r-z.S).ln-(z.Y-z.S).ln)).good

set_option maxRecDepth 4000 in
lemma Sample.side_spec {x : Sample} {z : Box} {i j : Bool}
    (h : x.side z i j) {s t y : ℝ} (hz : z.mem s t y) : Certifies i j s t y := by
  let b := blend x.p x.l x.r z.y z.y 0
  simp only [side,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hl,hr⟩,hlr⟩,hc⟩,ha⟩ := h
  have hb : b.Valid := blend_spec hlr hc
  have hl' := V.lt_of hl
  have hr' := V.le_of hr
  have hlr' := V.lt_of hlr
  obtain ⟨hs,ht,hy⟩ := hz
  intro f hf ho
  obtain ⟨m,hm,hg⟩ := hf.total_bound hb.cen i j
  refine ⟨b.p,hb.support,le_trans ?_ (hg b s t hb rfl)⟩
  have hu := ho.side hs.2 hl' ((hlr'.trans_le hr').le.trans hy.1) hy.2
  have hv := ho.side hs.2 (hl'.trans hlr') (hr'.trans hy.1) hy.2
  have hst := ((hs.2.trans_lt hl').trans hlr').trans_le ((hr'.trans hy.1).trans ho.yr)
  have he : 0 < t-s := sub_pos.mpr hst
  have hw := wp
  have hw' := sub_pos.mpr ((hs.1.trans_lt hst).trans_le ht.2)
  have hlog := Real.log_le_log (div_pos (show 0 < 2*W.v by positivity) hw')
    (div_le_div_of_nonneg_left (by positivity) he (sub_le_sub ht.2 hs.1))
  have hN : 0 ≤ b.p.N.v := by rw [← hb.mass]; exact add_nonneg (add_nonneg hb.posL hb.posR) hb.posE
  have he₀ : b.e.v = 0 := V.zero_v
  have hw₀ := V.good_spec ha
  simp only [V.add_v,V.sub_v,V.mul_v,V.ln_v,Rule.levV_eq] at hw₀
  change 0 ≤ b.level i j z.s.v z.T.v + b.u.v*(log (b.l.v-z.S.v)-log (z.Y.v-z.S.v)) +
    b.v.v*(log (b.r.v-z.S.v)-log (z.Y.v-z.S.v)) at hw₀
  rw [Rule.atNodes,he₀,zero_mul,add_zero]
  rw [Rule.level] at hw₀ ⊢
  have hl₀ := hb.posL
  have hr₀ := hb.posR
  change log (b.l.v-z.S.v)-_ ≤ totalLog f i j b.l.v at hu
  change log (b.r.v-z.S.v)-_ ≤ totalLog f i j b.r.v at hv
  linear_combination hw₀ + b.p.N.v*hlog + b.u.v*hu + b.v.v*hv

/- The covering is encoded as binary trees. A node cuts the current box in
two equal halves in one coordinate. A leaf contains a trial cubic, two nodes,
two weights and the choices of polynomial tests. All of these are just
hints. The predicate checked below contains all the inequalities. -/
namespace Survey

def LocalCase := ∀ s t y : ℝ, |s+W.v| ≤ 1/1000 → |t-W.v| ≤ 1/1000 →
    0 ≤ y → y ≤ 2/1000 → Certifies true true s t y

def Cover (z : Box) (i j : Bool) : Prop :=
 LocalCase → ∀ s t y, 0 ≤ y → z.mem s t y → Certifies i j s t y

def near (z : Box) (i j : Bool) :=
 let a : V := 1/1000
 i && j && V.below (-a) (z.s+W) && V.below (z.S+W) a &&
   V.below (-a) (z.t-W) && V.below (z.T-W) a && V.below z.Y (2*a)

lemma near_spec {z : Box} {i j : Bool} (h : near z i j) : Cover z i j := by
  intro hp s t y hy hz
  simp only [near,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hi,hj⟩,h₁⟩,h₂⟩,h₃⟩,h₄⟩,h₅⟩ := h
  rw [hi,hj]
  have ha := V.le_of h₁
  have hb := V.le_of h₂
  have hc := V.le_of h₃
  have hd := V.le_of h₄
  have he := V.le_of h₅
  simp only [V.neg_v,V.add_v,V.sub_v,V.div_v,V.mul_v,V.v2,V.one_v,show (1000:V).v=1000 by exact Nat.cast_ofNat (n:=1000)]
    at ha hb hc hd he
  apply hp s t y _ _ hy
  · exact hz.2.2.2.trans (by linarith)
  · rw [abs_le]; exact ⟨ha.trans (add_le_add_left hz.1.1 _),
      (add_le_add_left hz.1.2 _).trans hb⟩
  · rw [abs_le]; exact ⟨hc.trans (sub_le_sub hz.2.1.1 le_rfl),
      (sub_le_sub hz.2.1.2 le_rfl).trans hd⟩

def child (z : Box) (k : ℕ) (b : Bool) : Box :=
 if Nat.beq k 1 then
   let m := (z.s+z.S)/2
   if b then { z with s := m } else { z with S := m }
 else if Nat.beq k 2 then
   let m := (z.t+z.T)/2
   if b then { z with t := m } else { z with T := m }
 else
   let m := (z.y+z.Y)/2
   if b then { z with y := m } else { z with Y := m }

set_option maxRecDepth 3000 in
lemma halves {z : Box} (k : ℕ) {s t y : ℝ} (hz : z.mem s t y) :
    (child z k false).mem s t y ∨ (child z k true).mem s t y := by
  obtain ⟨hs,ht,hy⟩ := hz
  simp only [child,Bool.false_eq_true,ite_true,ite_false]
  split
  · rcases le_total s ((z.s+z.S)/2).v with h|h
    · exact Or.inl ⟨⟨hs.1,h⟩,ht,hy⟩
    · exact Or.inr ⟨⟨h,hs.2⟩,ht,hy⟩
  split
  · rcases le_total t ((z.t+z.T)/2).v with h|h
    · exact Or.inl ⟨hs,⟨ht.1,h⟩,hy⟩
    · exact Or.inr ⟨hs,⟨h,ht.2⟩,hy⟩
  rcases le_total y ((z.y+z.Y)/2).v with h|h
  · exact Or.inl ⟨hs,ht,⟨hy.1,h⟩⟩
  · exact Or.inr ⟨hs,ht,⟨h,hy.2⟩⟩

lemma join (k : ℕ) {z : Box} {i j : Bool}
    (h : Cover (child z k false) i j) (g : Cover (child z k true) i j) : Cover z i j := by
  intro hp s t y hy hz
  exact (halves k hz).elim (h hp s t y hy) (g hp s t y hy)

def readCode (w n i : ℕ) :=
 Nat.land (Nat.shiftRight n (Nat.mul i w)) (Nat.sub (Nat.shiftLeft 1 w) 1)

def pivot (i n : ℕ) :=
 if Nat.beq (Nat.land n 1) 0 then readCode 10 (Nat.shiftRight n 1) i
 else match readCode 4 (Nat.shiftRight n 1) i with
 | 0 => 0
 | 1 => 1
 | 2 => 65
 | 3 => 17
 | 4 => 33
 | 5 => 256
 | 6 => 9
 | 7 => 97
 | 8 => 129
 | 9 => 49
 | 10 => 5
 | 11 => 113
 | 12 => 25
 | 13 => 81
 | 14 => 41
 | _ => 121

/- The first 16 bits give three bit counts. Next come six signed offsets
for the cubic and the nodes, two nonnegative weights, then four polynomial
test indices, either directly or via a short table. Bit order is low first. -/
def hint (n : ℕ) : Sample :=
 let w := Nat.land n 31
 let den := Nat.land (Nat.shiftRight n 5) 31
 let e := Nat.land (Nat.shiftRight n 10) 63
 let a := Nat.shiftRight n 16
 let b := Nat.shiftRight a (Nat.mul 6 w)
 let c := Nat.shiftRight b (Nat.mul 2 e)
 let d := grid 68265369669767500000000000000000000000000000000000
 let x (i : ℕ) := (V.num (readCode w a i) - V.num (Nat.shiftLeft 1 (Nat.sub w 1))) /
                   V.num (Nat.shiftLeft 1 den)
 let y (i : ℕ) := V.num (readCode e b i) / V.num (Nat.shiftLeft 1 e)
 ⟨⟨1+x 0,4*x 1,4*x 2,6*x 3⟩,x 4-d,x 5+d,y 0,y 1,pivot 0 c,pivot 1 c,pivot 2 c,pivot 3 c⟩

/- The two low bits specify a leaf (0) or a split (1, 2, 3). For a split
the next 14 bits locate the right subtree. For a leaf the next bit selects
the central theorem or an explicit trial. The soundness proof does not
assume that the encoding is well formed or that subtrees are disjoint. -/
def verify (i j side : Bool) : ℕ → ℕ → Box → Bool
 | 0, _, _ => false
 | k+1, n, z =>
   let d := Nat.land n 3
   if Nat.beq d 0 then
     if Nat.beq (Nat.land n 4) 0 then near z i j else
     let x := hint (Nat.shiftRight n 3)
     if side then x.side z i j else x.mid z i j
   else
     let b := Nat.shiftRight n 16
     let c := Nat.shiftRight b (Nat.land (Nat.shiftRight n 2) 16383)
     verify i j side k b (child z d false) && verify i j side k c (child z d true)

lemma verify_spec {i j side : Bool} {k n : ℕ} {z : Box}
    (h : verify i j side k n z) : Cover z i j := by
  induction k generalizing n z with
  | zero => simp [verify] at h
  | succ k ih =>
    simp only [verify] at h
    split at h
    · split at h
      · exact near_spec h
      split at h
      · exact fun _ _ _ _ _ hz => Sample.side_spec h hz
      · exact fun _ _ _ _ _ hz => Sample.mid_spec h hz
    rw [Bool.and_eq_true] at h
    exact join (Nat.land n 3) (ih h.1) (ih h.2)

def start (i j side : Bool) : Box :=
 let v : V := 4/5
 let t : V := if j then 1 else v
 let a : V := 3/5
 ⟨if i then -1 else -v,-v,v,t,if side then a else 0,if side then t else a⟩

def route (z : Box) : ℕ → ℕ → Box
 | 0,_ => z
 | d+1,p => child (route z d (Nat.shiftRight p 3)) (Nat.add 1 (Nat.land (Nat.shiftRight p 1) 3))
   (Nat.beq (Nat.land p 1) 1)

def sector (i j side : Bool) := Cover (start i j side) i j

lemma survey (main : ∀ i j side, sector i j side) (loc : LocalCase)
    {i j : Bool} {s t y : ℝ} (hl : -1 ≤ s) (hr : t ≤ 1) (hs : s ≤ -(4/5))
    (ht : 4/5 ≤ t) (as : i = false → s = -(4/5)) (at' : j = false → t = 4/5)
    (hy : 0 ≤ y) (hyt : y ≤ t) : Certifies i j s t y := by
  have hs₀ : (if i then (-1:V) else -(4/5:V)).v ≤ s := by
    cases i <;> simp only [Bool.false_eq_true,ite_false,ite_true,V.neg_v,V.div_v,V.v4,V.v5,
      V.one_v] <;> first | exact hl | exact (as rfl).symm.le
  have ht₀ : t ≤ (if j then (1:V) else (4/5:V)).v := by
    cases j <;> simp only [Bool.false_eq_true,ite_false,ite_true,V.div_v,V.v4,V.v5,V.one_v] <;>
      first | exact hr | exact (at' rfl).le
  have hs₁ : s ≤ (-(4/5:V)).v := by simpa only [V.neg_v,V.div_v,V.v4,V.v5] using hs
  have ht₁ : (4/5:V).v ≤ t := by simpa only [V.div_v,V.v4,V.v5] using ht
  rcases le_total y (3/5:V).v with h|h
  · exact main i j false loc _ _ _ hy ⟨⟨hs₀,hs₁⟩,⟨ht₁,ht₀⟩,by simpa only [start,
      Bool.false_eq_true,ite_false,V.zero_v] using (show y ∈ Icc (0:ℝ) (3/5:V).v from ⟨hy,h⟩)⟩
  exact main i j true loc _ _ _ hy ⟨⟨hs₀,hs₁⟩,⟨ht₁,ht₀⟩,h,hyt.trans ht₀⟩

end Survey

end Lobe.Dual
end
