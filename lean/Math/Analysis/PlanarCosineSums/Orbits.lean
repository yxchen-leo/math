module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Analysis.PlanarCosineSums.Displacements

-- Reorganized for Lean 4.35.0. See NOTICE for sources and credits.

@[expose] public section

-- 15. Prescribing the angles of two terms of a triple and optimizing the third.
noncomputable section
namespace HexWave
open Real Set Filter Finset
open scoped Topology

variable {s : Finset Plane} {c : Coefs} {u : Plane}

def Form (u : Plane) (c : Coefs) (A B D : ℝ) : Prop :=
  ∀ z : Plane, val (orbit u) c z =
   2*(‖c u‖*cos (A+dot u z)+‖c (rot u)‖*cos (B+dot (rot u) z)+
      ‖c (rot (rot u))‖*cos (D+dot (rot (rot u)) z))

lemma real_pair (h : Herm s c) (hu : u ∈ s) (z : Plane) :
    (c u*ch u z).re+(c (-u)*ch (-u) z).re =
    2*‖c u‖*cos ((c u).arg + dot u z) := by
  rw [h u hu,neg_ch,← star_mul',Complex.star_def,Complex.conj_re,
    Complex.mul_re,ch_re,ch_im,Real.cos_add]
  linear_combination -2*cos (dot u z)*(Complex.norm_mul_cos_arg (c u)) +
    2*sin (dot u z)*(Complex.norm_mul_sin_arg (c u))

lemma form_exists (h : Shell s) (hr : ∀ v ∈ s, rot v ∈ s) (hc : Herm s c) (hu : u ∈ s) :
    ∃ A B D, Form u c A B D ∧ -π ≤ A+B+D ∧ A+B+D ≤ π := by
  let A := (c u).arg
  let B := (c (rot u)).arg
  let D := (c (rot (rot u))).arg
  obtain ⟨n,hn,_⟩ := existsUnique_sub_zsmul_mem_Ico (show 0 < 2*π by positivity) (A+B+D) (-π)
  rw [zsmul_eq_mul] at hn
  refine ⟨A,B,D-n*(2*π),?_,by linarith [hn.1],by linarith [hn.2]⟩
  intro z
  rw [show D - ↑n*(2*π)+dot (rot (rot u)) z = (D+dot (rot (rot u)) z)-n*(2*π) by ring,
    Real.cos_sub_int_mul_two_pi]
  unfold val spec
  rw [sum_orbit _ (h.unit u hu)]
  simp only [Complex.add_re]
  unfold A B D
  linarith only [real_pair hc hu z,real_pair hc (hr _ hu) z,real_pair hc (hr _ (hr _ hu)) z]

lemma same_orbit (u : Plane) : orbit (-u) = orbit u := by
  ext v
  simp only [orbit,rot_neg,neg_neg,Finset.mem_insert,Finset.mem_singleton]
  tauto

lemma orient (h : Shell s) (hr : ∀ v ∈ s, rot v ∈ s) (hc : Herm s c) (hu : u ∈ s) :
    ∃ w ∈ s, ‖c w‖ = ‖c u‖ ∧ ‖c (rot w)‖ = ‖c (rot u)‖ ∧
      ‖c (rot (rot w))‖ = ‖c (rot (rot u))‖ ∧
      ∃ A B D, Form w c A B D ∧ 0 ≤ A+B+D ∧ A+B+D ≤ π := by
  obtain ⟨A,B,D,F,hl,hh⟩ := form_exists h hr hc hu
  by_cases hp : 0 ≤ A+B+D
  · exact ⟨u,hu,rfl,rfl,rfl,A,B,D,F,hp,hh⟩
  have h1 := norm_neg_herm hc hu
  have h2 : ‖c (rot (-u))‖ = ‖c (rot u)‖ := by rw [rot_neg,norm_neg_herm hc (hr _ hu)]
  have h3 : ‖c (rot (rot (-u)))‖ = ‖c (rot (rot u))‖ := by
    rw [rot_neg,rot_neg,norm_neg_herm hc (hr _ (hr _ hu))]
  refine ⟨-u,h.neg _ hu,h1,h2,h3,-A,-B,-D,?_,by linarith,by linarith⟩
  intro z
  rw [same_orbit,F z,h1,h2,h3]
  simp only [rot_neg,neg_dot,← neg_add,Real.cos_neg]

lemma set_pair {u : Plane} (hu : dot u u = 1) (A B D x y : ℝ) :
    ∃ z, A + dot u z = x ∧ B + dot (rot u) z = y ∧
        D+dot (rot (rot u)) z = A+B+D-x-y := by
  obtain ⟨a,b⟩ := dual_eq hu (x-A) (y-B)
  refine ⟨dual u (x-A) (y-B),by linarith,by linarith,?_⟩
  rw [rot2,sub_eq_add_neg,add_dot,neg_dot,neg_dot,a,b]
  ring

lemma signed_cos (r z : ℝ) (hz : 0 ≤ z) (hz' : z ≤ 1) :
    ∃ x : ℝ, cos x = -z ∧ -z ≤ cos (r-x) := by
  let t := Real.arccos (-z)
  have hc : cos t = -z := Real.cos_arccos (by linarith) (by linarith)
  by_cases h : -z ≤ cos (r-t)
  · exact ⟨t,hc,h⟩
  refine ⟨-t,by rw [cos_neg,hc],?_⟩
  rw [cos_sub,hc] at h
  rw [sub_neg_eq_add,cos_add,hc]
  nlinarith [cos_le_one r]

lemma min_two (b c t : ℝ) :
    ∃ y : ℝ, b*cos y+c*cos (t-y) = -√(b^2+c^2+2*b*c*cos t) := by
  let w : ℂ := ⟨b+c*cos t,c*sin t⟩
  have h1 : ‖w‖ * cos w.arg = b+c*cos t := Complex.norm_mul_cos_arg w
  have h2 : ‖w‖ * sin w.arg = c*sin t := Complex.norm_mul_sin_arg w
  have e : b^2+c^2+2*b*c*cos t = ‖w‖^2 := by
    calc
      _ = (b+c*cos t)^2+(c*sin t)^2 := by
        linear_combination -(c^2)*Real.sin_sq_add_cos_sq t
      _ = _ := by
        rw [← h1,← h2]
        linear_combination ‖w‖^2*(Real.sin_sq_add_cos_sq w.arg)
  refine ⟨w.arg+π,?_⟩
  rw [cos_sub,cos_add_pi,sin_add_pi,e,sqrt_sq (norm_nonneg _)]
  linear_combination cos w.arg*h1 + sin w.arg*h2 - ‖w‖*(Real.sin_sq_add_cos_sq w.arg)

lemma extreme {A B D a b d x t : ℝ} (hu : dot u u = 1) (F : Form u c A B D)
    (ha : 3*‖c u‖ = x*a) (hb : 3*‖c (rot u)‖ = x*b) (hd : 3*‖c (rot (rot u))‖ = x*d)
    (hx : 0 ≤ x) (hb0 : 0 ≤ b) (hd0 : 0 ≤ d) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    ∃ z, 3*val (orbit u) c z ≤ -2*x*(a*t+√(b^2+d^2-2*b*d*t)) := by
  obtain ⟨i,hi,hr⟩ := signed_cos (A+B+D) t ht ht'
  obtain ⟨j,hj⟩ := min_two b d (A+B+D-i)
  obtain ⟨z,hz,hz',hz''⟩ := set_pair hu A B D i j
  have hg : √(b^2+d^2-2*b*d*t) ≤ √(b^2+d^2+2*b*d*cos (A+B+D-i)) := by
    apply Real.sqrt_le_sqrt
    linarith only [mul_le_mul_of_nonneg_left hr (show 0 ≤ 2*b*d by positivity)]
  refine ⟨z,?_⟩
  rw [F z,hz,hz',hz'',hi]
  have hp := mul_le_mul_of_nonneg_left hg hx
  linear_combination -2*t*ha + 2*cos j*hb + 2*cos (A+B+D-i-j)*hd + 2*x*hj + 2*hp

lemma spread {A B D a b d x : ℝ} (h : Shell s) (hr : ∀ v ∈ s, rot v ∈ s)
    (hc : Herm s c) (hu : u ∈ s)
    (low : ∀ z, -1 < val s c z)
    (F : Form u c A B D) (ha : 3*‖c u‖ = x*a) (hb : 3*‖c (rot u)‖ = x*b)
    (hd : 3*‖c (rot (rot u))‖ = x*d)
    (hx : 0 ≤ x) (hb0 : 0 ≤ b) (hd0 : 0 ≤ d)
    (hv : mass (s \ orbit u) c = 2/3*(1-x^2)) :
    ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      x*(a*t + Real.sqrt (b^2+d^2-2*b*d*t)) < 3/2*(1-9/20*(1-x^2)) := by
  intro t ht ht'
  obtain ⟨z,hz⟩ := extreme (h.unit u hu) F ha hb hd hx hb0 hd0 ht ht'
  linarith only [conditional_low h hr hc hu low z,hz,hv]

end HexWave
end

-- 16. Force the three angles to coincide modulo a full turn, and average three displacements.
noncomputable section
namespace HexWave
open Real Set Filter Finset
open scoped Topology

variable {s : Finset Plane} {c : Coefs} {u : Plane} {A B D : ℝ}

lemma align (hu : dot u u = 1) (F : Form u c A B D)
    {d : ℝ} (e : 3*d=A+B+D) :
    ∃ z : Plane, ∀ r : Plane, val (orbit u) c (z+r) =
      2*(‖c u‖*cos (2*π/3+d+dot u r)+‖c (rot u)‖*cos (2*π/3+d+dot (rot u) r)+
        ‖c (rot (rot u))‖*cos (2*π/3+d+dot (rot (rot u)) r)) := by
  obtain ⟨z,hz,hz',hz''⟩ := set_pair hu A B D (2*π/3+d) (2*π/3+d)
  refine ⟨z,?_⟩
  intro r
  rw [F,dot_add,dot_add,dot_add,← add_assoc A,← add_assoc B,← add_assoc D,hz,hz',hz'',
    show A+B+D-(2*π/3+d)-(2*π/3+d)+dot (rot (rot u)) r =
      (2*π/3+d+dot (rot (rot u)) r)-2*π by linarith,Real.cos_sub_two_pi]

def amp (c : Coefs) (u : Plane) : ℝ := ‖c u‖ + ‖c (rot u)‖ + ‖c (rot (rot u))‖

lemma align_vals (hu : dot u u = 1) (F : Form u c A B D)
    {d : ℝ} (e : 3*d=A+B+D) :
    ∃ z : Plane, val (orbit u) c z = -amp c u*(cos d+√3*sin d) ∧
      val (orbit u) c (z+hop u) + val (orbit u) c (z+hop (rot u)) +
        val (orbit u) c (z+hop (rot (rot u))) = -3*amp c u*(betaR*cos d-gammaR*sin d) := by
  obtain ⟨z,hz⟩ := align hu F e
  refine ⟨z,?_,?_⟩
  · have he := hz 0
    simp only [add_zero,dot_zero] at he
    rw [he]
    unfold amp
    linear_combination (‖c u‖+‖c (rot u)‖+‖c (rot (rot u))‖)*(angle_cos d)
  have h1 : dot (rot u) u = -1/2 := by rw [dot_sym,dot_rot,hu]
  have h2 : dot (rot (rot u)) u = -1/2 := by rw [dot_sym,dot_rot2,hu]
  rw [hz,hz,hz]
  simp only [hop,dot_smul,rot_dot,h1,h2,dot_rot,dot_rot2,hu,mul_one,
    show -(19/5:ℝ)*(-1/2)=19/10 by norm_num]
  unfold amp
  linear_combination (‖c u‖+‖c (rot u)‖+‖c (rot (rot u))‖)*(angle_sum d)

lemma cor_bound (h : Shell s) (hr : ∀ v ∈ s, rot v ∈ s) (hc : Herm s c)
    (hu : u ∈ s) (low : ∀ z, -1 < val s c z)
    (F : Form u c A B D) (ht : 0 ≤ A+B+D) (ht' : A+B+D ≤ π)
    {x : ℝ} (hv : mass (s \ orbit u) c = 2/3*(1-x^2)) (hp : amp c u ≤ 1) :
    13/60*(1-x^2) ≤ (1-amp c u)*(1-193/200*amp c u) := by
  let d := (A+B+D)/3
  obtain ⟨z,he,he'⟩ := align_vals (h.unit u hu) F (show 3*d=A+B+D by unfold d; ring)
  apply angle_bnd hp (show 0 ≤ d from div_nonneg ht (by norm_num))
    (show d ≤ π/3 from div_le_div_of_nonneg_right ht' (by norm_num))
    (by nlinarith [sq_nonneg x])
  have h1 := conditional_pair h hr hc hu low z (hop u)
  have h2 := conditional_pair h hr hc hu low z (hop (rot u))
  have h3 := conditional_pair h hr hc hu low z (hop (rot (rot u)))
  have h4 := corr_sum _ (shell_out h u) c (h.unit u hu)
  rw [he] at h1 h2 h3
  rw [hv] at h4
  have h5 := congrArg (fun r => (1 + -amp c u * (cos d+√3*sin d))*r) he'
  linarith only [h1,h2,h3,h4,h5]

end HexWave
end

-- 17. Scalar inequalities for normalized orbit amplitudes.
noncomputable section
namespace HexWave
open Real Set Filter Finset
open scoped Topology

lemma agThree (u v w : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    27*u*v*w ≤ (u+v+w)^3 := by
  have h : 0 ≤ (u+v-2*w)^2 * (4*u+4*v+w) + 27*w*(u-v)^2 := by positivity
  linarith only [h]

lemma lBound {a b c w : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : a^2+b^2+c^2 = 3) (hw : 3*w = a+b+c) :
    0 ≤ w ∧ w ≤ 1 ∧ a*b*c ≤ 1 ∧ (a*b*c ≤ 2/3 ∨ a*b*c ≤ 4*w-3) ∧
    (a^4+b^4+c^4)/9 ≤ 1 - 2/3*(a*b*c) := by
  have w0 : 0 ≤ w := by linarith
  have hs : (3*w)^2 = (a+b+c)^2 := by rw [hw]
  have w1 : w ≤ 1 := by
    nlinarith only [sq_nonneg (a-b),sq_nonneg (b-c),sq_nonneg (c-a),sq_nonneg (w-1),h,hs]
  have L : (a*b*c)^2 ≤ ((3*w^2-1)/2)^3 := by
    have he : (3*w^2-1)/2 = (a*b+b*c+c*a)/3 := by linarith only [h,hs]
    rw [he]
    linarith only [agThree (a*b) (b*c) (c*a) (by positivity) (by positivity) (by positivity)]
  have l1 : a*b*c ≤ 1 := by
    have ht : (3*w^2-1)/2 ≤ 1 := by nlinarith [mul_nonneg w0 (sub_nonneg.mpr w1)]
    have he := L.trans ((Odd.pow_le_pow (show Odd 3 from by decide)).mpr ht)
    nlinarith only [he, sq_nonneg (a*b*c-1)]
  refine ⟨w0,w1,l1,?_,?_⟩
  · by_cases ht : w ≤ 11/12
    · left
      have he : (3*w^2-1)/2 ≤ (3*(11/12:ℝ)^2-1)/2 := by nlinarith
      have he' := L.trans ((Odd.pow_le_pow (show Odd 3 from by decide)).mpr he)
      nlinarith only [he',sq_nonneg (a*b*c-2/3)]
    right
    have hpos : 0 ≤ w-11/12 := by linarith
    have hpos' : 0 ≤ 1-w := by linarith
    have he : ((3*w^2-1)/2)^3 ≤ (4*w-3)^2 := by
      rw [← sub_nonneg]
      have eq : (4*w-3)^2 - ((3*w^2-1)/2)^3 =
          113373/8*(1-w)^6 + 225099*(w-11/12)*(1-w)^5 +
          833004*(w-11/12)^2*(1-w)^4 + 1296000*(w-11/12)^3*(1-w)^3 +
          922752*(w-11/12)^4*(1-w)^2 + 248832*(w-11/12)^5*(1-w) := by ring
      rw [eq]
      positivity
    apply le_of_sq_le_sq _ (by linarith : 0 ≤ 4*w-3)
    exact L.trans he
  · have e : (3*a*b*c)^2 ≤ (a^2*b^2+b^2*c^2+c^2*a^2)^2 := by
      have eh := congrArg (fun r : ℝ => 3*(a*b*c)^2*r) h
      linarith only [eh, sq_nonneg (a^2*b^2-b^2*c^2), sq_nonneg (b^2*c^2-c^2*a^2),
        sq_nonneg (c^2*a^2-a^2*b^2)]
    have e' := le_of_sq_le_sq e (by positivity)
    have e'' := congrArg (fun r : ℝ => r^2) h
    linarith only [e',e'']

lemma class_small {a b c x w : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : a^2+b^2+c^2 = 3) (hw : 3*w = a+b+c) (hx : 0 ≤ x) (hs : x ≤ 4/5)
    (cor : 13/60*(1-x^2) ≤ (1-x*w)*(1-193/200*(x*w))) :
    2/3*x^2*((a^4+b^4+c^4)/9) + 28/27*x*(a*b*c) ≤ 159/200 := by
  obtain ⟨w0,w1,L,Hh,P⟩ := lBound ha hb hc h hw
  have e := mul_le_mul_of_nonneg_left P (sq_nonneg x)
  have hx' : 0 ≤ 7/3-x := by linarith
  by_cases hal : x ≤ 2/3
  · have h1 := mul_nonneg (sub_nonneg.mpr L) (mul_nonneg hx hx')
    have h2 := mul_nonneg (sub_nonneg.mpr hal) hx
    linarith only [e,h1,h2,hal]
  rcases Hh with small | big
  · have h1 := mul_nonneg (sub_nonneg.mpr small) (mul_nonneg hx hx')
    have h2 := mul_nonneg (sub_nonneg.mpr hs) hx
    linarith only [e,h1,h2,hs]
  have hmid := mul_nonneg (show 0 ≤ x-2/3 by linarith) (sub_nonneg.mpr hs)
  have hline : x*w ≤ 101/200*x + 33/100 := by
    have p1 : x*w ≤ 1 := by nlinarith
    by_contra! hbad
    have c := mul_le_mul (show 1-x*w ≤ 1-(101/200*x+33/100) by linarith)
      (show 1-193/200*(x*w) ≤ 1-193/200*(101/200*x+33/100) by linarith)
      (by linarith) (by linarith)
    linarith only [cor,c,hmid,hal,hs]
  have h1 : x*(a*b*c) ≤ 4*(101/200*x+33/100)-3*x := by
    linarith only [mul_le_mul_of_nonneg_left big hx, hline]
  linarith only [e,mul_le_mul_of_nonneg_left h1 hx',hmid,hal,hs]

lemma big_lower {a b c x M : ℝ} (ha : 1 ≤ a)
    (h : a^2+b^2+c^2 = 3) (hx : 0 < x)
    (hi : ∀ z : ℝ, 0 ≤ z → z ≤ 1 →
      x*(a*z + Real.sqrt (b^2+c^2-2*b*c*z)) < 3/2*M) :
    x*(a^2+1) < 2*a*M := by
  have ap : 0 < a := by linarith
  let z := 1 - (3-a^2)/(4*a^2)
  have zl : 0 ≤ z := by
    unfold z
    rw [sub_nonneg, div_le_iff₀ (by positivity)]
    nlinarith
  have zu : z ≤ 1 := by
    unfold z
    have hp : 0 ≤ 3-a^2 := by nlinarith
    exact sub_le_self _ (by positivity)
  have hz : 4*a^2*z = 5*a^2-3 := by
    unfold z
    field_simp
    ring
  have he : (3-a^2)/(2*a) ≤ Real.sqrt (b^2+c^2-2*b*c*z) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [div_pow, div_le_iff₀ (by positivity)]
    have k := mul_nonneg (sq_nonneg (b-c)) (mul_nonneg zl (sq_nonneg a))
    have g : (3-a^2)^2 = (b^2+c^2)*(1-z)*(2*a)^2 := by
      have h1 : 3-a^2 = b^2+c^2 := by linarith
      calc
        _ = (3-a^2)*(b^2+c^2) := by rw [← h1]; ring
        _ = _ := by linear_combination (b^2+c^2)*hz
    linarith only [g,k]
  have y := hi z zl zu
  have e : x*(a*z+(3-a^2)/(2*a)) < 3/2*M :=
    lt_of_le_of_lt (by gcongr) y
  have ee := mul_lt_mul_of_pos_left e (show 0 < 4*a by positivity)
  have aux : 4*a*(x*(a*z+(3-a^2)/(2*a))) = 3*x*(a^2+1) := by
    unfold z
    field_simp
    ring
  linarith

lemma big_spread {a b c x w : ℝ} (ha : 1 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : a^2+b^2+c^2 = 3) (hw : 3*w = a+b+c)
    (hx : 4/5 ≤ x) (h1 : x ≤ 1)
    (hi : ∀ z : ℝ, 0 ≤ z → z ≤ 1 →
      x*(a*z + Real.sqrt (b^2+c^2-2*b*c*z)) < 3/2*(1-9/20*(1-x^2))) :
    15/16 < w := by
  have x0 : 0 < x := by linarith
  have a0 : 0 < a := by linarith
  have M : 1-9/20*(1-x^2) ≤ 21/20*x := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr h1),hx]
  have e := big_lower ha h x0 hi
  have ma : a^2+1 < 21/10*a := by
    apply lt_of_mul_lt_mul_left _ x0.le
    linarith only [e, mul_le_mul_of_nonneg_left M a0.le]
  have au : a < 11/8 := by
    by_contra! h0
    nlinarith only [ma,h0,sq_nonneg (a-11/8)]
  by_contra! hu
  have t := hi (4/5) (by norm_num) (by norm_num)
  have eh : (63/40-4/5*a)^2 ≤ b^2+c^2-2*b*c*(4/5) := by
    have k1 : 0 ≤ (45/16-a)^2-(b+c)^2 := by
      have he : 0 ≤ 45/16-a-(b+c) := by linarith
      nlinarith [mul_nonneg he (show 0 ≤ 45/16-a+(b+c) by linarith)]
    linarith only [h,k1,mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr au.le),ha,au]
  have y := Real.le_sqrt_of_sq_le eh
  linarith only [mul_le_mul_of_nonneg_left y x0.le,t,M]

lemma big_deviation {a b c w : ℝ}
    (ha : 1 ≤ a) (hb : b ≤ a) (hc : c ≤ a) (hw : 3*w = a+b+c)
    (h : a^2+b^2+c^2 = 3) (hw' : 15/16 < w) (w1 : w ≤ 1) :
    2/5*a*(1-w) ≤ (a-1)^2 := by
  let u := Real.sqrt (1-w)
  have hu : u^2 = 1-w := Real.sq_sqrt (by linarith)
  have u0 : 0 ≤ u := by positivity
  have u1 : u ≤ 1/4 := by nlinarith
  have v : 1-w^2 ≤ 2*(a-w)^2 := by
    have e := congrArg (fun z : ℝ => (z-a)^2) hw
    have e' := congrArg (fun z : ℝ => a*z) hw
    linarith only [e,e',h,mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hc)]
  have huv : 49/50*u ≤ a-w := by
    apply le_of_sq_le_sq _ (by linarith : 0 ≤ a-w)
    linarith only [v,hu,mul_nonneg (sub_nonneg.mpr hw'.le) (sub_nonneg.mpr w1),sq_nonneg u]
  have hau : 1+73/100*u ≤ a := by
    linarith only [hu,huv,mul_nonneg u0 (sub_nonneg.mpr u1)]
  have hp : 0 ≤ (a-(1+73/100*u)) * (a-1+73/100*u-2/5*u^2) := by
    apply mul_nonneg (sub_nonneg.mpr hau)
    linarith only [ha,u0,mul_nonneg u0 (sub_nonneg.mpr u1)]
  rw [← hu]
  linarith only [hp,sq_nonneg u,mul_nonneg (sq_nonneg u) (sub_nonneg.mpr u1)]

lemma class_large {a b c x w : ℝ}
    (ha : 1 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hab : b ≤ a) (hac : c ≤ a)
    (h : a^2+b^2+c^2 = 3) (hw : 3*w = a+b+c) (hx : 0 < x) (h1 : x ≤ 1)
    (hi : ∀ z : ℝ, 0 ≤ z → z ≤ 1 →
      x*(a*z + Real.sqrt (b^2+c^2-2*b*c*z)) < 3/2*(1-9/20*(1-x^2)))
    (cor : 13/60*(1-x^2) ≤ (1-x*w)*(1-193/200*(x*w))) : x ≤ 4/5 := by
  by_contra! hbig
  have W := big_spread ha hb hc h hw hbig.le h1 hi
  obtain ⟨_,w1,_⟩ := lBound (show 0 ≤ a by linarith) hb hc h hw
  have p1 : x*w ≤ 1 := by nlinarith
  by_cases hm : x ≤ 19/20
  · have wx := mul_lt_mul_of_pos_left W hx
    have e := mul_le_mul (show 1-x*w ≤ 1-(15/16*x) by linarith)
      (show 1-193/200*(x*w) ≤ 1-193/200*(15/16*x) by linarith)
      (by linarith) (by linarith)
    linarith only [cor,e,hm,hbig,mul_nonneg (sub_nonneg.mpr hbig.le) (sub_nonneg.mpr hm)]
  have hma := big_deviation ha hab hac hw h W w1
  have hs := big_lower ha h hx hi
  have a0 : 0 < a := by linarith
  have hp : x*(1+(1-w)/5) < 1-9/20*(1-x^2) := by
    apply lt_of_mul_lt_mul_left _ a0.le
    linarith only [hs,mul_le_mul_of_nonneg_left hma hx.le]
  have hpx : 1-x*w < 81/50*(1-x) := by
    linarith only [hp,h1,mul_nonneg (show 0 ≤ x-19/20 by linarith) (sub_nonneg.mpr h1)]
  have he := mul_le_mul (show 1-x*w ≤ 81/50*(1-x) from hpx.le)
    (show 1-193/200*(x*w) ≤ 3/25 by linarith)
    (by linarith) (by linarith)
  linarith only [he,cor,hpx,p1,mul_nonneg hx.le (sub_nonneg.mpr h1)]

end HexWave
end
