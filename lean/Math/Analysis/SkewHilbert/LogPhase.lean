module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Analysis.SkewHilbert.Moments

-- Adapted and reorganized for Lean 4.35.0. See NOTICE for attribution.

@[expose] public section

noncomputable section
namespace HilbertEdge
open OMA.S_oeis_a076823 Filter Asymptotics
open scoped InnerProductSpace Topology ComplexConjugate
open Complex MeasureTheory intervalIntegral
open scoped Real
variable {R : ℕ}

/-! Trial functions. The change of variable below is a complex shift of the
logarithm of the odds. Its validity is proved by integrating a derivative
identity on a compact rectangle. -/
def osc (A x : ℝ) := exp (↑(A * (Real.log x - Real.log (1-x))) * I)
def wave (m : ℕ) (A x : ℝ) := (bump x:ℂ)^m * osc A x

theorem bump_nn {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) : 0 ≤ bump x :=
  mul_nonneg hx.1 (sub_nonneg.mpr hx.2)
theorem bump_le (x : ℝ) : bump x ≤ 1 := by
  unfold bump
  nlinarith [sq_nonneg (x-1/2)]
theorem cbump : Continuous bump := by unfold bump; fun_prop
@[simp] theorem wave_norm (m : ℕ) (A x : ℝ) : ‖wave m A x‖ = |bump x|^m := by
  simp only [wave,bump,abs_mul,osc,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,norm_exp_ofReal_mul_I,mul_one]
@[simp] theorem wave0 {m : ℕ} (hm : 0 < m) (A : ℝ) : wave m A 0 = 0 := by
  simp [wave,bump,zero_pow hm.ne']
@[simp] theorem wave1 {m : ℕ} (hm : 0 < m) (A : ℝ) : wave m A 1 = 0 := by
  simp [wave,bump,zero_pow hm.ne']

theorem cwave {m : ℕ} (hm : 0 < m) (A : ℝ) : Continuous (wave m A) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : bump x = 0
  · have h0 : wave m A x = 0 := by simp [wave,hx,zero_pow hm.ne']
    rw [ContinuousAt,h0,tendsto_zero_iff_norm_tendsto_zero]
    simp only [wave_norm]
    have e : Tendsto (fun u => |bump u|^m) (𝓝 x) (𝓝 (|bump x|^m)) :=
      (show Continuous (fun u => |bump u|^m) by fun_prop).continuousAt
    rwa [hx,abs_zero,zero_pow hm.ne'] at e
  have h := mul_ne_zero_iff.mp hx
  unfold wave osc
  fun_prop (disch := first | exact h.1 | exact h.2)

theorem bumpDer (x : ℝ) : HasDerivAt bump (1-2*x) x := by
  convert (hasDerivAt_id' x).mul ((hasDerivAt_id' x).const_sub 1) using 1
  ring

theorem waveDer (m : ℕ) (A : ℝ) {x : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    HasDerivAt (wave (m+1) A)
      (wave m A x * (((m:ℂ)+1)*(1-2*x) + (A:ℂ)*I)) x := by
  have h0 := hx.1.ne'
  have h1 := (sub_pos.mpr hx.2).ne'
  have ho := ((((hasDerivAt_id' x).log h0).sub
    (((hasDerivAt_id' x).const_sub 1).log h1)).const_mul A).ofReal_comp
  have hf := ((bumpDer x).ofReal_comp.pow (m+1)).mul (ho.mul_const I).cexp
  convert hf using 1 <;> try rfl
  unfold wave osc bump
  simp only [Pi.sub_apply,Pi.pow_apply,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,ofReal_mul,ofReal_sub,
    ofReal_one,ofReal_ofNat,ofReal_div,ofReal_neg,pow_succ]
  have h0' := ofReal_ne_zero.mpr h0
  have h1' : 1-(x:ℂ) ≠ 0 := by exact_mod_cast h1
  field_simp
  ring

abbrev turn (y : ℝ) := exp ((y:ℂ)*I)
def lineD (x y : ℝ) := 1-(x:ℂ)+x*turn y
def arc (x y : ℝ) := (x:ℂ)*turn y / lineD x y
def jac (x y : ℝ) := turn y / lineD x y ^ 2

theorem cturn : Continuous turn := by unfold turn; fun_prop
@[simp] theorem turn_norm (y : ℝ) : ‖turn y‖ = 1 := norm_exp_ofReal_mul_I _
@[simp] theorem turn0 : turn 0 = 1 := by simp [turn]
theorem turn_im (y : ℝ) : (turn y).im = Real.sin y := by
  rw [turn,exp_mul_I,← ofReal_cos,← ofReal_sin,add_im,mul_I_im,ofReal_im,ofReal_re,zero_add]
theorem Dne {x y : ℝ} (hy : 0 ≤ y) (hy' : y < π) : lineD x y ≠ 0 := by
  rcases hy.eq_or_lt with he|hp
  · subst y; simp [lineD]
  by_cases h : x = 0
  · simp [h,lineD]
  intro e
  have hm := congrArg Complex.im e
  simp [lineD,mul_im,h,(Real.sin_pos_of_pos_of_lt_pi hp hy').ne'] at hm

theorem arc_id {x y : ℝ} (h : lineD x y ≠ 0) :
    arc x y * (1-arc x y) = (bump x:ℂ)*jac x y := by
  unfold arc jac bump
  push_cast
  field_simp
  unfold lineD
  ring

theorem dturn (y : ℝ) : HasDerivAt turn (turn y*I) y := by
  convert ((ofRealCLM.hasDerivAt (x:=y)).mul_const I).cexp using 1 <;> try rfl
  simp [turn]

theorem dax {x y : ℝ} (h : lineD x y ≠ 0) :
    HasDerivAt (fun t => arc t y) (jac x y) x := by
  have hu : HasDerivAt (fun t : ℝ => (t:ℂ)) 1 x := ofRealCLM.hasDerivAt
  have hd := (hu.const_sub 1).add (hu.mul_const (turn y))
  convert (hu.mul_const (turn y)).div hd h using 1 <;> try rfl
  simp only [jac,lineD,Pi.add_apply]
  ring

theorem day {x y : ℝ} (h : lineD x y ≠ 0) :
    HasDerivAt (arc x) (I*arc x y*(1-arc x y)) y := by
  have hu := (dturn y).const_mul (x:ℂ)
  have hd := hu.const_add (1-(x:ℂ))
  convert hu.div hd h using 1 <;> try rfl
  rw [mul_assoc,arc_id h]
  unfold jac lineD bump
  push_cast
  ring

theorem djx {x y : ℝ} (h : lineD x y ≠ 0) :
    ∃ J, HasDerivAt (fun t => jac t y) J x ∧ (bump x:ℂ)*J =
      (2*x-2*arc x y)*jac x y := by
  have hu : HasDerivAt (fun t : ℝ => (t:ℂ)) 1 x := ofRealCLM.hasDerivAt
  have hd := (hu.const_sub 1).add (hu.mul_const (turn y))
  refine ⟨_, (hasDerivAt_const x (turn y)).div (hd.pow 2) (pow_ne_zero _ h),?_⟩
  simp only [Pi.add_apply,zero_mul,zero_sub,one_mul,Nat.cast_ofNat, Nat.reduceSub,pow_one]
  unfold jac arc bump
  push_cast
  change (x:ℂ)*(1-x)*(- (turn y*(2*lineD x y*(-1+turn y)))/((lineD x y)^2)^2) = _
  field_simp
  unfold lineD
  ring

theorem djy {x y : ℝ} (h : lineD x y ≠ 0) :
    HasDerivAt (jac x) (I*(1-2*arc x y)*jac x y) y := by
  have hd := ((dturn y).const_mul (x:ℂ)).const_add (1-(x:ℂ))
  convert (dturn y).div (hd.pow 2) (pow_ne_zero _ h) using 1 <;> try rfl
  simp only [Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one]
  unfold jac arc
  unfold lineD at *
  field_simp

def integrand (m : ℕ) (A k x y : ℝ) :=
  wave m A x * exp (-(A:ℂ)*y) * jac x y ^ (m+1) * exp (I*k*arc x y)
def flux (m : ℕ) (A k x y : ℝ) := I * ↑(bump x) * integrand m A k x y
def changeRate (m : ℕ) (A k x y : ℝ) :=
  integrand m A k x y * (-(A:ℂ) + ((m:ℂ)+1)*I*(1-2*arc x y)-k*arc x y*(1-arc x y))

private theorem arithY (M A k z j f v w : ℂ) :
    ((f*(v*(-A))*j + f*v*(M*(I*(1-2*z)*j)))*w + f*v*j*(w*(I*k*(I*z*(1-z))))) =
      f*v*j*w*(-A + M*I*(1-2*z)-k*z*(1-z)) := by
  ring_nf
  simp [I_sq]
  ring

theorem derivY (m : ℕ) (A k : ℝ) {x y : ℝ} (h : lineD x y ≠ 0) :
    HasDerivAt (integrand m A k x) (changeRate m A k x y) y := by
  have hu : HasDerivAt (fun t : ℝ => (t:ℂ)) 1 y := ofRealCLM.hasDerivAt
  have hv := (hu.const_mul (-(A:ℂ))).cexp.const_mul (wave m A x)
  have hw := ((day h).const_mul (I*k)).cexp
  convert (hv.mul ((djy h).pow (m+1))).mul hw using 1 <;> try rfl
  simp only [changeRate,integrand,Pi.mul_apply,Pi.pow_apply,mul_one,Nat.add_sub_cancel,
    Nat.cast_add,Nat.cast_one]
  symm
  rw [show (((m:ℂ)+1)*jac x y^m*(I*(1-2*arc x y)*jac x y)) =
    ((m:ℂ)+1)*(I*(1-2*arc x y)*jac x y^(m+1)) by ring]
  exact arithY _ _ _ _ _ _ _ _

private theorem waveScaled (m : ℕ) (A : ℝ) {x : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    ∃ f, HasDerivAt (wave (m+1) A) f x ∧
      (bump x:ℂ)*f = wave (m+1) A x * (((m:ℂ)+1)*(1-2*x)+(A:ℂ)*I) := by
  refine ⟨_,waveDer m A hx,?_⟩
  unfold wave
  ring

private theorem arithX (M A k x z j b f J F v w : ℂ)
    (hj : b*J = (2*x-2*z)*v) (hf : b*F = f*(M*(1-2*x)+A*I)) (hz : b*j = z*(1-z)) :
    I*(1-2*x)*(f*v*w) + I*b*((F*v + f*J*(M+1))*w + f*v*(w*(I*k*j))) =
      f*v*w*(-A+(M+1)*I*(1-2*z)-k*z*(1-z)) := by
  rw [show I*b*((F*v + f*J*(M+1))*w + f*v*(w*(I*k*j))) =
    I*((b*F*v + f*(b*J)*(M+1))*w + f*v*(w*(I*k*(b*j)))) by ring,hj,hf,hz]
  ring_nf
  simp [I_sq]
  ring

theorem derivX (m : ℕ) (A k : ℝ) {x y : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) (h : lineD x y ≠ 0) :
    HasDerivAt (fun u => flux (m+1) A k u y) (changeRate (m+1) A k x y) x := by
  obtain ⟨J,hJ,hj⟩ := djx h
  obtain ⟨F,hF,hf⟩ := waveScaled m A hx
  let v (t : ℝ) := exp (-(A:ℂ)*y)*jac t y^(m+1+1)
  let V := exp (-(A:ℂ)*y)*jac x y^(m+1)*J
  have hv : HasDerivAt v (V*((m:ℂ)+1+1)) x := by
    convert (hJ.pow (m+1+1)).const_mul (exp (-(A:ℂ)*y)) using 1
    simp only [V,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
    ring
  have hj' : (bump x:ℂ)*V = (2*x-2*arc x y)*v x := by
    unfold v V
    rw [mul_left_comm, hj]
    ring
  have hw := ((dax h).const_mul (I*k)).cexp
  have dh := ((bumpDer x).ofReal_comp.const_mul I).mul ((hF.mul hv).mul hw)
  have hfun : (fun u => flux (m+1) A k u y) =
      (fun u => I*↑(bump u)) * ((wave (m+1) A * v) * (fun u => exp (I*k*arc u y))) := by
    ext u
    simp only [flux,integrand,Pi.mul_apply,v,mul_assoc]
  rw [hfun]
  convert dh using 1
  simp only [changeRate,integrand,Pi.mul_apply,Nat.cast_add,Nat.cast_one,ofReal_sub,
    ofReal_mul,ofReal_one,ofReal_ofNat]
  rw [mul_assoc (wave (m+1) A x) (exp _) (jac x y ^ _)]
  symm
  rw [← mul_assoc (wave (m+1) A x) V]
  simpa only [bump,ofReal_mul,ofReal_sub,ofReal_one] using
    arithX ((m:ℂ)+1) A k x (arc x y) (jac x y) (bump x) (wave (m+1) A x) V F (v x) (exp (I*k*arc x y)) hj' hf (arc_id h).symm

theorem cint {m : ℕ} (hm : 0 < m) (A k : ℝ) {p : ℝ} (hp : p < π) :
    ContinuousOn (Function.uncurry (integrand m A k)) (Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0:ℝ) p) := by
  have hn (z : ℝ × ℝ) (hz : z ∈ Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0:ℝ) p) :
      lineD z.1 z.2 ≠ 0 := Dne hz.2.1 (hz.2.2.trans_lt hp)
  have hf := cwave hm A
  have hd : Continuous (fun z : ℝ × ℝ => lineD z.1 z.2) := by unfold lineD; fun_prop
  have ha := (show Continuous (fun z : ℝ × ℝ => (z.1:ℂ)*turn z.2) by fun_prop).continuousOn.div
    hd.continuousOn hn
  have hj := (show Continuous (fun z : ℝ × ℝ => turn z.2) by fun_prop).continuousOn.div
    (hd.pow 2).continuousOn (fun z hz => pow_ne_zero 2 (hn z hz))
  unfold Function.uncurry integrand
  apply ContinuousOn.mul
  · apply ContinuousOn.mul _ (hj.pow _)
    exact Continuous.continuousOn (by fun_prop)
  · exact (continuousOn_const.mul ha).cexp

theorem crate {m : ℕ} (hm : 0 < m) (A k : ℝ) {p : ℝ} (hp : p < π) :
    ContinuousOn (Function.uncurry (changeRate m A k)) (Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0:ℝ) p) := by
  have h := cint hm A k hp
  have hn (z : ℝ × ℝ) (hz : z ∈ Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0:ℝ) p) :
      lineD z.1 z.2 ≠ 0 := Dne hz.2.1 (hz.2.2.trans_lt hp)
  have hd : Continuous (fun z : ℝ × ℝ => lineD z.1 z.2) := by unfold lineD; fun_prop
  have ha : ContinuousOn (fun z : ℝ × ℝ => arc z.1 z.2) (Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0:ℝ) p) :=
    (show Continuous (fun z : ℝ × ℝ => (z.1:ℂ)*turn z.2) by fun_prop).continuousOn.div
      hd.continuousOn hn
  unfold Function.uncurry changeRate
  refine ContinuousOn.mul h ?_
  fun_prop

theorem sliceX {a b c d y : ℝ} {f : ℝ → ℝ → ℂ}
    (hf : ContinuousOn (Function.uncurry f) (Set.Icc a b ×ˢ Set.Icc c d))
    (hy : y ∈ Set.Icc c d) : ContinuousOn (fun t => f t y) (Set.Icc a b) :=
  hf.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hx => ⟨hx,hy⟩)
theorem sliceY {a b c d x : ℝ} {f : ℝ → ℝ → ℂ}
    (hf : ContinuousOn (Function.uncurry f) (Set.Icc a b ×ˢ Set.Icc c d))
    (hx : x ∈ Set.Icc a b) : ContinuousOn (f x) (Set.Icc c d) :=
  hf.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hy => ⟨hx,hy⟩)

theorem intIcc {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℂ} (h : ContinuousOn f (Set.Icc a b)) :
    IntervalIntegrable f volume a b := ContinuousOn.intervalIntegrable (by rwa [Set.uIcc_of_le hab])

theorem shift_eq (m : ℕ) (A k : ℝ) {p : ℝ} (h0 : 0 ≤ p) (hp : p < π) :
    (∫ x in (0:ℝ)..1, integrand (m+1) A k x p) =
      ∫ x in (0:ℝ)..1, wave (m+1) A x * exp (I*k*x) := by
  have hc := cint (Nat.succ_pos m) A k hp
  have hr := crate (Nat.succ_pos m) A k hp
  have e (x : ℝ) : integrand (m+1) A k x 0 = wave (m+1) A x * exp (I*k*x) := by
    simp [integrand,jac,arc,lineD]
  simp_rw [← e]
  apply sub_eq_zero.mp
  rw [← intervalIntegral.integral_sub (intIcc zero_le_one (sliceX hc ⟨h0,le_rfl⟩))
    (intIcc zero_le_one (sliceX hc ⟨le_rfl,h0⟩))]
  have fy (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
      (∫ y in (0:ℝ)..p, changeRate (m+1) A k x y) =
        integrand (m+1) A k x p - integrand (m+1) A k x 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h0 (sliceY hc hx)
      (fun _ hy => derivY _ _ _ (Dne hy.1.le (hy.2.trans hp))) (intIcc h0 (sliceY hr hx))
  have fx (y : ℝ) (hy : y ∈ Set.Icc 0 p) :
      (∫ x in (0:ℝ)..1, changeRate (m+1) A k x y) = 0 := by
    have cf : ContinuousOn (fun x => flux (m+1) A k x y) (Set.Icc 0 1) :=
      ContinuousOn.mul (Continuous.continuousOn (by fun_prop)) (sliceX hc hy)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one cf
      (fun x hx => derivX m A k hx (Dne hy.1 (hy.2.trans_lt hp))) (intIcc zero_le_one (sliceX hr hy))]
    simp [flux,bump]
  have ay := intervalIntegral.integral_congr (a:=0) (b:=1) (μ:=volume)
    (f:=fun x => ∫ y in (0:ℝ)..p, changeRate (m+1) A k x y)
    (g:=fun x => integrand (m+1) A k x p - integrand (m+1) A k x 0)
    (by rw [Set.uIcc_of_le zero_le_one]; exact fun x hx => fy x hx)
  rw [← ay,swapBox zero_le_one h0 _ hr]
  have ax := intervalIntegral.integral_congr (a:=0) (b:=p) (μ:=volume)
    (f:=fun y => ∫ x in (0:ℝ)..1, changeRate (m+1) A k x y) (g:=fun _ => (0:ℂ))
    (by rw [Set.uIcc_of_le h0]; exact fun y hy => fx y hy)
  rw [ax]
  simp

theorem arc_height {p x : ℝ} (h0 : 0 < p) (hp : p < π) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    bump x*Real.sin p ≤ (arc x p).im := by
  have hd : ‖lineD x p‖ ≤ 1 := by
    unfold lineD
    apply (norm_add_le _ _).trans
    rw [norm_mul,turn_norm,mul_one,← ofReal_one,← ofReal_sub,norm_real,norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hx.1,abs_of_nonneg (sub_nonneg.mpr hx.2)]
    linarith
  have he : (arc x p).im = (bump x * Real.sin p)/normSq (lineD x p) := by
    rw [arc,div_im,← sub_div]
    congr 1
    simp [lineD,bump,mul_re,mul_im]
    ring
  rw [he]
  have hl : normSq (lineD x p) ≤ 1 := by
    rw [normSq_eq_norm_sq]
    exact pow_le_one₀ (norm_nonneg _) hd
  rw [le_div_iff₀ (normSq_pos.mpr (Dne h0.le hp))]
  exact mul_le_of_le_one_right
    (mul_nonneg (bump_nn hx) (Real.sin_pos_of_pos_of_lt_pi h0 hp).le) hl

theorem arc_decay (m : ℕ) {p x k : ℝ} (h0 : 0 < p) (hp : p < π) (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hk : 0 ≤ k) :
    bump x^(m+1) * Real.exp (-(k*(arc x p).im)) ≤ (1/Real.sin p)/(1+k) := by
  have hs := Real.sin_pos_of_pos_of_lt_pi h0 hp
  have hb := bump_nn hx
  have h : bump x^(m+1) ≤ bump x :=
    pow_le_of_le_one hb (bump_le x) (Nat.succ_ne_zero _)
  have h1 := arc_height h0 hp hx
  rw [Real.exp_neg,← div_eq_mul_inv]
  field_simp
  have q : bump x^(m+1)*Real.sin p ≤ 1 :=
    (mul_le_mul_of_nonneg_right h hs.le).trans
      ((mul_le_of_le_one_right hb (Real.sin_le_one p)).trans (bump_le x))
  have r := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right h hs.le).trans h1) hk
  linarith only [q,r,Real.add_one_le_exp (k*(arc x p).im)]

theorem negFourier (m : ℕ) {p : ℝ} (h0 : 0 < p) (hp : p < π) :
    ∃ C : ℝ, 0 < C ∧ ∀ A k : ℝ, 0 ≤ k →
      ‖∫ x in (0:ℝ)..1, wave (m+1) A x * exp (I*k*x)‖ ≤ C*Real.exp (-(A*p))/(1+k) := by
  have hc : Continuous (fun x => jac x p ^ (m+1+1)) := by
    unfold jac lineD
    fun_prop (disch := intro x; exact pow_ne_zero _ (Dne h0.le hp))
  obtain ⟨B,hB⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=1)).exists_bound_of_continuousOn hc.continuousOn
  have hs := Real.sin_pos_of_pos_of_lt_pi h0 hp
  have hb : 0 < |B|+1 := by positivity
  refine ⟨(1/Real.sin p)*(|B|+1),by positivity,?_⟩
  intro A k hk
  rw [← shift_eq _ _ _ h0.le hp]
  have h (x : ℝ) (hx : x ∈ Set.uIoc (0:ℝ) 1) :
      ‖integrand (m+1) A k x p‖ ≤ (1/Real.sin p)*(|B|+1)*Real.exp (-(A*p))/(1+k) := by
    rw [Set.uIoc_of_le zero_le_one] at hx
    have hh := Set.Ioc_subset_Icc_self hx
    have hd : ‖jac x p ^ (m+1+1)‖ ≤ |B|+1 := (hB _ hh).trans (by linarith [le_abs_self B])
    unfold integrand
    rw [norm_mul,norm_mul,norm_mul,wave_norm,abs_of_nonneg (bump_nn hh),norm_exp,
      norm_exp,show (-(A:ℂ)*p).re = -(A*p) by simp [mul_re],
      show (I*k*arc x p).re = -(k*(arc x p).im) by simp [mul_re,mul_im]]
    calc
      _ = (bump x^(m+1)*Real.exp (-(k*(arc x p).im))) *
          ‖jac x p ^ (m+1+1)‖ * Real.exp (-(A*p)) := by ring
      _ ≤ ((1/Real.sin p)/(1+k))*(|B|+1)*Real.exp (-(A*p)) := by
        gcongr
        exact arc_decay m h0 hp hh hk
      _ = _ := by ring
  simpa using norm_integral_le_of_norm_le_const h

end HilbertEdge
end
