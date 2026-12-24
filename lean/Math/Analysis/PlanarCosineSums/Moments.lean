module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Analysis.PlanarCosineSums.Gradient

-- Reorganized for Lean 4.35.0. See NOTICE for sources and credits.

@[expose] public section

-- 7. Real-valued waves and orbits of six signed directions.
noncomputable section
namespace HexWave
open Real Set Filter Finset
open scoped Topology

structure Shell (s : Finset Plane) : Prop where
  unit : ∀ v ∈ s, dot v v = 1
  neg : ∀ v ∈ s, -v ∈ s

def Herm (s : Finset Plane) (c : Coefs) : Prop := ∀ v ∈ s, c (-v) = star (c v)

def mass (s : Finset Plane) (c : Coefs) : ℝ := ∑ v ∈ s, ‖c v‖^2

lemma shift_index {s : Finset Plane} {R : Type} [AddCommMonoid R]
    (h : Shell s) (f : Plane → R) : ∑ v ∈ s, f (-v) = ∑ v ∈ s, f v := by
  refine sum_bij' (fun v _ => -v) (fun v _ => -v) h.neg h.neg ?_ ?_ ?_
  all_goals simp

lemma herm_dif {s : Finset Plane} {c : Coefs} (h : Herm s c) (d : Plane) :
    Herm s (dif d c) := by
  intro v hv
  simp [dif,h v hv]

lemma herm_trans {s : Finset Plane} {c : Coefs} (h : Herm s c) (z : Plane) :
    Herm s (trans c z) := by
  intro v hv
  simp [trans,h v hv,neg_ch]

lemma spec_real {s : Finset Plane} {c : Coefs} (h : Shell s) (hc : Herm s c) (z : Plane) :
    (↑(val s c z) : ℂ) = spec s c z := by
  have he : star (spec s c z) = spec s c z := by
    unfold spec
    rw [star_sum, ← shift_index h (fun v => c v * ch v z)]
    refine sum_congr rfl ?_
    intro v hv
    simp [hc v hv,neg_ch]
  have hi := congrArg Complex.im he
  simp only [Complex.star_def,Complex.conj_im] at hi
  exact Complex.ext (by simp [val]) (by simp; linarith)

lemma spec_trans (s : Finset Plane) (c : Coefs) (z y : Plane) :
    spec s c (z+y) = spec s (trans c z) y := by
  simp only [spec,ch_add,trans,mul_assoc]

lemma vtrans (s : Finset Plane) (c : Coefs) (z y : Plane) :
    val s c (z+y) = val s (trans c z) y := congrArg Complex.re (spec_trans s c z y)

lemma mass_dif (s : Finset Plane) (hs : Shell s) (c : Coefs) :
    mass s (dif ex c) + mass s (dif ey c) = mass s c := by
  unfold mass
  rw [← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro v hv
  have he := hs.unit v hv
  simp only [dif,ex,ey,dot,mul_zero,mul_one,add_zero,zero_add,
    norm_mul,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
  unfold dot at he
  linear_combination ‖c v‖^2*he

lemma mass_trans (s : Finset Plane) (c : Coefs) (z : Plane) :
    mass s (trans c z) = mass s c := by simp [mass,trans,ch_norm]

lemma mul_neg_herm {s : Finset Plane} {c : Coefs} (hc : Herm s c) {v : Plane} (hv : v ∈ s) :
    c v * c (-v) = ↑(‖c v‖^2:ℝ) := by
  rw [hc v hv,Complex.star_def,Complex.mul_conj']
  push_cast
  rfl

lemma norm_neg_herm {s : Finset Plane} {c : Coefs} (hc : Herm s c) {v : Plane} (hv : v ∈ s) :
    ‖c (-v)‖ = ‖c v‖ := by rw [hc v hv,norm_star]

lemma orbit_sub {s : Finset Plane} (h : Shell s) (hr : ∀ v ∈ s, rot v ∈ s)
    {u : Plane} (hu : u ∈ s) : orbit u ⊆ s := by
  have ht := hr u hu
  have ht' := hr _ ht
  intro v hv
  simp only [orbit,Finset.mem_insert,Finset.mem_singleton] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl
  · exact hu
  · exact ht
  · exact ht'
  · exact h.neg _ hu
  · exact h.neg _ ht
  · exact h.neg _ ht'

lemma orbit_neg {u v : Plane} (hv : v ∈ orbit u) : -v ∈ orbit u := by
  simp only [orbit,Finset.mem_insert,Finset.mem_singleton] at hv ⊢
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl <;> simp

lemma shell_out {s : Finset Plane} (h : Shell s) (u : Plane) : Shell (s \ orbit u) where
  unit v hv := h.unit _ (mem_sdiff.mp hv).1
  neg v hv := by
    obtain ⟨a,b⟩ := mem_sdiff.mp hv
    exact mem_sdiff.mpr ⟨h.neg _ a,fun z => b (by simpa using orbit_neg z)⟩

lemma not_opp {u v : Plane} (hu : dot u u = 1) (h : dot u v = -1/2) :
    u ≠ v ∧ u ≠ -v ∧ -u ≠ v ∧ -u ≠ -v := by
  have e : u ≠ v := by intro he; rw [← he,hu] at h; norm_num at h
  have k : u ≠ -v := by
    intro he
    have hv : v = -u := by rw [he,neg_neg]
    rw [hv,dot_neg,hu] at h
    norm_num at h
  exact ⟨e,k,fun q => k (by rw [← q,neg_neg]),fun q => e (neg_injective q)⟩

lemma sum_orbit {R : Type} [AddCommMonoid R] (f : Plane → R) {u : Plane}
    (hu : dot u u = 1) :
    ∑ w ∈ orbit u, f w = f u + (f (rot u) + (f (rot (rot u)) +
       (f (-u) + (f (-rot u) + f (-rot (rot u)))))) := by
  obtain ⟨h1,h2,h3,h4⟩ := not_opp hu (show dot u (rot u) = -1/2 by rw [dot_rot,hu])
  obtain ⟨k1,k2,k3,k4⟩ := not_opp hu (show dot u (rot (rot u)) = -1/2 by rw [dot_rot2,hu])
  have ht : dot (rot u) (rot u) = 1 := by simpa only [rot_dot] using hu
  obtain ⟨g1,g2,g3,g4⟩ := not_opp ht
    (show dot (rot u) (rot (rot u)) = -1/2 by rw [dot_rot,ht])
  have h0 (v : Plane) (hv : dot v v = 1) : v ≠ -v := by
    intro he
    have hc : dot v (-v) = 1 := by rw [← he,hv]
    rw [dot_neg,hv] at hc
    norm_num at hc
  have u0 := h0 _ hu
  have v0 := h0 _ ht
  have w0 := h0 (rot (rot u)) (by simpa only [rot_dot] using hu)
  unfold orbit
  rw [sum_insert,sum_insert,sum_insert,sum_insert,sum_insert,sum_singleton]
  all_goals
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or]
    (repeat' apply And.intro) <;> first | assumption | (apply Ne.symm; assumption)

end HexWave
end

-- 8. The average of a divergence vanishes, forcing a strict polynomial moment inequality.
noncomputable section
namespace HexWave
open Real Set Filter Finset
open scoped Topology

lemma bad_top {u : Plane} (hu : u ≠ 0) : Bad ⊤ u := by
  have h : dot u u ≠ 0 := fun e => hu (dot_eq u e)
  refine ⟨(π/dot u u) • u,by simp,?_⟩
  rw [dot_smul,div_mul_cancel₀ _ h,cos_pi]
  norm_num

inductive Harm : (Plane → ℂ) → Prop
| basis (v : Plane) : Harm (ch v)
| add {f g} : Harm f → Harm g → Harm (fun z => f z + g z)
| mulC {f} (c : ℂ) : Harm f → Harm (fun z => c*f z)

lemma Harm.cst (c : ℂ) : Harm (fun _ => c) := by
  simpa only [zero_ch,mul_one] using Harm.mulC c (Harm.basis 0)

lemma Harm.sub {f g} (hf : Harm f) (hg : Harm g) : Harm (fun z => f z - g z) := by
  simpa only [sub_eq_add_neg,neg_one_mul] using hf.add (hg.mulC (-1))

lemma Harm.chmul {f} (hf : Harm f) (v : Plane) : Harm (fun z => ch v z * f z) := by
  induction hf with
  | basis u =>
    convert Harm.basis (v+u) using 1
    funext z
    rw [add_ch]
  | add _ _ i j =>
    simp_rw [mul_add]
    exact i.add j
  | @mulC f c _ ih =>
    simp_rw [mul_left_comm (ch v _)]
    exact ih.mulC _

lemma Harm.mul {f g} (hf : Harm f) (hg : Harm g) : Harm (fun z => f z * g z) := by
  induction hf with
  | basis u => exact hg.chmul _
  | add _ _ i j =>
    simp_rw [add_mul]
    exact i.add j
  | @mulC f c _ ih =>
    simp_rw [mul_assoc]
    exact ih.mulC _

lemma Harm.pow {f} (hf : Harm f) (n : ℕ) : Harm (fun z => f z ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact .cst _
  | succ n ih =>
    simp_rw [pow_succ]
    exact ih.mul hf

lemma Harm.spec (s : Finset Plane) (c : Coefs) : Harm (HexWave.spec s c) := by
  induction s using Finset.induction_on with
  | empty => convert Harm.cst 0 using 1; funext z; simp [HexWave.spec]
  | @insert v s hv ih =>
    convert (Harm.mulC (c v) (Harm.basis v)).add ih using 1
    funext z
    simp [HexWave.spec,hv]

lemma Harm.intPoly {f : Plane → ℝ} (hf : Harm (fun z => ↑(f z))) :
    Harm (fun z => ↑(hpInt (f z))) := by
  unfold hpInt
  push_cast
  simp_rw [div_eq_mul_inv]
  exact (((((hf.mulC _).sub ((hf.pow 2).mulC _)).add ((hf.pow 3).mulC _)).sub
    ((hf.pow 4).mulC _)).add ((hf.pow 5).mulC _)).mul (.cst _)

def flux (d : Plane) (f : Plane → ℂ) (z : Plane) :=
  deriv (fun t : ℝ => f (z+t • d)) 0

lemma flux_mean {f : Plane → ℂ} (hf : Harm f) (d : Plane) :
    (∀ z : Plane, DifferentiableAt ℝ (fun t : ℝ => f (z+t • d)) 0) ∧
    ∃ s : Finset Plane, ∀ m : Mean ⊤, ExactOn m s → m.L (flux d f) = 0 := by
  induction hf with
  | basis u =>
    refine ⟨fun z => (ch_der _ _ _ _).differentiableAt, {u},?_⟩
    intro m hm
    have e : flux d (ch u) = fun z => (↑(dot u d) * Complex.I)*ch u z := by
      funext z
      rw [flux,(ch_der u z d 0).deriv,zero_smul,add_zero,mul_comm]
    rw [e,m.scale]
    by_cases hu : u = 0
    · simp [hu]
    rw [hm u (by simp) (bad_top hu),mul_zero]
  | @add f g _ _ ihf ihg =>
    obtain ⟨df,S,hS⟩ := ihf
    obtain ⟨dg,T,hT⟩ := ihg
    refine ⟨fun z => (df z).add (dg z), S ∪ T,?_⟩
    intro m hm
    have e : flux d (fun z => f z + g z) = flux d f + flux d g := by
      funext z
      exact deriv_add (df z) (dg z)
    rw [e,map_add,hS m (fun u h => hm u (mem_union_left _ h)),
      hT m (fun u h => hm u (mem_union_right _ h)),add_zero]
  | @mulC f c h ih =>
    obtain ⟨df,S,hS⟩ := ih
    refine ⟨fun z => (df z).const_mul _, S,?_⟩
    intro m hm
    have e : flux d (fun z => c*f z) = fun z => c*flux d f z := by
      funext z
      exact ((df z).hasDerivAt.const_mul c).deriv
    rw [e,m.scale,hS m hm,mul_zero]

def current (s : Finset Plane) (c : Coefs) (d z : Plane) : ℂ :=
  ↑(hpInt (val s c z)*val s (dif d c) z)

lemma current_harm {s : Finset Plane} {c : Coefs} (h : Shell s) (hc : Herm s c)
    (d : Plane) : Harm (current s c d) := by
  have hv (b : Coefs) (hb : Herm s b) : Harm (fun z => ↑(val s b z)) := by
    simp_rw [spec_real h hb]
    exact Harm.spec _ _
  unfold current
  simp_rw [Complex.ofReal_mul]
  exact (hv c hc).intPoly.mul (hv _ (herm_dif hc d))

lemma current_flux (s : Finset Plane) (c : Coefs) (d z : Plane) :
    flux d (current s c d) z =
      ↑(hp (val s c z)*(val s (dif d c) z)^2 + hpInt (val s c z)*val s (dif d (dif d c)) z) := by
  have ht := (((hpInt_der _).comp 0 (val_der s c z d 0)).mul
    (val_der s (dif d c) z d 0)).ofReal_comp
  unfold flux current
  have he := ht.deriv
  simp only [zero_smul,add_zero,Function.comp_apply, Function.comp_def,Pi.mul_apply] at he
  rw [he]
  push_cast
  ring

lemma force_pos {s : Finset Plane} {c : Coefs} (h : Shell s) (hc : Herm s c)
    (low : ∀ z, -1 < val s c z) :
    ∃ S : Finset Plane, ∀ m : Mean ⊤, ExactOn m S →
      0 < (m.L (fun z => ↑(tgt (val s c z)))).re := by
  obtain ⟨S,hS⟩ := (flux_mean (current_harm h hc ex) ex).2
  obtain ⟨T,hT⟩ := (flux_mean (current_harm h hc ey) ey).2
  refine ⟨S ∪ T,?_⟩
  intro m hm
  have h1 := hS m (fun u hu => hm _ (mem_union_left _ hu))
  have h2 := hT m (fun u hu => hm _ (mem_union_right _ hu))
  let J := flux ex (current s c ex) + flux ey (current s c ey)
  have hv : m.L J = 0 := by rw [show J = _ + _ from rfl,map_add,h1,h2,add_zero]
  have e : 0 < (m.L ((fun z => (↑(tgt (val s c z)) : ℂ)) - J)).re := by
    apply m.pos
    intro z _
    obtain ⟨hu,he⟩ := gradient_weak h.unit c (fun y => (low y).le) z
    have hl := low z
    have hg := gap_pos _ hl.le hu
    have hh := mul_le_mul_of_nonneg_right he (h_pos _ hl.le hu).le
    have ht := congrArg (fun r => hpInt (val s c z) * r) (val_lap h.unit c z)
    simp only [Pi.sub_apply,J,Pi.add_apply,current_flux,Complex.sub_re,Complex.add_re,
      Complex.ofReal_re]
    unfold energy at hh
    linarith only [hh,hg,ht]
  rwa [map_sub,hv,sub_zero] at e

end HexWave
end

-- 9. First and second moments under a separating average.
noncomputable section
namespace HexWave
open Real Set Filter Finset
open scoped Topology

variable {H : AddSubgroup Plane}

def Mean.av (m : Mean H) (f : Plane → ℝ) : ℝ := (m.L (fun z => ↑(f z))).re

lemma Mean.av_add (m : Mean H) (f g : Plane → ℝ) :
    m.av (fun z => f z + g z) = m.av f + m.av g := by
  unfold Mean.av
  simp only [Complex.ofReal_add]
  exact congrArg Complex.re (m.L.map_add (fun z => ↑(f z)) (fun z => ↑(g z)))

lemma Mean.av_sub (m : Mean H) (f g : Plane → ℝ) :
    m.av (fun z => f z - g z) = m.av f - m.av g := by
  unfold Mean.av
  simp only [Complex.ofReal_sub]
  exact congrArg Complex.re (m.L.map_sub (fun z => ↑(f z)) (fun z => ↑(g z)))

lemma Mean.av_const (m : Mean H) (r : ℝ) : m.av (fun _ => r) = r := by
  rw [Mean.av,m.cst,Complex.ofReal_re]

lemma Mean.av_scale (m : Mean H) (r : ℝ) (f : Plane → ℝ) :
    m.av (fun z => r*f z) = r*m.av f := by
  simp only [Mean.av,Complex.ofReal_mul,m.scale,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

lemma Mean.av_cong (m : Mean H) (f g : Plane → ℝ) (h : ∀ z ∈ H, f z = g z) :
    m.av f = m.av g :=
  congrArg Complex.re (m.cong _ _ (fun z hz => congrArg Complex.ofReal (h z hz)))

lemma Mean.av_pos (m : Mean H) (f : Plane → ℝ) (h : ∀ z ∈ H, 0 < f z) :
    0 < m.av f := m.pos _ h

lemma Mean.av_nn (m : Mean H) (f : Plane → ℝ) (h : ∀ z ∈ H, 0 ≤ f z) :
    0 ≤ m.av f := m.nn _ h

lemma Mean.av_mono (m : Mean H) (f g : Plane → ℝ) (h : ∀ z ∈ H, f z ≤ g z) :
    m.av f ≤ m.av g := by
  have e := m.av_nn (fun z => g z - f z) (fun z hz => sub_nonneg.mpr (h z hz))
  rwa [m.av_sub,sub_nonneg] at e

lemma Mean.mul_spec (m : Mean H) (s : Finset Plane) (c : Coefs) (a : Plane)
    (g : Plane → ℂ) :
    m.L (fun z => ch a z * (spec s c z * g z)) =
      ∑ v ∈ s, c v * m.L (fun z => ch (a+v) z * g z) := by
  have h (z : Plane) : ch a z * (spec s c z * g z) =
      ∑ v ∈ s, c v * (ch (a+v) z * g z) := by
    simp only [spec,sum_mul,mul_sum,add_ch]
    apply sum_congr rfl
    intro v _
    ring
  simp_rw [h]
  rw [m.sum s (fun v z => c v * (ch (a+v) z * g z))]
  simp_rw [m.scale]

lemma Mean.spec_prod (m : Mean H) (s : Finset Plane) (c d : Coefs) (a : Plane) :
    m.L (fun z => ch a z * (spec s c z * spec s d z)) =
      ∑ v ∈ s, c v * ∑ w ∈ s, d w * m.L (ch (a+v+w)) := by
  rw [m.mul_spec]
  apply sum_congr rfl
  intro v _
  congr 1
  simpa only [mul_one] using m.mul_spec s d (a+v) (fun _ => 1)

lemma Mean.spec_mul (m : Mean H) (s : Finset Plane) (c : Coefs) (g : Plane → ℂ) :
    m.L (fun z => spec s c z * g z) =
      ∑ v ∈ s, c v * m.L (fun z => ch v z * g z) := by
  simpa only [zero_ch,one_mul,zero_add] using m.mul_spec s c 0 g

lemma Mean.mch0 (m : Mean H) : m.L (ch 0) = 1 := by
  rw [show ch 0 = fun _ => (1:ℂ) from funext zero_ch,m.one]

structure Separated (m : Mean H) (s : Finset Plane) : Prop where
  first : ∀ v ∈ s, m.L (ch v) = 0
  second : ∀ v ∈ s, ∀ w ∈ s, v+w ≠ 0 → m.L (ch (v+w)) = 0

lemma sep_exists (H : AddSubgroup Plane) (s : Finset Plane)
    (ho : ∀ v ∈ s, Bad H v)
    (hp : ∀ v ∈ s, ∀ w ∈ s, v+w ≠ 0 → Bad H (v+w)) :
    ∃ m : Mean H, Separated m s := by
  obtain ⟨m,hm⟩ := mean_exists H (s ∪ s.biUnion (fun v => s.image (fun w => v+w)))
  refine ⟨m,fun v hv => hm _ (mem_union_left _ hv) (ho _ hv),?_⟩
  intro v hv w hw h
  exact hm _ (mem_union_right _ (mem_biUnion.mpr
    ⟨v,hv,mem_image.mpr ⟨w,hw,rfl⟩⟩)) (hp _ hv _ hw h)

variable {m : Mean H} {s : Finset Plane} {c d : Coefs}

lemma Separated.lin (hs : Separated m s) (c : Coefs) : m.L (spec s c) = 0 := by
  have e := m.spec_mul s c (fun _ => 1)
  simp only [mul_one] at e
  rw [e]
  exact sum_eq_zero (fun v hv => by rw [hs.first v hv,mul_zero])

lemma Separated.bilin (hs : Separated m s) (h : Shell s) (c d : Coefs) :
    m.L (fun z => spec s c z * spec s d z) = ∑ v ∈ s, c v * d (-v) := by
  have e := m.spec_prod s c d 0
  simp only [zero_ch,one_mul,zero_add] at e
  rw [e]
  apply sum_congr rfl
  intro v hv
  congr 1
  rw [sum_eq_single_of_mem (-v) (h.neg v hv)]
  · rw [add_neg_cancel,m.mch0,mul_one]
  intro w hw hne
  rw [hs.second v hv w hw (fun k => hne (eq_neg_of_add_eq_zero_right k)),mul_zero]

lemma Separated.mean_zero (hs : Separated m s) (h : Shell s) (hc : Herm s c) :
    m.av (val s c) = 0 := by
  simp only [Mean.av,spec_real h hc,hs.lin,Complex.zero_re]

lemma Separated.mean_prod (hs : Separated m s) (h : Shell s) (hc : Herm s c) (hd : Herm s d) :
    m.av (fun z => val s c z * val s d z) = ∑ v ∈ s, (c v * d (-v)).re := by
  simp only [Mean.av,Complex.ofReal_mul,spec_real h hc,spec_real h hd,hs.bilin h,Complex.re_sum]

lemma Separated.sq_complex (hs : Separated m s) (h : Shell s) (hc : Herm s c) :
    m.L (fun z => spec s c z * spec s c z) = ↑(mass s c) := by
  rw [hs.bilin h]
  unfold mass
  push_cast
  refine sum_congr rfl ?_
  intro v hv
  simpa only [Complex.ofReal_pow] using mul_neg_herm hc hv

lemma Separated.mean_sq (hs : Separated m s) (h : Shell s) (hc : Herm s c) :
    m.av (fun z => val s c z ^ 2) = mass s c := by
  simp only [Mean.av,sq,Complex.ofReal_mul,spec_real h hc,hs.sq_complex h hc,
    Complex.ofReal_re]

end HexWave
end

-- 10. Only equilateral triples and opposite pairings contribute to the higher moments.
noncomputable section
namespace HexWave
open Real Set Filter Finset
open scoped Topology

def psums (s t : Finset Plane) : Finset Plane :=
  s.biUnion (fun v => t.image (fun w => v+w))

lemma mem_psums {s t : Finset Plane} {v w : Plane} (hv : v ∈ s) (hw : w ∈ t) :
    v+w ∈ psums s t := mem_biUnion.mpr ⟨v,hv,mem_image.mpr ⟨w,hw,rfl⟩⟩

def stages (s : Finset Plane) : Finset Plane :=
  let b := s ∪ psums s s
  b ∪ psums (psums b s) s

variable {m : Mean ⊤} {s : Finset Plane} {c : Coefs}

lemma stage_sep (h : Shell s) (e : ExactOn m (stages s)) : Separated m s := by
  constructor
  · intro v hv
    exact e _ (mem_union_left _ (mem_union_left _ hv)) (bad_top (dot_unit (h.unit v hv)))
  intro v hv w hw hne
  exact e _ (mem_union_left _ (mem_union_right _ (mem_psums hv hw))) (bad_top hne)

lemma weighted_pair (h : Shell s) (e : ExactOn m (stages s)) (c : Coefs)
    {k a b : Plane} (hk : k ∈ s ∪ psums s s) (hn : k ≠ 0) (ha : a ∈ s) (hb : b ∈ s)
    (he : k+(a+b) = 0) :
    m.L (fun z => ch k z * (spec s c z * spec s c z)) =
      2*c a*c b - if a=b then c a*c b else 0 := by
  rw [m.spec_prod]
  have e0 (v w : Plane) (hv : v ∈ s) (hw : w ∈ s) (hne : k + v + w ≠ 0) :
      m.L (ch (k+v+w)) = 0 :=
    e _ (mem_union_right _ (mem_psums (mem_psums hk hv) hw)) (bad_top hne)
  have ev (v w : Plane) (hv : v ∈ s) (hw : w ∈ s) (eq : k+(v+w)=0) :
      (∑ r ∈ s, c r * m.L (ch (k+v+r))) = c w := by
    rw [sum_eq_single_of_mem w hw]
    · rw [add_assoc,eq,m.mch0,mul_one]
    intro r hr hne
    rw [e0 v r hv hr (by
      intro q
      rw [add_assoc] at q
      exact hne (add_left_cancel (add_left_cancel (q.trans eq.symm)))),mul_zero]
  have h1 : (∑ v ∈ s, c v * ∑ w ∈ s, c w * m.L (ch (k+v+w))) =
      ∑ v ∈ s, ((if v=a then c a*c b else 0) + (if v=b then c b*c a else 0) -
        (if v=a then (if a=b then c a*c b else 0) else 0)) := by
    apply sum_congr rfl
    intro v hv
    by_cases va : v=a
    · subst v
      rw [ev _ _ ha hb he]
      by_cases h' : a=b
      · subst b
        simp
      simp [h']
    by_cases vb : v=b
    · subst v
      rw [ev _ _ hb ha (by rw [add_comm b a]; exact he)]
      simp [va]
    have es : (∑ w ∈ s, c w * m.L (ch (k+v+w))) = 0 := by
      apply sum_eq_zero
      intro w hw
      rw [e0 v w hv hw,mul_zero]
      intro q
      rw [add_assoc] at q
      have he' : v+w = a+b := add_left_cancel (q.trans he.symm)
      have hvw : v+w ≠ 0 := by intro q'; rw [q',add_zero] at q; exact hn q
      exact (chord (h.unit v hv) (h.unit w hw) (h.unit a ha) (h.unit b hb) hvw he').elim va vb
    simp [va,vb,es]
  rw [h1,sum_sub_distrib,sum_add_distrib]
  simp only [Finset.sum_ite_eq',ite_eq_left ha,ite_eq_left hb]
  ring

lemma mom3 (h : Shell s) (hr : ∀ v ∈ s, rot v ∈ s) (hc : Herm s c)
    (e : ExactOn m (stages s)) :
    m.av (fun z => val s c z ^ 3) ≤
      ∑ v ∈ s, 2*‖c v‖*‖c (rot v)‖*‖c (rot (rot v))‖ := by
  have ht (z : Plane) : (↑(val s c z ^ 3) : ℂ) =
      spec s c z * (spec s c z * spec s c z) := by
    rw [Complex.ofReal_pow,spec_real h hc]
    ring
  unfold Mean.av
  simp_rw [ht]
  rw [m.spec_mul s c (fun z => spec s c z * spec s c z),Complex.re_sum]
  apply sum_le_sum
  intro v hv
  have ht' := hr v hv
  have he := hr _ ht'
  have hu := h.unit v hv
  have hne : rot v ≠ rot (rot v) := fun eq =>
    (not_opp hu (by rw [dot_rot,hu])).1 (rot_inj eq)
  rw [weighted_pair h e c (mem_union_left _ hv) (dot_unit hu) ht' he
    (by rw [← add_assoc,rot_total]),ite_eq_right hne,sub_zero]
  refine (Complex.re_le_norm _).trans_eq ?_
  simp only [norm_mul,Complex.norm_ofNat]
  ring

lemma row4 (h : Shell s) (hc : Herm s c) (e : ExactOn m (stages s))
    {v w : Plane} (hv : v ∈ s) (hw : w ∈ s) :
    (c v * (c w * m.L (fun z => ch (v+w) z * (spec s c z * spec s c z)))).re =
      2*‖c v‖^2*‖c w‖^2 +
        (if w = -v then ‖c v‖^2 * (mass s c - 2*‖c v‖^2) else 0) -
        (if w = v then ‖c v‖^4 else 0) := by
  by_cases hn : w = -v
  · subst w
    have hn : -v ≠ v := by
      intro hv'
      have ht := h.unit v hv
      have hf := neg_dot v v
      rw [hv',ht] at hf
      norm_num at hf
    simp only [add_neg_cancel,zero_ch,one_mul,(stage_sep h e).sq_complex h hc,
      ← mul_assoc,mul_neg_herm hc hv,norm_neg_herm hc hv,ite_true,ite_eq_right hn,
      ← Complex.ofReal_mul,Complex.ofReal_re]
    ring
  have hne : v+w ≠ 0 := fun t => hn (eq_neg_of_add_eq_zero_right t)
  rw [weighted_pair h e c (mem_union_right _ (mem_psums hv hw)) hne (h.neg v hv)
    (h.neg w hw) (by abel),ite_eq_right hn]
  by_cases he : w=v
  · subst w
    rw [ite_eq_left rfl,ite_eq_left rfl]
    have eq (a b : ℂ) : a*(a*(2*b*b-b*b)) = (a*b)^2 := by ring
    rw [eq,mul_neg_herm hc hv,← Complex.ofReal_pow,Complex.ofReal_re]
    ring
  rw [ite_eq_right (show -v ≠ -w from fun hh => he (neg_injective hh).symm),ite_eq_right he]
  have eq (a b c d : ℂ) : a*(b*(2*c*d-0)) = 2*(a*c)*(b*d) := by ring
  rw [eq,mul_neg_herm hc hv,mul_neg_herm hc hw]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.re_ofNat,
    Complex.im_ofNat,mul_zero,sub_zero,add_zero]

lemma mom4 (h : Shell s) (hc : Herm s c) (e : ExactOn m (stages s)) :
    m.av (fun z => val s c z ^ 4) = 3*mass s c^2 - 3*∑ v ∈ s, ‖c v‖^4 := by
  have ht (z : Plane) : (↑(val s c z ^ 4) : ℂ) =
      spec s c z * (spec s c z * (spec s c z * spec s c z)) := by
    rw [Complex.ofReal_pow,spec_real h hc]
    ring
  unfold Mean.av
  simp_rw [ht]
  rw [m.spec_mul s c (fun z => spec s c z * (spec s c z * spec s c z)),Complex.re_sum]
  have eh : 3*mass s c^2 = (∑ v ∈ s, ‖c v‖^2 * (3*mass s c)) := by
    rw [← sum_mul,← mass]; ring
  rw [eh,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro v hv
  rw [m.mul_spec s c v (fun z => spec s c z * spec s c z),mul_sum,Complex.re_sum]
  rw [sum_congr rfl (fun w hw => row4 h hc e hv hw),sum_sub_distrib,sum_add_distrib,
    ← mul_sum,← mass]
  simp only [Finset.sum_ite_eq',ite_eq_left hv,ite_eq_left (h.neg v hv)]
  ring

def contribution (c : Coefs) (v : Plane) : ℝ :=
  3*‖c v‖^4 + 14/3*‖c v‖*‖c (rot v)‖*‖c (rot (rot v))‖

lemma concentrated (h : Shell s) (hr : ∀ v ∈ s, rot v ∈ s) (hc : Herm s c)
    (hm : mass s c = 2/3) (low : ∀ z, -1 < val s c z) :
    797/1000 < ∑ v ∈ s, contribution c v := by
  obtain ⟨S,hS⟩ := force_pos h hc low
  obtain ⟨m,he⟩ := mean_exists ⊤ (S ∪ stages s)
  have e : ExactOn m (stages s) := fun _ hv => he _ (mem_union_right _ hv)
  have he' : 0 < m.av (fun z => tgt (val s c z)) :=
    hS m (fun _ hv => he _ (mem_union_left _ hv))
  have eq (t : ℝ) : tgt t = 1/3000 * (1605-4674*t+6*t^2+7000*t^3-3000*t^4) := by
    unfold tgt
    ring
  have hs := stage_sep h e
  simp only [eq,m.av_scale,m.av_sub,m.av_add,m.av_const,hs.mean_zero h hc,hs.mean_sq h hc,
    mom4 h hc e,hm] at he'
  have he3 := mom3 h hr hc e
  have ht :
      (∑ v ∈ s, contribution c v) =
        3 * (∑ v ∈ s, ‖c v‖^4) +
        7/3 * (∑ v ∈ s, 2*‖c v‖*‖c (rot v)‖*‖c (rot (rot v))‖) := by
    rw [mul_sum,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro v _
    unfold contribution
    ring
  linarith only [ht,he3,he']

lemma sum_rot {R : Type} [AddCommMonoid R] (hr : ∀ v ∈ s, rot v ∈ s) (f : Plane → R) :
    ∑ v ∈ s, f (rot v) = ∑ v ∈ s, f v := by
  refine sum_bij' (fun v _ => rot v) (fun v _ => rot (rot v)) hr
    (fun v hv => hr _ (hr _ hv)) ?_ ?_ ?_
  all_goals simp

end HexWave
end
