module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Analysis.PlanarCosineSums.PolynomialBounds

-- Reorganized for Lean 4.35.0. See NOTICE for sources and credits.

@[expose] public section

-- 4. Differentiation and the scalar obstruction to first contact.
noncomputable section
namespace HexWave
open Real Set Filter Finset
open scoped Topology

lemma major_der (t : ℝ) : HasDerivAt major (gp t) t := by
  have e := (((((((((hasDerivAt_const (x := t) (3358275 : ℝ)).add
    ((hasDerivAt_id' t).const_mul (2163980:ℝ))).sub
    (((hasDerivAt_id' t).pow 2).const_mul (1311346:ℝ))).sub
    (((hasDerivAt_id' t).pow 3).const_mul (67073:ℝ))).add
    (((hasDerivAt_id' t).pow 4).const_mul (30088:ℝ))).sub
    (((hasDerivAt_id' t).pow 5).const_mul (14919:ℝ))).add
    (((hasDerivAt_id' t).pow 6).const_mul (4437:ℝ))).sub
    (((hasDerivAt_id' t).pow 7).const_mul (534:ℝ))).div_const (2000000:ℝ))
  convert e using 1
  all_goals first | (funext y; unfold major q; simp only [Pi.add_apply,Pi.sub_apply,Pi.pow_apply]; ring) | (unfold gp; ring)

lemma gp_der (t : ℝ) : HasDerivAt gp (gpp t) t := by
  have e := ((((((((hasDerivAt_const (x := t) (2163980 : ℝ)).sub
    ((hasDerivAt_id' t).const_mul (2622692:ℝ))).sub
    (((hasDerivAt_id' t).pow 2).const_mul (201219:ℝ))).add
    (((hasDerivAt_id' t).pow 3).const_mul (120352:ℝ))).sub
    (((hasDerivAt_id' t).pow 4).const_mul (74595:ℝ))).add
    (((hasDerivAt_id' t).pow 5).const_mul (26622:ℝ))).sub
    (((hasDerivAt_id' t).pow 6).const_mul (3738:ℝ))).div_const (2000000:ℝ))
  convert e using 1
  all_goals first | rfl | (unfold gpp; ring)

lemma hpInt_der (t : ℝ) : HasDerivAt hpInt (hp t) t := by
  have e := (((((((hasDerivAt_id' t).const_mul (62716:ℝ)).sub
    (((hasDerivAt_id' t).pow 2).const_mul (113085:ℝ))).add
    (((hasDerivAt_id' t).pow 3).const_mul (69858:ℝ))).sub
    (((hasDerivAt_id' t).pow 4).const_mul (2787:ℝ))).add
    (((hasDerivAt_id' t).pow 5).const_mul (482:ℝ))).div_const (200000:ℝ))
  convert e using 1
  all_goals first | rfl | (unfold hp; ring)

lemma at_max_second {f f' : ℝ → ℝ} {x a : ℝ}
    (h : IsLocalMax f x) (hd : ∀ t, HasDerivAt f (f' t) t)
    (hdd : HasDerivAt f' a x) : f' x = 0 ∧ a ≤ 0 := by
  have h1 := h.hasDerivAt_eq_zero (hd x)
  refine ⟨h1, ?_⟩
  by_contra! h2
  have he : deriv f = f' := funext fun y => (hd y).deriv
  have h3 : IsLocalMin f x := isLocalMin_of_deriv_deriv_pos
    (by rw [he,hdd.deriv]; exact h2) (he.symm ▸ h1) (hd x).continuousAt
  have loc : f =ᶠ[𝓝 x] (fun _ => f x) := by
    filter_upwards [h, h3] with t ht hu using le_antisymm ht hu
  have e := loc.deriv.deriv_eq
  rw [he,hdd.deriv] at e
  simp at e
  exact h2.ne' e

lemma no_contact {t X Y A B C : ℝ} (lo : -1 < t) (hi : t ≤ 5/2)
    (val : X^2+Y^2 = major t) (trace : A+C = -t)
    (e1 : 2*(A*X+B*Y) = gp t*X) (e2 : 2*(B*X+C*Y) = gp t*Y)
    (lap : 2*(A^2+2*B^2+C^2)-2*major t-gpp t*major t+t*gp t ≤ 0) :
    False := by
  rcases hi.eq_or_lt with he|ht
  · subst t
    have hm : major (5/2) = 0 := by unfold major; ring
    rw [hm] at lap
    nlinarith only [lap, gp_end.1, sq_nonneg (A-C), sq_nonneg B,
      congrArg (fun r : ℝ => r^2) trace]
  have hv : 0 < X^2+Y^2 := by
    rw [val]
    unfold major
    exact mul_pos (mul_pos (by linarith) (by linarith)) (q_pos _ lo.le ht.le)
  have det : (2*A-gp t)*(2*C-gp t)-4*B^2 = 0 := by
    apply (mul_eq_zero.mp (show ((2*A-gp t)*(2*C-gp t)-4*B^2)*(X^2+Y^2) = 0 from ?_)).resolve_right hv.ne'
    linear_combination ((2*C-gp t)*X-2*B*Y)*e1 + ((2*A-gp t)*Y-2*B*X)*e2
  have e : (t+gp t)*(2*t+gp t)-(2+gpp t)*major t =
      2*(A^2+2*B^2+C^2)-2*major t-gpp t*major t+t*gp t := by
    linear_combination det - 2*(A+C-t-gp t)*trace
  exact (d_pos _ lo.le ht.le).not_ge (e.trans_le lap)

end HexWave
end

-- 5. The Helmholtz equation and directional derivatives of a finite plane wave.
noncomputable section
namespace HexWave
open Real Set Filter Finset
open scoped Topology

abbrev Coefs := Plane → ℂ

def ex : Plane := (1,0)
def ey : Plane := (0,1)
def spec (s : Finset Plane) (c : Coefs) (z : Plane) := ∑ v ∈ s, c v * ch v z
def val (s : Finset Plane) (c : Coefs) (z : Plane) : ℝ := (spec s c z).re
def dif (d : Plane) (c : Coefs) (v : Plane) : ℂ := c v * (↑(dot v d) * Complex.I)
def trans (c : Coefs) (z : Plane) (v : Plane) : ℂ := c v * ch v z
def energy (s : Finset Plane) (c : Coefs) (z : Plane) : ℝ :=
  val s (dif ex c) z ^ 2 + val s (dif ey c) z ^ 2
def defect (s : Finset Plane) (c : Coefs) (z : Plane) : ℝ :=
  energy s c z - major (val s c z)
def dd (s : Finset Plane) (c : Coefs) (z d : Plane) : ℝ :=
  2 * (val s (dif ex c) z * val s (dif d (dif ex c)) z +
       val s (dif ey c) z * val s (dif d (dif ey c)) z) -
    gp (val s c z) * val s (dif d c) z

lemma ch_der (u z d : Plane) (t : ℝ) :
    HasDerivAt (fun r : ℝ => ch u (z+r • d))
      (ch u (z+t • d) * (↑(dot u d)*Complex.I)) t := by
  have e := (((((hasDerivAt_id' t).mul_const (dot u d)).const_add
    (dot u z)).ofReal_comp).mul_const Complex.I).cexp
  simpa only [ch,dot_add,dot_smul,one_mul] using e

lemma spec_der (s : Finset Plane) (c : Coefs) (z d : Plane) (t : ℝ) :
    HasDerivAt (fun r : ℝ => spec s c (z+r • d))
      (spec s (dif d c) (z+t • d)) t := by
  unfold spec
  refine HasDerivAt.fun_sum (u := s)
    (A := fun v (r : ℝ) => c v * ch v (z+r • d))
    (A' := fun v => dif d c v * ch v (z+t • d)) ?_
  intro v _
  convert (ch_der v z d t).const_mul (c v) using 1
  all_goals first | (unfold dif; ring)

lemma val_der (s : Finset Plane) (c : Coefs) (z d : Plane) (t : ℝ) :
    HasDerivAt (fun r : ℝ => val s c (z+r • d))
      (val s (dif d c) (z+t • d)) t := by
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (spec_der s c z d t)

lemma dif_comm (x y : Plane) (c : Coefs) : dif x (dif y c) = dif y (dif x c) := by
  funext v; simp only [dif]; ring

lemma val_lap {s : Finset Plane} (hs : ∀ v ∈ s, dot v v = 1) (c : Coefs) (z : Plane) :
    val s (dif ex (dif ex c)) z + val s (dif ey (dif ey c)) z = -val s c z := by
  unfold val spec
  rw [← Complex.add_re,← Complex.neg_re,← Finset.sum_add_distrib,← Finset.sum_neg_distrib]
  congr 1
  apply sum_congr rfl
  intro v hv
  have e := hs v hv
  have e' : (v.1:ℂ)^2+(v.2:ℂ)^2 = 1 := by
    norm_cast
    unfold dot at e
    linarith
  simp only [dif,ex,ey,dot,mul_one,mul_zero,add_zero,zero_add]
  calc
    _ = c v * ch v z * (↑v.1^2+↑v.2^2) * Complex.I^2 := by ring
    _ = _ := by rw [e',Complex.I_sq]; ring

lemma defect_der (s : Finset Plane) (c : Coefs) (z d : Plane) (t : ℝ) :
    HasDerivAt (fun r : ℝ => defect s c (z+r • d)) (dd s c (z+t • d) d) t := by
  have e := (((val_der s (dif ex c) z d t).pow 2).add
    ((val_der s (dif ey c) z d t).pow 2)).sub
    ((major_der _).comp t (val_der s c z d t))
  convert e using 1
  all_goals first | rfl | (unfold dd; push_cast; ring)

def d2 (s : Finset Plane) (c : Coefs) (z d : Plane) : ℝ :=
  2 * (val s (dif d (dif ex c)) z ^ 2 +
    val s (dif ex c) z * val s (dif d (dif d (dif ex c))) z +
    val s (dif d (dif ey c)) z ^ 2 +
    val s (dif ey c) z * val s (dif d (dif d (dif ey c))) z) -
    gpp (val s c z)*(val s (dif d c) z)^2 - gp (val s c z)*val s (dif d (dif d c)) z

lemma dd_der (s : Finset Plane) (c : Coefs) (z d : Plane) (t : ℝ) :
    HasDerivAt (fun r : ℝ => dd s c (z+r • d) d) (d2 s c (z+t • d) d) t := by
  have e := ((((val_der s (dif ex c) z d t).mul
    (val_der s (dif d (dif ex c)) z d t)).add
    ((val_der s (dif ey c) z d t).mul
    (val_der s (dif d (dif ey c)) z d t))).const_mul 2).sub
    (((gp_der _).comp t (val_der s c z d t)).mul (val_der s (dif d c) z d t))
  convert e using 1
  all_goals first | rfl | (unfold d2; simp only [Function.comp_apply]; ring)

lemma at_maximum {s : Finset Plane} (hs : ∀ v ∈ s, dot v v = 1) (c : Coefs)
    (lo : -1 < val s c 0) (hi : val s c 0 ≤ 5/2)
    (h0 : defect s c 0 = 0) (hm : ∀ z, defect s c z ≤ 0) : False := by
  have hder (d : Plane) : dd s c 0 d = 0 ∧ d2 s c 0 d ≤ 0 := by
    have hmax : IsLocalMax (fun r : ℝ => defect s c ((0:Plane)+r • d)) 0 :=
      Eventually.of_forall (fun t => by simpa only [zero_smul,add_zero,h0] using hm (0+t • d))
    simpa only [zero_smul,add_zero] using
      (at_max_second hmax (defect_der s c 0 d) (dd_der s c 0 d 0))
  have ht := val_lap hs c 0
  have h := sub_eq_zero.mp h0
  unfold energy at h
  obtain ⟨e1,h1⟩ := hder ex
  obtain ⟨e2,h2⟩ := hder ey
  unfold dd at e1 e2
  unfold d2 at h1 h2
  rw [dif_comm ex ey c] at e1 h1
  refine no_contact (B := val s (dif ey (dif ex c)) 0) lo hi h ht ?_ ?_ ?_
  · linarith only [e1]
  · linarith only [e2]
  have hx := val_lap hs (dif ex c) 0
  have hy := val_lap hs (dif ey c) 0
  have hx' := congrArg (fun t => val s (dif ex c) 0 * t) hx
  have hy' := congrArg (fun t => val s (dif ey c) 0 * t) hy
  have ht' := congrArg (fun t => gp (val s c 0) * t) ht
  have h' := congrArg (fun t => gpp (val s c 0) * t) h
  simp only [dif_comm ex ey c] at hx' hy'
  linarith only [h1,h2,hx',hy',ht',h',h]

end HexWave
end

-- 6. The compact closure of all translations gives a first contact if the gradient bound fails.
noncomputable section
namespace HexWave
open Real Set Filter Finset
open scoped Topology

def hull (c : Coefs) : Set Coefs := closure (Set.range (trans c))

lemma hull_compact (c : Coefs) : IsCompact (hull c) := by
  have h := isCompact_univ_pi (fun i : Plane => isCompact_closedBall (0:ℂ) ‖c i‖)
  apply h.of_isClosed_subset isClosed_closure
  apply closure_minimal _ h.isClosed
  rintro _ ⟨z,rfl⟩ v _
  simp [Metric.mem_closedBall,trans,ch_norm]

lemma hull_trans {b c : Coefs} (hb : b ∈ hull c) (z : Plane) : trans b z ∈ hull c := by
  have h : Continuous (fun a : Coefs => trans a z) := by unfold trans; fun_prop
  apply (closure_minimal (s := Set.range (trans c)) (t := (fun a => trans a z) ⁻¹' hull c)
    _ (isClosed_closure.preimage h)) hb
  rintro _ ⟨y,rfl⟩
  exact subset_closure ⟨y+z,by funext v; simp only [trans,ch_add,mul_assoc]⟩

lemma val_trans (s : Finset Plane) (b : Coefs) (z : Plane) :
    val s (trans b z) 0 = val s b z := by simp [val,spec,trans]

lemma trans_dif (b : Coefs) (d z : Plane) :
    dif d (trans b z) = trans (dif d b) z := by
  funext v
  unfold dif trans
  ring

lemma trans_smul (b : Coefs) (r : ℝ) (z : Plane) :
    trans (r • b) z = r • trans b z := by
  funext v
  simp [trans,Complex.real_smul,mul_assoc]

lemma val_scale (s : Finset Plane) (b : Coefs) (r : ℝ) (z : Plane) :
    val s (r • b) z = r * val s b z := by
  simp only [val,spec,Pi.smul_apply,Complex.real_smul,mul_assoc,← mul_sum]
  simp

lemma defect_trans (s : Finset Plane) (b : Coefs) (z : Plane) :
    defect s (trans b z) 0 = defect s b z := by
  simp only [defect,energy,trans_dif,val_trans]

lemma val_cont (s : Finset Plane) : Continuous (fun b : Coefs => val s b 0) := by
  unfold val spec
  fun_prop

lemma defect_cont (s : Finset Plane) : Continuous (fun b : Coefs => defect s b 0) := by
  unfold defect energy
  have h := val_cont s
  have m : Continuous major := continuous_iff_continuousAt.mpr fun t => (major_der t).continuousAt
  have e (d : Plane) : Continuous (fun b : Coefs => val s (dif d b) 0) :=
    h.comp (show Continuous (dif d) by unfold dif; fun_prop)
  exact ((e ex).pow 2 |>.add ((e ey).pow 2)).sub (m.comp h)

lemma gradient {s : Finset Plane} (hs : ∀ v ∈ s, dot v v = 1)
    (c : Coefs) (a : ℝ) (ha : -1 < a) (lower : ∀ z, a ≤ val s c z)
    (z : Plane) : val s c z ≤ 5/2 ∧ energy s c z ≤ major (val s c z) := by
  let F : ℝ × Coefs → ℝ := fun t => val s (t.1 • t.2) 0
  let P : ℝ × Coefs → ℝ := fun t => defect s (t.1 • t.2) 0
  have fc : Continuous F := (val_cont s).comp (continuous_fst.smul continuous_snd)
  have pc : Continuous P := (defect_cont s).comp (continuous_fst.smul continuous_snd)
  let B : Set (ℝ × Coefs) := {t | 0 ≤ P t ∨ 5/2 ≤ F t}
  have bc : IsClosed B :=
    (isClosed_le continuous_const pc).union (isClosed_le continuous_const fc)
  let K := (Icc (0:ℝ) 1 ×ˢ hull c) ∩ B
  have kc : IsCompact K := (isCompact_Icc.prod (hull_compact c)).inter_right bc
  have hn : ∀ y ∈ hull c, ∀ t ∈ Icc (0:ℝ) 1, (t,y) ∉ B := by
    intro y hy t ht ht'
    obtain ⟨⟨r,b⟩,⟨⟨hr,hb⟩,bad⟩,maxi⟩ := kc.exists_isMinOn
      (show K.Nonempty from ⟨(t,y),⟨ht,hy⟩,ht'⟩) continuous_fst.continuousOn
    change 0 ≤ r ∧ r ≤ 1 at hr
    change 0 ≤ defect s (r • b) 0 ∨ 5/2 ≤ val s (r • b) 0 at bad
    have rp : 0 < r := by
      rcases hr.1.eq_or_lt with e|e
      · subst r
        norm_num [defect,energy,val,spec,dif,major,q] at bad
      exact e
    have hm (w : Coefs) (hw : w ∈ hull c) :
        defect s (r • w) 0 ≤ 0 ∧ val s (r • w) 0 ≤ 5/2 := by
      have hg : ∀ᶠ j : ℝ in 𝓝[<] r, P (j,w) ≤ 0 ∧ F (j,w) ≤ 5/2 := by
        filter_upwards [Ioo_mem_nhdsLT rp] with j hj
        have no : (j,w) ∉ B := by
          intro e
          have htj : (j,w) ∈ K := ⟨⟨⟨hj.1.le,hj.2.le.trans hr.2⟩,hw⟩,e⟩
          exact hj.2.not_ge (maxi htj)
        exact ⟨le_of_not_ge (fun e => no (Or.inl e)),le_of_not_ge (fun e => no (Or.inr e))⟩
      have hh : Continuous (fun j : ℝ => (j,w)) := by fun_prop
      exact ⟨le_of_tendsto ((pc.comp hh).continuousWithinAt.tendsto) (hg.mono fun _ h => h.1),
        le_of_tendsto ((fc.comp hh).continuousWithinAt.tendsto) (hg.mono fun _ h => h.2)⟩
    have low : a ≤ val s b 0 := by
      apply (closure_minimal (s := Set.range (trans c)) (t := {u | a ≤ val s u 0})
        _ (isClosed_le continuous_const (val_cont s))) hb
      rintro _ ⟨z,rfl⟩
      change a ≤ val s (trans c z) 0
      rw [val_trans]
      exact lower z
    have mn : -1 < val s (r • b) 0 := by
      rw [val_scale]
      nlinarith [mul_pos rp (show 0 < val s b 0 + 1 by linarith)]
    have high := (hm b hb).2
    have hn0 : 0 ≤ defect s (r • b) 0 := by
      rcases bad with e|e
      · exact e
      unfold defect
      rw [le_antisymm high e]
      unfold major energy
      ring_nf
      positivity
    refine at_maximum hs _ mn high (le_antisymm (hm b hb).1 hn0) ?_
    intro w
    rw [← defect_trans,trans_smul]
    exact (hm _ (hull_trans hb w)).1
  have h := hn (trans c z) (subset_closure ⟨z,rfl⟩) 1 (by simp)
  change ¬ (0 ≤ defect s ((1:ℝ) • trans c z) 0 ∨ 5/2 ≤ val s ((1:ℝ) • trans c z) 0) at h
  rw [one_smul,defect_trans,val_trans,defect] at h
  exact ⟨le_of_not_ge (fun e => h (Or.inr e)),sub_nonpos.mp (le_of_not_ge (fun e => h (Or.inl e)))⟩

/-- Pass to the endpoint through r • c, 0 ≤ r < 1. Translates may approach -1. -/
lemma gradient_weak {s : Finset Plane} (hs : ∀ v ∈ s, dot v v = 1)
    (c : Coefs) (lower : ∀ z, -1 ≤ val s c z) (z : Plane) :
    val s c z ≤ 5/2 ∧ energy s c z ≤ major (val s c z) := by
  let K : Set ℝ := {r | val s (r • trans c z) 0 ≤ 5/2 ∧ defect s (r • trans c z) 0 ≤ 0}
  have hc : Continuous (fun r : ℝ => r • trans c z) := continuous_id.smul continuous_const
  have closed : IsClosed K :=
    (isClosed_le ((val_cont s).comp hc) continuous_const).inter
      (isClosed_le ((defect_cont s).comp hc) continuous_const)
  have sub : Set.Ico (0:ℝ) 1 ⊆ K := by
    intro r hr
    have hlow (y : Plane) : -r ≤ val s (r • c) y := by
      rw [val_scale]
      simpa using mul_le_mul_of_nonneg_left (lower y) hr.1
    have h := gradient hs (r • c) (-r) (neg_lt_neg hr.2) hlow z
    change val s (r • trans c z) 0 ≤ 5/2 ∧ defect s (r • trans c z) 0 ≤ 0
    rw [← trans_smul, val_trans, defect_trans, defect, sub_nonpos]
    exact h
  have limit : (1:ℝ) ∈ closure (Set.Ico (0:ℝ) 1) := by
    rw [closure_Ico (by norm_num : (0:ℝ) ≠ 1)]
    exact ⟨zero_le_one,le_rfl⟩
  have h := closure_minimal sub closed limit
  change val s ((1:ℝ) • trans c z) 0 ≤ 5/2 ∧ defect s ((1:ℝ) • trans c z) 0 ≤ 0 at h
  rwa [one_smul,val_trans,defect_trans,defect,sub_nonpos] at h

end HexWave
end
