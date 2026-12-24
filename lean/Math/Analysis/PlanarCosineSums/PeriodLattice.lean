module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Analysis.PlanarCosineSums.Moments

-- Reorganized for Lean 4.35.0. See NOTICE for sources and credits.

@[expose] public section

-- 11. The period lattice of one orbit separates every frequency outside it up to sign.
noncomputable section
namespace HexWave
open Real Set Filter Finset
open scoped Topology

def period (u : Plane) : AddSubgroup Plane where
  carrier := {z | ch u z = 1 ∧ ch (rot u) z = 1}
  zero_mem' := ⟨ch_zero _,ch_zero _⟩
  add_mem' := by
    intro a b ha hb
    obtain ⟨ha₁,ha₂⟩ := ha
    obtain ⟨hb₁,hb₂⟩ := hb
    exact ⟨by rw [ch_add,ha₁,hb₁,one_mul],by rw [ch_add,ha₂,hb₂,one_mul]⟩
  neg_mem' := by
    intro a ha
    obtain ⟨h₁,h₂⟩ := ha
    exact ⟨by rw [ch_neg,h₁,star_one],by rw [ch_neg,h₂,star_one]⟩

lemma period_orbit {u v z : Plane} (hv : v ∈ orbit u) (hz : z ∈ period u) : ch v z = 1 := by
  obtain ⟨h₁,h₂⟩ : ch u z = 1 ∧ ch (rot u) z = 1 := hz
  have h₃ : ch (rot (rot u)) z = 1 := by
    rw [rot2,sub_eq_add_neg,add_ch,neg_ch,neg_ch,h₁,h₂,star_one,one_mul]
  simp only [orbit,Finset.mem_insert,Finset.mem_singleton] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [neg_ch,h₁,h₂,h₃,star_one]

def dual (u : Plane) (a b : ℝ) : Plane :=
  ((4*a+2*b)/3) • u + ((2*a+4*b)/3) • rot u

lemma dual_eq {u : Plane} (hu : dot u u = 1) (a b : ℝ) :
    dot u (dual u a b) = a ∧ dot (rot u) (dual u a b) = b := by
  simp only [dual,dot_add,dot_smul,dot_sym (rot u) u,dot_rot,rot_dot,hu]
  constructor <;> ring

lemma dual_period {u : Plane} (hu : dot u u = 1) :
    dual u (2*π) 0 ∈ period u ∧ dual u 0 (2*π) ∈ period u := by
  obtain ⟨a,b⟩ := dual_eq hu (2*π) 0
  obtain ⟨c,d⟩ := dual_eq hu 0 (2*π)
  exact ⟨⟨by simp [ch,a,Complex.exp_two_pi_mul_I], by simp [ch,b]⟩,
         ⟨by simp [ch,c], by simp [ch,d,Complex.exp_two_pi_mul_I]⟩⟩

lemma dot_rot_form (v u : Plane) :
    4*((dot v u)^2 + dot v u * dot v (rot u) + (dot v (rot u))^2) =
      3*dot v v*dot u u := by
  simp only [dot,rot]
  linear_combination (v.1*u.2-v.2*u.1)^2 * rt_sq

lemma dual_recover {u v w : Plane} (hu : dot u u = 1) (ha : dot v u = dot w u)
    (hb : dot v (rot u) = dot w (rot u)) : v=w := by
  have he := dot_rot_form (v + -w) u
  rw [add_dot,add_dot,neg_dot,neg_dot,ha,hb,add_neg_cancel,add_neg_cancel,hu] at he
  apply sub_eq_zero.mp
  rw [sub_eq_add_neg]
  exact dot_eq _ (by linarith)

lemma lattice {u v : Plane} (hu : dot u u = 1) (h : ¬ Bad (period u) v) :
    ∃ m n : ℤ, v = (m:ℝ) • u + (n:ℝ) • rot u := by
  unfold Bad at h
  push Not at h
  obtain ⟨m,hm⟩ := (Real.cos_eq_one_iff _).mp (h _ (dual_period hu).1)
  obtain ⟨n,hn⟩ := (Real.cos_eq_one_iff _).mp (h _ (dual_period hu).2)
  simp only [dual,dot_add,dot_smul] at hm hn
  refine ⟨m,n,dual_recover hu ?_ ?_⟩
  all_goals
    simp only [add_dot,smul_dot,dot_sym (rot u) u,dot_rot,rot_dot,hu]
    apply mul_left_cancel₀ Real.pi_pos.ne'
    linarith only [hm,hn]

lemma lattice_norm {u : Plane} (hu : dot u u = 1) (m n : ℝ) :
    dot (m • u + n • rot u) (m • u + n • rot u) = m^2 - m*n + n^2 := by
  simp only [add_dot,smul_dot,dot_add,dot_smul,dot_sym (rot u) u,dot_rot,rot_dot,hu]
  ring

lemma lattice_small (m n : ℤ) (h : m^2 - m*n + n^2 ≤ 4) :
    -2 ≤ m ∧ m ≤ 2 ∧ -2 ≤ n ∧ n ≤ 2 := by
  have a : 3*m^2 ≤ 16 := by nlinarith [sq_nonneg (m-2*n)]
  have b : 3*n^2 ≤ 16 := by nlinarith [sq_nonneg (n-2*m)]
  constructor
  · by_contra! e
    have : m ≤ -3 := by omega
    nlinarith
  refine ⟨?_,?_,?_⟩
  · by_contra! e
    have : 3 ≤ m := by omega
    nlinarith
  · by_contra! e
    have : n ≤ -3 := by omega
    nlinarith
  · by_contra! e
    have : 3 ≤ n := by omega
    nlinarith

set_option maxHeartbeats 2800000 in
lemma small_pair (u : Plane) (m n : ℤ) (h : m^2-m*n+n^2 ≤ 4) :
    ∃ a ∈ orbit u, ∃ b ∈ orbit u, (m:ℝ) • u + (n:ℝ) • rot u = a+b := by
  obtain ⟨ml,mu,nl,nu⟩ := lattice_small m n h
  have h1 : u ∈ orbit u := by simp [orbit]
  have h2 : rot u ∈ orbit u := by simp [orbit]
  have h3 : rot (rot u) ∈ orbit u := by simp [orbit]
  interval_cases m <;> interval_cases n <;> norm_num at h
  · exact ⟨rot (rot u),h3,rot (rot u),h3,by norm_num [rot2,two_smul]; abel⟩
  · exact ⟨rot (rot u),h3,-u,orbit_neg h1,by norm_num [rot2,two_smul]; abel⟩
  · exact ⟨-u,orbit_neg h1,-u,orbit_neg h1,by norm_num [rot2,two_smul]⟩
  · exact ⟨rot (rot u),h3,-rot u,orbit_neg h2,by norm_num [rot2,two_smul]; abel⟩
  · exact ⟨-u,orbit_neg h1,-rot u,orbit_neg h2,by norm_num [rot2,two_smul]⟩
  · exact ⟨rot u,h2,rot (rot u),h3,by norm_num [rot2,two_smul]⟩
  · exact ⟨rot u,h2,-u,orbit_neg h1,by norm_num [rot2,two_smul]; abel⟩
  · exact ⟨-rot u,orbit_neg h2,-rot u,orbit_neg h2,by norm_num [rot2,two_smul]⟩
  · exact ⟨u,h1,rot (rot u),h3,by norm_num [rot2,two_smul]; abel⟩
  · exact ⟨u,h1,-u,orbit_neg h1,by norm_num [rot2,two_smul]⟩
  · exact ⟨-u,orbit_neg h1,-rot (rot u),orbit_neg h3,by norm_num [rot2,two_smul]⟩
  · exact ⟨rot u,h2,rot u,h2,by norm_num [rot2,two_smul]⟩
  · exact ⟨u,h1,-rot u,orbit_neg h2,by norm_num [rot2,two_smul]⟩
  · exact ⟨-rot u,orbit_neg h2,-rot (rot u),orbit_neg h3,by norm_num [rot2,two_smul]⟩
  · exact ⟨u,h1,rot u,h2,by norm_num [rot2,two_smul]⟩
  · exact ⟨rot u,h2,-rot (rot u),orbit_neg h3,by norm_num [rot2,two_smul]; abel⟩
  · exact ⟨u,h1,u,h1,by norm_num [rot2,two_smul]⟩
  · exact ⟨u,h1,-rot (rot u),orbit_neg h3,by norm_num [rot2,two_smul]; abel⟩
  · exact ⟨-rot (rot u),orbit_neg h3,-rot (rot u),orbit_neg h3,by norm_num [rot2,two_smul]; abel⟩

lemma orbit_unit {u v : Plane} (hu : dot u u = 1) (hv : v ∈ orbit u) : dot v v = 1 := by
  simp only [orbit,Finset.mem_insert,Finset.mem_singleton] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [neg_dot,dot_neg,neg_neg,rot_dot,hu]

lemma outside_bad {u v w : Plane} (hu : dot u u = 1) (hv : dot v v = 1) (hw : dot w w = 1)
    (ho : v ∉ orbit u) (hne : v+w ≠ 0) : Bad (period u) (v+w) := by
  by_contra h
  obtain ⟨m,n,hm⟩ := lattice hu h
  have hb : dot (v+w) (v+w) ≤ 4 := by
    rw [add_dot,dot_add,dot_add,hv,hw,dot_sym w v]
    have t := dot_sq_le v w
    rw [hv,hw] at t
    nlinarith
  rw [hm,lattice_norm hu] at hb
  obtain ⟨a,ha,b,hb',he⟩ := small_pair u m n (by exact_mod_cast hb)
  rcases chord hv hw (orbit_unit hu ha) (orbit_unit hu hb') hne (hm.trans he) with rfl|rfl
  · exact ho ha
  exact ho hb'

lemma outside_sep {s : Finset Plane} (h : Shell s) {u : Plane} (hu : u ∈ s) :
    ∃ m : Mean (period u), Separated m (s \ orbit u) := by
  have hu' := h.unit u hu
  apply sep_exists
  · intro v hv
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hv
    have hv' := h.unit _ h1
    have neq : v+v ≠ 0 := by
      intro he
      have e := congrArg (fun z => dot z v) he
      simp only [add_dot,hv',zero_dot] at e
      norm_num at e
    obtain ⟨z,hz,hn⟩ := outside_bad hu' hv' hv' h2 neq
    refine ⟨z,hz,fun eq => hn ?_⟩
    rw [add_dot,← two_mul,cos_two_mul,eq]
    norm_num
  intro v hv w hw hn
  exact outside_bad hu' (h.unit _ (mem_sdiff.mp hv).1) (h.unit _ (mem_sdiff.mp hw).1)
    (mem_sdiff.mp hv).2 hn

end HexWave
end

-- 12. Averaging over that lattice preserves exterior variance and gives two-point bounds.
noncomputable section
namespace HexWave
open Real Set Filter Finset
open scoped Topology

variable {s : Finset Plane} {c d : Coefs} {u : Plane} {m : Mean (period u)}

lemma Herm.restrict {t : Finset Plane} (hc : Herm s c) (ht : t ⊆ s) : Herm t c :=
  fun v hv => hc v (ht hv)

lemma split_val (ht : orbit u ⊆ s) (c : Coefs) (z y : Plane) (hy : y ∈ period u) :
    val s c (z+y) = val (orbit u) c z + val (s \ orbit u) (trans c z) y := by
  have he : val (orbit u) c (z+y) = val (orbit u) c z := by
    unfold val spec
    congr 1
    apply sum_congr rfl
    intro v hv
    rw [ch_add,period_orbit hv hy,mul_one]
  rw [← he,← vtrans]
  unfold val spec
  rw [← Complex.add_re,add_comm (∑ v ∈ orbit u, _),Finset.sum_sdiff ht]

lemma av_shift (h : Shell s) (ht : orbit u ⊆ s) (hc : Herm s c)
    (e : Separated m (s \ orbit u)) (z : Plane) :
    m.av (fun y => val s c (z+y)) = val (orbit u) c z := by
  have h' := hc.restrict (show s \ orbit u ⊆ s from sdiff_subset)
  rw [m.av_cong _ _ (split_val ht c z),m.av_add,m.av_const,
    e.mean_zero (shell_out h u) (herm_trans h' z),add_zero]

lemma av_shift_sq (h : Shell s) (ht : orbit u ⊆ s) (hc : Herm s c)
    (e : Separated m (s \ orbit u)) (z : Plane) (r : ℝ) :
    m.av (fun y => (r+val s c (z+y))^2) =
      (r+val (orbit u) c z)^2 + mass (s \ orbit u) c := by
  have h' := hc.restrict (show s \ orbit u ⊆ s from sdiff_subset)
  let g := r+val (orbit u) c z
  let t := s \ orbit u
  have eq (y : Plane) (hy : y ∈ period u) :
      (r+val s c (z+y))^2 = g^2+2*g*val t (trans c z) y+val t (trans c z) y^2 := by
    rw [split_val ht c z y hy]
    unfold g t
    ring
  rw [m.av_cong _ _ eq,m.av_add,m.av_add,m.av_const,m.av_scale,
    e.mean_zero (shell_out h u) (herm_trans h' z),e.mean_sq (shell_out h u) (herm_trans h' z),
    mass_trans,mul_zero,add_zero]

lemma av_shift_energy (h : Shell s) (ht : orbit u ⊆ s) (hc : Herm s c)
    (e : Separated m (s \ orbit u)) (z : Plane) :
    m.av (fun y => energy s c (z+y)) = energy (orbit u) c z + mass (s \ orbit u) c := by
  have hv (d : Plane) := av_shift_sq h ht (herm_dif hc d) e z 0
  simp only [zero_add] at hv
  unfold energy
  rw [m.av_add,hv ex,hv ey,← mass_dif _ (shell_out h u) c]
  ring

lemma conditional_low (h : Shell s) (hr : ∀ v ∈ s, rot v ∈ s) (hc : Herm s c) (hu : u ∈ s)
    (low : ∀ z, -1 < val s c z)
    (z : Plane) : 27/40*mass (s \ orbit u) c < 1+val (orbit u) c z := by
  obtain ⟨m,e⟩ := outside_sep h hu
  have ht := orbit_sub h hr hu
  have hb := m.av_mono (fun y => energy s c (z+y))
    (fun y => 9/4*(1+val s c (z+y))-11/20*(1+val s c (z+y))^2) (by
      intro y _
      obtain ⟨hu',he⟩ := gradient_weak h.unit c (fun y => (low y).le) (z+y)
      exact he.trans (major_bnd ((low _).le) hu'))
  rw [av_shift_energy h ht hc e,m.av_sub,m.av_scale,m.av_add,m.av_const,av_shift h ht hc e,
    m.av_scale,av_shift_sq h ht hc e] at hb
  have hv := m.av_pos (fun y => 1+val s c (z+y)) (by
    intro y _
    linarith [low (z+y)])
  rw [m.av_add,m.av_const,av_shift h ht hc e] at hv
  have hen : 0 ≤ energy (orbit u) c z := add_nonneg (sq_nonneg _) (sq_nonneg _)
  linarith only [hen,hb,hv,sq_nonneg (1+val (orbit u) c z)]

def corr (s : Finset Plane) (c : Coefs) (r : Plane) : ℝ :=
  ∑ v ∈ s, ‖c v‖^2 * cos (dot v r)

lemma shift_prod {H : AddSubgroup Plane} {M : Mean H} (h : Shell s) (hc : Herm s c)
    (e : Separated M s) (z r : Plane) :
    M.av (fun y => val s (trans c z) y * val s (trans c (z+r)) y) = corr s c r := by
  rw [e.mean_prod h (herm_trans hc z) (herm_trans hc (z+r))]
  apply sum_congr rfl
  intro v hv
  have eq : trans c z v * trans c (z+r) (-v) = ↑(‖c v‖^2 : ℝ) * ch (-v) r := by
    unfold trans
    rw [ch_add,← mul_neg_herm hc hv]
    calc
      _ = c v * c (-v) * (ch v z * ch (-v) z) * ch (-v) r := by ring
      _ = _ := by rw [← add_ch,add_neg_cancel,zero_ch,mul_one]
  rw [eq,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,ch_re,
    neg_dot,Real.cos_neg]

lemma conditional_pair (h : Shell s) (hr : ∀ v ∈ s, rot v ∈ s) (hc : Herm s c) (hu : u ∈ s)
    (low : ∀ z, -1 < val s c z) (z r : Plane) :
    -corr (s \ orbit u) c r ≤ (1+val (orbit u) c z)*(1+val (orbit u) c (z+r)) := by
  obtain ⟨m,e⟩ := outside_sep h hu
  have ht := orbit_sub h hr hu
  let t := s \ orbit u
  have h' := hc.restrict (show s \ orbit u ⊆ s from sdiff_subset)
  let g := fun z => 1+val (orbit u) c z
  have eq (y : Plane) (hy : y ∈ period u) :
      (1+val s c (z+y))*(1+val s c (z+r+y)) =
      g z*g (z+r) + g z*val t (trans c (z+r)) y + g (z+r)*val t (trans c z) y +
        val t (trans c z) y*val t (trans c (z+r)) y := by
    rw [split_val ht c z y hy,split_val ht c (z+r) y hy]
    unfold g t
    ring
  have hl (w : Plane) : 0 ≤ 1+val s c w := by linarith [low w]
  have hb := m.av_nn (fun y => (1+val s c (z+y))*(1+val s c (z+r+y)))
    (fun _ _ => mul_nonneg (hl _) (hl _))
  rw [m.av_cong _ _ eq,m.av_add,m.av_add,m.av_add,m.av_const,m.av_scale,m.av_scale,
    e.mean_zero (shell_out h u) (herm_trans h' z),
    e.mean_zero (shell_out h u) (herm_trans h' (z+r)),
    shift_prod (shell_out h u) h' e,mul_zero,mul_zero,add_zero,add_zero] at hb
  exact neg_le_iff_add_nonneg.mpr hb

def part (c : Coefs) (u : Plane) : ℝ :=
  ‖c u‖^2+‖c (rot u)‖^2+‖c (rot (rot u))‖^2

lemma mass_out (h : Shell s) (hr : ∀ v ∈ s, rot v ∈ s) (hc : Herm s c) (hu : u ∈ s) :
    mass (s \ orbit u) c = mass s c - 2*part c u := by
  have eq : mass (s \ orbit u) c + mass (orbit u) c = mass s c :=
    sum_sdiff (orbit_sub h hr hu)
  have eq' : mass (orbit u) c = 2*part c u := by
    unfold mass part
    rw [sum_orbit _ (h.unit u hu),norm_neg_herm hc hu,norm_neg_herm hc (hr _ hu),
      norm_neg_herm hc (hr _ (hr _ hu))]
    ring
  linarith only [eq,eq']

end HexWave
end
