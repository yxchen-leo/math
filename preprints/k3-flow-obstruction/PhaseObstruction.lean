import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Dynamics.Flow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.Algebra.SMul
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.Normed.Group.AddCircle

/-!
# A finite smooth correction for a local phase increment

This file proves a conditional separation theorem for flows in the metric and
manifold conventions of MO 239470. Its key ingredients are a simultaneous
mean-value estimate and the local addition law for a real phase difference.
The last section proves the stronger, single-time phase obstruction.
There is no topological existence assertion in this file.
-/

open scoped Manifold ContDiff Topology
open Set Filter
noncomputable section
namespace PhaseObstruction
universe u
variable {n : ℕ} {M : Type u} [MetricSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]

theorem time_deriv_continuous {F : ℝ × M → ℝ}
    (hf : ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓡 n)) 𝓘(ℝ, ℝ) 1 F) :
    Continuous (fun p : ℝ × M => deriv (fun r => F (r, p.2)) p.1) := by
  let I := (𝓘(ℝ, ℝ)).prod (𝓡 n)
  let f := fun (p : ℝ × M) (r : ℝ) => F (r,p.2)
  have H : ContMDiff (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) 1 (Function.uncurry f) :=
    hf.comp (contMDiff_snd.prodMk (contMDiff_snd.comp contMDiff_fst))
  rw [continuous_iff_continuousAt]
  intro p
  have h := ContMDiffAt.mfderiv_apply (J := I) (J' := I) (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ))
    (m := 0) (n := 1) (x₀ := p) f Prod.fst id (fun _ => 1)
    (H _) contMDiffAt_fst contMDiffAt_id contMDiffAt_const (by simp)
  have z : ContinuousAt (fun x : ℝ × M =>
      (inTangentCoordinates 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) Prod.fst (fun y => f y y.1)
        (fun y => fderiv ℝ (f y) y.1) p x) 1) p := by
    simpa only [mfderiv_eq_fderiv, id_eq] using! h.continuousAt
  have eq := inTangentCoordinates_model_space (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ))
    (@Prod.fst ℝ M) (fun y => f y y.1) (fun y => fderiv ℝ (f y) y.1) p
  exact (congrArg (fun L : ℝ × M → ℝ →L[ℝ] ℝ => ContinuousAt (fun x => L x 1) p) eq).mp z

omit [IsManifold (𝓡 n) ∞ M] in
theorem has_time_deriv {F : ℝ × M → ℝ}
    (hf : ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓡 n)) 𝓘(ℝ, ℝ) 1 F) (t : ℝ) (x : M) :
    HasDerivAt (fun r => F (r, x)) (deriv (fun r => F (r, x)) t) t := by
  have h : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 (fun r => F (r,x)) :=
    hf.comp (contMDiff_id.prodMk contMDiff_const)
  exact (h.contDiff.differentiable one_ne_zero t).hasDerivAt

/-- One mesh gives a positive derivative sum at every point of the parameter space. -/
theorem positive_mesh {X : Type*} [MetricSpace X] [CompactSpace X]
    (F G : ℝ → X → ℝ) (hc : Continuous (fun p : ℝ × X => G p.1 p.2))
    (hd : ∀ t x, HasDerivAt (fun r => F r x) (G t x) t)
    {a : ℝ} (ha : 0 < a) (h : ∀ x, a ≤ F 1 x - F 0 x) :
    ∃ n : ℕ, 0 < n ∧ ∀ x, 0 < ∑ i ∈ Finset.range n, G ((i : ℝ) / n) x := by
  have cc : IsCompact (Icc (0:ℝ) 1 ×ˢ (univ : Set X)) := isCompact_Icc.prod isCompact_univ
  obtain ⟨δ, hδ, hG⟩ := Metric.uniformContinuousOn_iff.mp
    (cc.uniformContinuousOn_of_continuous hc.continuousOn) (a / 2) (half_pos ha)
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
  let n := m + 1
  have hn : 0 < (n : ℝ) := by positivity
  have mesh : 1 / (n : ℝ) < δ := by simpa [n] using hm
  let t := fun i : ℕ => (i : ℝ) / n
  have tend : t n = 1 := div_self hn.ne'
  have tzero : t 0 = 0 := by simp [t]
  refine ⟨n, Nat.succ_pos m, ?_⟩
  intro x
  have lo (i : ℕ) : 0 ≤ t i := by unfold t; positivity
  have up {i : ℕ} (hi : i ≤ n) : t i ≤ 1 :=
    (div_le_one hn).mpr (by exact_mod_cast hi)
  have width (i : ℕ) : t (i+1) - t i = 1 / (n : ℝ) := by simp [t, ← sub_div]
  have piece (i : ℕ) (hi : i ∈ Finset.range n) :
      (n : ℝ) * (F (t (i+1)) x - F (t i) x) ≤ G (t i) x + a/2 := by
    have hi' : i+1 ≤ n := Finset.mem_range.mp hi
    have pos : t i < t (i+1) := sub_pos.mp ((width i).symm ▸ one_div_pos.mpr hn)
    have cont : Continuous (fun r => F r x) := continuous_iff_continuousAt.mpr fun r => (hd r x).continuousAt
    obtain ⟨s, hs, eq⟩ := exists_hasDerivAt_eq_slope (fun r => F r x) (fun r => G r x) pos
      cont.continuousOn (fun r _ => hd r x)
    have d : dist (s,x) (t i,x) < δ := by
      rw [dist_prod_same_right, Real.dist_eq, abs_of_pos (sub_pos.mpr hs.1)]
      exact (sub_lt_sub_right hs.2 _).trans ((width i).trans_lt mesh)
    have D := hG (s,x) ⟨⟨(lo i).trans hs.1.le, hs.2.le.trans (up hi')⟩, mem_univ x⟩
      (t i,x) ⟨⟨lo i, pos.le.trans (up hi')⟩, mem_univ x⟩ d
    change dist (G s x) (G (t i) x) < a/2 at D
    rw [Real.dist_eq, abs_lt] at D
    rw [width, one_div, div_inv_eq_mul] at eq
    linarith only [D.2, eq]
  have z := Finset.sum_le_sum piece
  rw [← Finset.mul_sum, Finset.sum_range_sub (fun i => F (t i) x), tend, tzero,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at z
  change 0 < ∑ i ∈ Finset.range n, G (t i) x
  linarith only [z, mul_le_mul_of_nonneg_left (h x) hn.le, mul_pos hn ha]

theorem shifted_increment {X : Type*} [TopologicalSpace X] (Ψ : Flow ℝ X)
    (d : X → X → ℝ) (t : ℝ) (x : X) {v : ℝ}
    (ha : ∀ᶠ p : X × X in 𝓝 (x, Ψ t x), d x p.2 = d x p.1 + d p.1 p.2)
    (hd : HasDerivAt (fun r => d x (Ψ r x)) v t) :
    HasDerivAt (fun s => d x (Ψ s x) + d (Ψ s x) (Ψ t (Ψ s x))) v 0 := by
  have A : HasDerivAt (fun s : ℝ => d x (Ψ (t+s) x)) v 0 := by
    simpa only [mul_one, Function.comp_def] using
      hd.comp_of_eq 0 ((hasDerivAt_id' (0:ℝ)).const_add t) (add_zero t).symm
  have B : Continuous (fun s : ℝ => (Ψ s x, Ψ (t+s) x)) :=
    (Ψ.continuous continuous_id continuous_const).prodMk
      (Ψ.continuous (continuous_const.add continuous_id) continuous_const)
  have C : Tendsto (fun s : ℝ => (Ψ s x, Ψ (t+s) x)) (𝓝 0) (𝓝 (x, Ψ t x)) := by
    simpa only [ContinuousAt, Ψ.map_zero, id_eq, add_zero] using B.continuousAt (x := 0)
  apply A.congr_of_eventuallyEq
  filter_upwards [C.eventually ha] with s hs
  simpa only [Ψ.map_add] using hs.symm

/-- A positive phase increment produces a finite smooth correction with
strictly positive derivative along all orbits of the approximating flow. -/
theorem positive_correction [CompactSpace M] (Ψ : Flow ℝ M)
    (hΨ : ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓡 n)) (𝓡 n) 1 (fun p : ℝ × M => Ψ p.1 p.2))
    (d : M → M → ℝ)
    (u : ContMDiff ((𝓡 n).prod (𝓡 n)) 𝓘(ℝ, ℝ) 1 (fun p : M × M => d p.1 p.2))
    (add : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, ∀ᶠ p : M × M in 𝓝 (x, Ψ t x),
        d x p.2 = d x p.1 + d p.1 p.2)
    {a : ℝ} (ha : 0 < a) (lift : ∀ x, a ≤ d x (Ψ 1 x) - d x x) :
    ∃ f : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) 1 f ∧
      ∀ x, ∃ v : ℝ, 0 < v ∧ HasDerivAt (fun s => d x (Ψ s x) + f (Ψ s x)) v 0 := by
  let F := fun t x => d x (Ψ t x)
  let G := fun t x => deriv (fun r => F r x) t
  have U : ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓡 n)) 𝓘(ℝ, ℝ) 1 (fun p : ℝ × M => F p.1 p.2) :=
    u.comp (contMDiff_snd.prodMk hΨ)
  have L : ∀ x, a ≤ F 1 x - F 0 x := by simpa [F, Ψ.map_zero] using lift
  obtain ⟨m,hm,hs⟩ := positive_mesh F G (time_deriv_continuous U) (has_time_deriv U) ha L
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  let t := fun i : ℕ => (i:ℝ) / m
  let f := fun x => (∑ i ∈ Finset.range m, F (t i) x) / (m : ℝ)
  refine ⟨f, ?_, ?_⟩
  · have D : ContDiff ℝ 1 (fun y : ℝ => y / (m:ℝ)) := contDiff_id.div_const _
    exact D.contMDiff.comp (ContMDiff.sum (f := fun (i:ℕ) x => F (t i) x) (t := Finset.range m) fun i _ =>
      U.comp (contMDiff_const.prodMk contMDiff_id))
  intro x
  refine ⟨(∑ i ∈ Finset.range m, G (t i) x) / m, div_pos (hs x) hm', ?_⟩
  have Q (i : ℕ) (hi : i ∈ Finset.range m) :
      HasDerivAt (fun s => d x (Ψ s x) + F (t i) (Ψ s x)) (G (t i) x) 0 := by
    have I : t i ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (Nat.cast_nonneg i) hm'.le,
      (div_le_one hm').mpr (by exact_mod_cast (Finset.mem_range.mp hi).le)⟩
    exact shifted_increment Ψ d (t i) x (add _ I x) (has_time_deriv U (t i) x)
  have A := (HasDerivAt.fun_sum Q).div_const (m : ℝ)
  apply A.congr_of_eventuallyEq
  apply Filter.Eventually.of_forall
  intro r
  dsimp only [f]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp

/-- If a phase class always has a critical point, a uniformly advancing
continuous flow cannot be uniformly approximated on the unit time interval. -/
theorem phase_separation [CompactSpace M] (Φ : Flow ℝ M) (d : M → M → ℝ)
    (u : ContMDiff ((𝓡 n).prod (𝓡 n)) 𝓘(ℝ, ℝ) 1 (fun p : M × M => d p.1 p.2))
    (crit : ∀ f : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) 1 f → ∃ x : M,
      ∀ γ : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) 1 γ → γ 0 = x →
        HasDerivAt (fun s => d x (γ s) + f (γ s)) 0 0)
    {ρ : ℝ} (hr : 0 < ρ)
    (loc : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x y, dist (Φ t x) y < ρ →
      ∀ᶠ p : M × M in 𝓝 (x, y), d x p.2 = d x p.1 + d p.1 p.2)
    {b : ℝ} (hb : 0 < b) (adv : ∀ x, b ≤ d x (Φ 1 x) - d x x) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ Ψ : Flow ℝ M,
      ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓡 n)) (𝓡 n) 1 (fun p : ℝ × M => Ψ p.1 p.2) →
        ∃ t ∈ Icc (0 : ℝ) 1, ∃ x : M, ε ≤ dist (Φ t x) (Ψ t x) := by
  obtain ⟨δ, hδ, w⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous u.continuous) (b/2) (half_pos hb)
  refine ⟨min ρ δ, lt_min hr hδ, ?_⟩
  intro Ψ hΨ
  by_contra! h
  have a (x) : b / 2 ≤ d x (Ψ 1 x) - d x x := by
    have q : dist (x, Φ 1 x) (x, Ψ 1 x) < δ := by
      rw [dist_prod_same_left]
      exact (h 1 (right_mem_Icc.mpr zero_le_one) x).trans_le (min_le_right _ _)
    have r : dist (d x (Φ 1 x)) (d x (Ψ 1 x)) < b / 2 := w q
    rw [Real.dist_eq, abs_lt] at r
    linarith only [adv x, r.2]
  have L (t) (ht : t ∈ Icc (0:ℝ) 1) (x) := loc t ht x (Ψ t x)
    ((h t ht x).trans_le (min_le_left _ _))
  obtain ⟨f, hf, v⟩ := positive_correction Ψ hΨ d u L (half_pos hb) a
  obtain ⟨x, hx⟩ := crit f hf
  have C : ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) 1 (fun t => Ψ t x) :=
    hΨ.comp (contMDiff_id.prodMk contMDiff_const)
  have z := hx _ C (by simp [Ψ.map_zero])
  obtain ⟨r, hr, D⟩ := v x
  exact hr.ne (z.unique D)

/-- A smooth finite averaging system of any prescribed radius. -/
theorem local_weights [CompactSpace M] {r : ℝ} (hr : 0 < r) :
    ∃ S : Finset M, ∃ w : (↥S) → M → ℝ,
      (∀ i, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) 1 (w i)) ∧
      (∀ i x, 0 ≤ w i x) ∧ (∀ x, ∑ i, w i x = 1) ∧
      ∀ i x, w i x ≠ 0 → dist x i.val < r := by
  classical
  let U := fun c : M => Metric.ball c r
  have cov : (univ : Set M) ⊆ ⋃ c, U c :=
    fun x _ => mem_iUnion.mpr ⟨x, Metric.mem_ball_self hr⟩
  obtain ⟨S, hs⟩ := isCompact_univ.elim_finite_subcover U (fun _ => Metric.isOpen_ball) cov
  have sub : (univ : Set M) ⊆ ⋃ c : ↥S, U c.val := by
    intro x hx
    obtain ⟨c, hc⟩ := mem_iUnion.mp (hs hx)
    obtain ⟨v, hv⟩ := mem_iUnion.mp hc
    exact mem_iUnion.mpr ⟨⟨c,v⟩,hv⟩
  obtain ⟨w, hw⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓡 n) isClosed_univ
    (fun c : ↥S => U c.val) (fun _ => Metric.isOpen_ball) sub
  refine ⟨S, fun i x => w i x, fun i => (w i).contMDiff.of_le (by simp), w.nonneg, ?_, ?_⟩
  · intro x
    simpa only [finsum_eq_sum_of_fintype] using w.sum_eq_one (mem_univ x)
  · intro i x hx
    exact hw i (subset_tsupport _ hx)

/-- Smooth a short additive increment by two finite partitions.
On short pairs the change is exactly a difference of vertex potentials. -/
theorem smooth_increment [CompactSpace M] (D : M → M → ℝ)
    (zero : ∀ x, D x x = 0)
    (ad : ∀ x y z, |D x y| ≤ 40 → |D y z| ≤ 40 → D x z = D x y + D y z)
    {β : ℝ} (hβ : β ≤ 1) {r : ℝ} (hr : 0 < r) (small : ∀ x y, dist x y < r → |D x y| ≤ β) :
    ∃ (d : M → M → ℝ) (g : M → ℝ),
      ContMDiff ((𝓡 n).prod (𝓡 n)) 𝓘(ℝ, ℝ) 1 (fun p : M × M => d p.1 p.2) ∧
      (∀ x, |g x| ≤ β) ∧
      ∀ x y, |D x y| ≤ 20 → d x y = D x y + g y - g x := by
  classical
  obtain ⟨S,w,sm,pos,tot,supp⟩ := local_weights (M := M) (n := n) hr
  let g := fun x => ∑ i, w i x * D x i.val
  let d := fun x y => ∑ i, w i x * ∑ j, w j y * D i.val j.val
  refine ⟨d,g,?_,?_,?_⟩
  · have mul (f g : M × M → ℝ)
        (hf : ContMDiff ((𝓡 n).prod (𝓡 n)) 𝓘(ℝ,ℝ) 1 f)
        (hg : ContMDiff ((𝓡 n).prod (𝓡 n)) 𝓘(ℝ,ℝ) 1 g) :
        ContMDiff ((𝓡 n).prod (𝓡 n)) 𝓘(ℝ,ℝ) 1 (fun p => f p * g p) :=
      (contDiff_mul (𝕜 := ℝ) (𝔸 := ℝ)).contMDiff.comp (hf.prodMk_space hg)
    apply ContMDiff.sum
    intro i _
    apply mul _ _ ((sm i).comp contMDiff_fst)
    apply ContMDiff.sum
    intro j _
    exact mul _ _ ((sm j).comp contMDiff_snd) contMDiff_const
  · intro x
    refine (Finset.abs_sum_le_sum_abs (fun i => w i x * D x i.val) Finset.univ).trans ?_
    apply le_trans _ (show ∑ i, w i x * β ≤ β by rw [← Finset.sum_mul, tot, one_mul])
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases h : w i x = 0
    · simp [h]
    rw [abs_mul, abs_of_nonneg (pos i x)]
    exact mul_le_mul_of_nonneg_left (small x i.val (supp i x h)) (pos i x)
  intro x y hxy
  have row (i : ↥S) : w i x * ∑ j, w j y * D i.val j.val =
      w i x * ((D x y + g y) - D x i.val) := by
    by_cases h : w i x = 0
    · simp [h]
    have A := small x i.val (supp i x h)
    have B := small i.val x (by rw [dist_comm]; exact supp i x h)
    have Z := ad x i.val x (by linarith) (by linarith)
    rw [zero] at Z
    have E := ad i.val x y (by linarith) (by linarith)
    have H : |D i.val y| ≤ 40 := by
      rw [E]
      exact (abs_add_le _ _).trans (by linarith)
    have R : ∑ j, w j y * D i.val j.val = ∑ j, w j y * (D i.val y + D y j.val) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases v : w j y = 0
      · simp [v]
      rw [ad _ _ _ H ((small _ _ (supp j y v)).trans (by linarith))]
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, tot y, one_mul] at R
    change _ = D i.val y + g y at R
    rw [R, E]
    congr 1
    linarith only [Z]
  unfold d
  simp_rw [row]
  rw [show (∑ i, w i x * (D x y + g y - D x i.val)) =
    ∑ i, (w i x * (D x y + g y) - w i x * D x i.val) by simp_rw [mul_sub]]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, tot, one_mul]

theorem near_orbit_add {X : Type*} [MetricSpace X] (D d : X → X → ℝ) (g : X → ℝ)
    (ad : ∀ x y z, |D x y| ≤ 40 → |D y z| ≤ 40 → D x z = D x y + D y z)
    {r : ℝ} (small : ∀ x y, dist x y < r → |D x y| ≤ 1)
    (eq : ∀ x y, |D x y| ≤ 20 → d x y = D x y + g y - g x)
    {x a y : X} (ha : |D x a| ≤ 4) (hy : dist a y < r) :
    ∀ᶠ p : X × X in 𝓝 (x, y), d x p.2 = d x p.1 + d p.1 p.2 := by
  have hr := lt_of_le_of_lt dist_nonneg hy
  have ay : |D x y| ≤ 5 := by
    rw [ad x a y (by linarith) (by linarith [small _ _ hy])]
    exact (abs_add_le _ _).trans (by linarith [small _ _ hy])
  filter_upwards [Metric.ball_mem_nhds (x,y) hr] with p hp
  have z := max_lt_iff.mp (show max (dist p.1 x) (dist p.2 y) < r by
    rw [← Prod.dist_eq (x := p) (y := (x,y))]
    exact hp)
  have A := small _ _ z.1
  have B := small x p.1 (by rw [dist_comm]; exact z.1)
  have C := small y p.2 (by rw [dist_comm]; exact z.2)
  have E : |D x p.2| ≤ 6 := by
    rw [ad x y p.2 (by linarith) (by linarith)]
    exact (abs_add_le _ _).trans (by linarith)
  have F : |D p.1 p.2| ≤ 7 := by
    rw [ad p.1 x p.2 (by linarith) (by linarith)]
    exact (abs_add_le _ _).trans (by linarith)
  rw [eq x p.2 (by linarith), eq x p.1 (by linarith), eq p.1 p.2 (by linarith),
    ad x p.1 p.2 (by linarith) (by linarith)]
  ring

/-- Every locally smooth representative has a critical point, tested by smooth curves.
The phase is represented by short real increments D x y. -/
def ForcedCritical (n : ℕ) {X : Type*} [MetricSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] (D : X → X → ℝ) : Prop :=
  ∀ u : X → ℝ, (∀ x, ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) 1 (fun y => D x y + u y) x) →
    ∃ x : X, ∀ γ : ℝ → X, ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) 1 γ → γ 0 = x →
      HasDerivAt (fun s => D x (γ s) + u (γ s)) 0 0

omit [IsManifold (𝓡 n) ∞ M] in
theorem change_phase {D d : M → M → ℝ} (g : M → ℝ)
    {r : ℝ} (hr : 0 < r) (small : ∀ x y, dist x y < r → |D x y| ≤ 1)
    (eq : ∀ x y, |D x y| ≤ 20 → d x y = D x y + g y - g x)
    (sm : ContMDiff ((𝓡 n).prod (𝓡 n)) 𝓘(ℝ, ℝ) 1 (fun p : M × M => d p.1 p.2))
    (crit : ForcedCritical n D)
    (f : M → ℝ) (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) 1 f) :
    ∃ x : M, ∀ γ : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) 1 γ → γ 0 = x →
      HasDerivAt (fun s => d x (γ s) + f (γ s)) 0 0 := by
  let u := fun y => g y + f y
  have A (x : M) : ∀ᶠ y in 𝓝 x, D x y + u y = d x y + f y + g x := by
    filter_upwards [Metric.ball_mem_nhds x hr] with y hy
    have e := small x y (by rw [dist_comm]; exact hy)
    rw [eq x y (by linarith)]
    unfold u
    ring
  have h (x : M) : ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) 1 (fun y => D x y + u y) x := by
    have v : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) 1 (fun y => d x y) :=
      sm.comp (contMDiff_const.prodMk contMDiff_id)
    have a : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) 1 (fun y => d x y + f y + g x) :=
      (v.add hf).add contMDiff_const
    exact (a x).congr_of_eventuallyEq (A x)
  obtain ⟨x, hx⟩ := crit u h
  refine ⟨x, ?_⟩
  intro γ hγ hg
  have l : Tendsto γ (𝓝 0) (𝓝 x) := hg ▸ hγ.continuous.continuousAt (x := 0)
  apply ((hx γ hγ hg).sub_const (g x)).congr_of_eventuallyEq
  filter_upwards [l.eventually (A x)] with s hs
  exact (eq_sub_iff_add_eq.mpr hs.symm)

/-- The phase need only be locally additive and small at small distances.
All smoothing and approximation estimates are internal to the proof. -/
theorem separation_of_motion [CompactSpace M] (Φ : Flow ℝ M) (D : M → M → ℝ)
    (zero : ∀ x, D x x = 0)
    (ad : ∀ x y z, |D x y| ≤ 40 → |D y z| ≤ 40 → D x z = D x y + D y z)
    {r : ℝ} (hr : 0 < r) (small : ∀ x y, dist x y < r → |D x y| ≤ 1)
    (act : ∀ t ∈ Icc (0:ℝ) 1, ∀ x, D x (Φ t x) = 4 * t)
    (crit : ForcedCritical n D) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ Ψ : Flow ℝ M,
      ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓡 n)) (𝓡 n) 1 (fun p : ℝ × M => Ψ p.1 p.2) →
        ∃ t ∈ Icc (0 : ℝ) 1, ∃ x : M, ε ≤ dist (Φ t x) (Ψ t x) := by
  obtain ⟨d,g,sm,b,eq⟩ := smooth_increment (n := n) D zero ad (le_refl (1:ℝ)) hr small
  refine phase_separation Φ d sm (change_phase g hr small eq sm crit) hr ?_ (by norm_num : (0:ℝ) < 2) ?_
  · intro t ht x y hy
    apply near_orbit_add D d g ad small eq _ hy
    rw [act _ ht, abs_of_nonneg (mul_nonneg (by norm_num) ht.1)]
    linarith only [ht.2]
  intro x
  have e : D x (Φ 1 x) = 4 := by simpa using act 1 (right_mem_Icc.mpr zero_le_one) x
  rw [eq x _ (by rw [e]; norm_num), eq x x (by rw [zero]; norm_num), zero, e]
  linarith only [(abs_le.mp (b x)).2, (abs_le.mp (b (Φ 1 x))).1]

local instance period_pos : Fact (0 < (200 : ℝ)) := ⟨by norm_num⟩

/-- Use a circle of length 200, so advancing four units covers 1/50 of a turn. -/
abbrev Circle200 := AddCircle (200 : ℝ)

/-- Principal representative with the cut opposite zero. -/
def liftShort (x : Circle200) : ℝ :=
  (AddCircle.equivIco (200:ℝ) (-100) x).val

def turn {X : Type*} (p : X → Circle200) (x y : X) := liftShort (p y - p x)

theorem coe_liftShort (x : Circle200) : (liftShort x : Circle200) = x :=
  AddCircle.coe_equivIco

theorem liftShort_norm (x : Circle200) : |liftShort x| = ‖x‖ := by
  have b : liftShort x ∈ Ico (-100:ℝ) (-100+200) :=
    (AddCircle.equivIco (200:ℝ) (-100) x).property
  have a : |liftShort x| ≤ |(200:ℝ)| / 2 := by
    norm_num
    exact abs_le.mpr ⟨b.1, by linarith [b.2]⟩
  exact ((AddCircle.norm_coe_eq_abs_iff 200 (by norm_num)).mpr a).symm.trans
    (congrArg (fun z : Circle200 => ‖z‖) (coe_liftShort x))

theorem liftShort_coe {t : ℝ} (ht : |t| ≤ 80) : liftShort (t : Circle200) = t := by
  have a : t ∈ Ico (-100:ℝ) (-100+200) := by
    obtain ⟨l,h⟩ := abs_le.mp ht
    exact ⟨by linarith, by linarith⟩
  exact AddCircle.equivIco_coe_of_mem a

theorem turn_add {X : Type*} (p : X → Circle200) (x y z : X)
    (A : |turn p x y| ≤ 40) (B : |turn p y z| ≤ 40) :
    turn p x z = turn p x y + turn p y z := by
  have h : |turn p x y + turn p y z| ≤ 80 := (abs_add_le _ _).trans (by linarith)
  have k : ((turn p x y + turn p y z : ℝ) : Circle200) = p z - p x := by
    rw [AddCircle.coe_add, turn, turn, coe_liftShort, coe_liftShort]
    exact sub_add_sub_cancel' _ _ _
  exact (congrArg liftShort k.symm).trans (liftShort_coe h)

/-- A continuously advancing circle class with unavoidable critical points
obstructs approximation in the exact metric and regularity of MO 239470. -/
theorem circle_separation [CompactSpace M] (Φ : Flow ℝ M)
    (p : M → Circle200) (hp : Continuous p)
    (move : ∀ t ∈ Icc (0:ℝ) 1, ∀ x, p (Φ t x) = ((4 * t : ℝ) : Circle200) + p x)
    (crit : ForcedCritical n (turn p)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ Ψ : Flow ℝ M,
      ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓡 n)) (𝓡 n) 1 (fun p : ℝ × M => Ψ p.1 p.2) →
        ∃ t ∈ Icc (0 : ℝ) 1, ∃ x : M, ε ≤ dist (Φ t x) (Ψ t x) := by
  obtain ⟨r,hr,H⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hp) 1 zero_lt_one
  refine separation_of_motion Φ (turn p) ?_ (turn_add p) hr ?_ ?_ crit
  · intro x
    apply abs_eq_zero.mp
    rw [turn, liftShort_norm, sub_self, norm_zero]
  · intro x y h
    rw [turn, liftShort_norm, ← dist_eq_norm, dist_comm]
    exact (H h).le
  · intro t ht x
    rw [turn, move t ht x, add_sub_cancel_right]
    apply liftShort_coe
    rw [abs_of_nonneg (mul_nonneg (by norm_num) ht.1)]
    linarith only [ht.2]

/-- A sufficient topological input for refuting the full universal statement. -/
theorem refutes_approximation [CompactSpace M] (Φ : Flow ℝ M)
    (p : M → Circle200) (hp : Continuous p)
    (move : ∀ t ∈ Icc (0:ℝ) 1, ∀ x, p (Φ t x) = ((4 * t : ℝ) : Circle200) + p x)
    (crit : ForcedCritical n (turn p)) :
    ¬ (∀ (n : ℕ) (M : Type u) [MetricSpace M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (Φ : Flow ℝ M) (ε : ℝ), 0 < ε →
    ∃ Ψ : Flow ℝ M,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) 1
        (fun p : ℝ × M => Ψ p.1 p.2) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x : M, dist (Φ t x) (Ψ t x) < ε) := by
  intro h
  obtain ⟨ε, he, sep⟩ := circle_separation Φ p hp move crit
  obtain ⟨Ψ, hΨ, close⟩ := h n M Φ ε he
  obtain ⟨t, ht, x, hx⟩ := sep Ψ hΨ
  exact (not_lt_of_ge hx) (close t ht x)

/-- A continuous involution of the section. -/
structure Involution (X : Type*) [TopologicalSpace X] where
  flip : X → X
  cont : Continuous flip
  inv : Function.Involutive flip

namespace Involution

variable {X : Type u} [TopologicalSpace X] (J : Involution X)

def half : Circle200 := ((100 : ℝ) : Circle200)

def twist (v : X × Circle200) : X × Circle200 :=
  (J.flip v.1, v.2 + half)

theorem continuous_twist : Continuous J.twist :=
  (J.cont.comp continuous_fst).prodMk (continuous_snd.add continuous_const)

theorem half_add : half + half = 0 := by
  unfold half
  rw [← AddCircle.coe_add, show (100:ℝ) + 100 = 200 by norm_num, AddCircle.coe_period]

theorem twice (v : X × Circle200) : J.twist (J.twist v) = v := by
  simp [twist, J.inv _, add_assoc, half_add]

/-- Identify the two points in each orbit of the half-turn with a flip. -/
def pairs : Setoid (X × Circle200) := by
  refine ⟨fun a b => a = b ∨ J.twist a = b, fun a => Or.inl rfl, ?_, ?_⟩
  · intro a b h
    rcases h with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (J.twice a)
  · intro a b c h k
    rcases h with rfl | rfl
    · exact k
    rcases k with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl (J.twice a).symm

/-- The mapping torus of a continuous involution. -/
abbrev Torus := Quotient J.pairs

def proj : X × Circle200 → J.Torus := Quotient.mk J.pairs

theorem proj_eq (u v : X × Circle200) :
    J.proj u = J.proj v ↔ u = v ∨ J.twist u = v :=
  Quotient.eq

theorem onto : Function.Surjective J.proj := Quotient.mk_surjective

theorem quotient : Topology.IsQuotientMap J.proj :=
  isQuotientMap_quotient_mk' (s := J.pairs)

theorem open_projection : IsOpenQuotientMap J.proj := by
  refine ⟨J.onto, J.quotient.continuous, ?_⟩
  intro s hs
  apply J.quotient.isOpen_preimage.mp
  have E : J.proj ⁻¹' (J.proj '' s) = s ∪ J.twist ⁻¹' s := by
    ext x
    change (∃ y ∈ s, J.proj y = J.proj x) ↔ x ∈ s ∨ J.twist x ∈ s
    constructor
    · rintro ⟨y, hy, e⟩
      rcases (J.proj_eq x y).mp e.symm with rfl | rfl
      · exact Or.inl hy
      · exact Or.inr hy
    · rintro (a|a)
      · exact ⟨x,a,rfl⟩
      · exact ⟨_,a,((J.proj_eq x _).mpr (Or.inr rfl)).symm⟩
  rw [E]
  exact hs.union (hs.preimage J.continuous_twist)

theorem hausdorff [T2Space X] : T2Space J.Torus := by
  rw [t2Space_iff_of_isOpenQuotientMap J.open_projection]
  simp_rw [proj_eq]
  exact (isClosed_eq continuous_fst continuous_snd).union
    (isClosed_eq (J.continuous_twist.comp continuous_fst) continuous_snd)

theorem metrizable [T2Space X] [CompactSpace X] [SecondCountableTopology X] :
    TopologicalSpace.MetrizableSpace J.Torus := by
  let _ : Fact (0 < (200:ℝ)) := period_pos
  let _ : T2Space J.Torus := J.hausdorff
  let _ : SecondCountableTopology J.Torus :=
    TopologicalSpace.Quotient.secondCountableTopology (S := J.pairs) J.open_projection.isOpenMap
  exact TopologicalSpace.metrizableSpace_of_t3_secondCountable _

def advance (t : ℝ) : J.Torus → J.Torus := by
  refine Quotient.lift (fun a : X × Circle200 =>
    J.proj (a.1, ((2 * t : ℝ) : Circle200) + a.2)) ?_
  intro a b h
  change a = b ∨ J.twist a = b at h
  rcases h with rfl | rfl
  · rfl
  apply (J.proj_eq _ _).mpr
  right
  simp only [twist, add_assoc]

def phase : J.Torus → Circle200 := by
  refine Quotient.lift (fun a : X × Circle200 => a.2 + a.2) ?_
  intro a b h
  change a = b ∨ J.twist a = b at h
  rcases h with rfl | rfl
  · rfl
  change a.2 + a.2 = (a.2 + half) + (a.2 + half)
  rw [add_add_add_comm, half_add, add_zero]

@[simp] theorem advance_proj (t : ℝ) (a : X × Circle200) :
    J.advance t (J.proj a) = J.proj (a.1, ((2 * t : ℝ) : Circle200) + a.2) := rfl

@[simp] theorem phase_proj (a : X × Circle200) :
    J.phase (J.proj a) = a.2 + a.2 := rfl

theorem phase_continuous : Continuous J.phase :=
  J.quotient.continuous_iff.mpr (continuous_snd.add continuous_snd)

theorem continuous_advance : Continuous (Function.uncurry J.advance) := by
  apply ((IsOpenQuotientMap.id (X := ℝ)).prodMap J.open_projection).isQuotientMap.continuous_iff.mpr
  change Continuous (fun a : ℝ × X × Circle200 =>
    J.proj (a.2.1, ((2 * a.1 : ℝ) : Circle200) + a.2.2))
  have c : Continuous (fun t : ℝ => (t : Circle200)) := AddCircle.continuous_mk' 200
  exact J.quotient.continuous.comp
    ((continuous_fst.comp continuous_snd).prodMk
      ((c.comp (continuous_const.mul continuous_fst)).add (continuous_snd.comp continuous_snd)))

/-- Translation in the second coordinate descends to a jointly continuous flow. -/
def flow : Flow ℝ J.Torus := by
  refine ⟨J.advance, J.continuous_advance, ?_, ?_⟩
  · intro t s x
    obtain ⟨v,rfl⟩ := J.onto x
    simp only [advance_proj, mul_add, AddCircle.coe_add, add_assoc]
  · intro x
    obtain ⟨v,rfl⟩ := J.onto x
    simp only [advance_proj, mul_zero, AddCircle.coe_zero, zero_add]

theorem phase_translate (t : ℝ) (x : J.Torus) :
    J.phase (J.flow t x) = ((4 * t : ℝ) : Circle200) + J.phase x := by
  obtain ⟨a,rfl⟩ := J.onto x
  change J.phase (J.advance t (J.proj a)) = _
  rw [advance_proj, phase_proj, phase_proj]
  change ((2 * t : ℝ) : Circle200) + a.2 + (((2 * t : ℝ) : Circle200) + a.2) = _
  rw [add_add_add_comm, ← AddCircle.coe_add, show 2*t+2*t=4*t by ring]

theorem periodic (x : J.Torus) : J.flow 100 x = x := by
  obtain ⟨a,rfl⟩ := J.onto x
  change J.advance 100 (J.proj a) = _
  rw [advance_proj, show (2:ℝ) * 100 = 200 by norm_num, AddCircle.coe_period, zero_add]

theorem return_map (x : X) :
    J.flow 50 (J.proj (x,0)) = J.proj (J.flip x,0) := by
  change J.advance 50 (J.proj (x,0)) = _
  rw [advance_proj, show (2:ℝ) * 50 = 100 by norm_num]
  apply (J.proj_eq _ _).mpr
  right
  change (J.flip x, (half + 0) + half) = _
  rw [add_zero, half_add]

theorem obstruction [T2Space X] [CompactSpace X] [SecondCountableTopology X]
    (n : ℕ) [ChartedSpace (EuclideanSpace ℝ (Fin n)) J.Torus] [IsManifold (𝓡 n) ∞ J.Torus]
    (crit : let _ := @TopologicalSpace.metrizableSpaceMetric J.Torus _ J.metrizable
            ForcedCritical n (turn J.phase)) :
    ¬ (∀ (n : ℕ) (M : Type u) [MetricSpace M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (Φ : Flow ℝ M) (ε : ℝ), 0 < ε →
    ∃ Ψ : Flow ℝ M,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) 1
        (fun p : ℝ × M => Ψ p.1 p.2) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x : M, dist (Φ t x) (Ψ t x) < ε) := by
  let _ : Fact (0 < (200:ℝ)) := period_pos
  let _ := @TopologicalSpace.metrizableSpaceMetric J.Torus _ J.metrizable
  exact refutes_approximation J.flow J.phase J.phase_continuous
    (fun t _ x => J.phase_translate t x) crit

end Involution

/-! ## A single-time obstruction

Multiplication by the total increment makes its sign immaterial. A sum of
short increments develops an entire arc without differentiating the given
continuous phase. The corrected phase has a return. Compactness then removes
the arbitrarily small correction. -/
theorem nonzero_mesh {X : Type*} [MetricSpace X] [CompactSpace X]
    (F G : ℝ → X → ℝ) (hc : Continuous (fun p : ℝ × X => G p.1 p.2))
    (hd : ∀ t x, HasDerivAt (fun r => F r x) (G t x) t)
    (hcont : Continuous (fun x => F 1 x - F 0 x))
    (h : ∀ x, F 1 x ≠ F 0 x) :
    ∃ n : ℕ, 0 < n ∧ ∀ x, (∑ i ∈ Finset.range n, G ((i : ℝ) / n) x) ≠ 0 := by
  let b (x : X) := F 1 x - F 0 x
  obtain ⟨a,ha,H⟩ := isCompact_univ.exists_forall_le' (hcont.pow 2).continuousOn
    (a := (0:ℝ)) (fun x _ => sq_pos_of_ne_zero (sub_ne_zero.mpr (h x)))
  obtain ⟨k,hk,hg⟩ := positive_mesh (fun t x => F t x * b x) (fun t x => G t x * b x)
    (hc.mul (hcont.comp continuous_snd)) (fun t x => (hd t x).mul_const (b x)) ha
    (fun x => by rw [← sub_mul]; exact (H x (mem_univ x)).trans_eq (sq (b x)))
  refine ⟨k,hk,fun x => ?_⟩
  have L := hg x
  rw [← Finset.sum_mul] at L
  exact left_ne_zero_of_mul (ne_of_gt L)

/-- A real development of a flow with the local shift identity must have a return. -/
theorem mesh_return [CompactSpace M] (Ψ : Flow ℝ M)
    (hΨ : ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓡 n)) (𝓡 n) 1 (fun p : ℝ × M => Ψ p.1 p.2))
    (d : M → M → ℝ) (F : ℝ → M → ℝ)
    (U : ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓡 n)) 𝓘(ℝ, ℝ) 1 (fun p : ℝ × M => F p.1 p.2))
    (hshift : ∀ t ∈ Icc (0:ℝ) 1, ∀ x, ∀ᶠ s : ℝ in 𝓝 0,
       d x (Ψ s x) + F t (Ψ s x) = F (t+s) x)
    (crit : ∀ f : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) 1 f → ∃ x : M,
      ∀ γ : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) 1 γ → γ 0 = x →
        HasDerivAt (fun s => d x (γ s) + f (γ s)) 0 0) :
    ∃ x, F 1 x = F 0 x := by
  by_contra! h
  let G := fun t x => deriv (fun r => F r x) t
  have Fc (r : ℝ) : Continuous (F r) := U.continuous.comp (continuous_const.prodMk continuous_id)
  obtain ⟨m,hm,hs⟩ := nonzero_mesh F G (time_deriv_continuous U) (has_time_deriv U)
    ((Fc 1).sub (Fc 0)) h
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  let t := fun i : ℕ => (i:ℝ) / m
  let f := fun x => (∑ i ∈ Finset.range m, F (t i) x) / (m : ℝ)
  have hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) 1 f := by
    have D : ContDiff ℝ 1 (fun y : ℝ => y / (m:ℝ)) := contDiff_id.div_const _
    exact D.contMDiff.comp (ContMDiff.sum (f := fun (i:ℕ) x => F (t i) x) (t := Finset.range m) fun i _ =>
      U.comp (contMDiff_const.prodMk contMDiff_id))
  obtain ⟨x,hx⟩ := crit f hf
  have C : ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) 1 (fun t => Ψ t x) :=
    hΨ.comp (contMDiff_id.prodMk contMDiff_const)
  have z := hx _ C (by simp [Ψ.map_zero])
  have Q (i : ℕ) (hi : i ∈ Finset.range m) :
      HasDerivAt (fun s => d x (Ψ s x) + F (t i) (Ψ s x)) (G (t i) x) 0 := by
    have I : t i ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (Nat.cast_nonneg i) hm'.le,
      (div_le_one hm').mpr (by exact_mod_cast (Finset.mem_range.mp hi).le)⟩
    have A : HasDerivAt (fun s : ℝ => F (t i+s) x) (G (t i) x) 0 := by
      simpa only [mul_one, Function.comp_def] using
        (has_time_deriv U (t i) x).comp_of_eq 0 ((hasDerivAt_id' (0:ℝ)).const_add (t i)) (add_zero _).symm
    exact A.congr_of_eventuallyEq (hshift (t i) I x)
  have A := (HasDerivAt.fun_sum Q).div_const (m : ℝ)
  apply div_ne_zero (hs x) hm'.ne'
  apply HasDerivAt.unique _ z
  apply A.congr_of_eventuallyEq
  apply Filter.Eventually.of_forall
  intro r
  dsimp only [f]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp

theorem telescope_circle {A : Type*} (d : A → A → ℝ) (c : A → Circle200)
    (x : ℕ → A) (k : ℕ) (h : ∀ i < k, (d (x i) (x (i+1)) : Circle200) = c (x (i+1)) - c (x i)) :
    ((∑ i ∈ Finset.range k, d (x i) (x (i+1)) : ℝ) : Circle200) = c (x k) - c (x 0) := by
  induction k
  · simp
  rename_i k ih
  rw [Finset.sum_range_succ, AddCircle.coe_add, ih (fun i hi => h i (by omega)), h k (by omega)]
  exact sub_add_sub_cancel' _ _ _

theorem small_times {X : Type*} [MetricSpace X] [CompactSpace X]
    (Ψ : Flow ℝ X) {ρ : ℝ} (hr : 0 < ρ) :
    ∃ k : ℕ, 0 < (k:ℝ) ∧ ∀ t : ℝ, |t| ≤ 2 → ∀ x, dist x (Ψ (t/k) x) < ρ := by
  have cc : IsCompact (Icc (-1:ℝ) 1 ×ˢ (univ : Set X)) := isCompact_Icc.prod isCompact_univ
  obtain ⟨δ,hδ,H⟩ := Metric.uniformContinuousOn_iff.mp
    (cc.uniformContinuousOn_of_continuous (Ψ.continuous continuous_fst continuous_snd).continuousOn) ρ hr
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt (half_pos (lt_min hδ (by norm_num : (0:ℝ)<1)))
  have hk' : 0 < ((k+1:ℕ) : ℝ) := by positivity
  refine ⟨k+1,hk',fun t ht x => ?_⟩
  have q : |t / ((k+1:ℕ) : ℝ)| < min δ 1 := by
    rw [abs_div, abs_of_pos hk']
    refine (div_le_div_of_nonneg_right ht hk'.le).trans_lt ?_
    rw [Nat.cast_add, Nat.cast_one]
    rw [show 2 / ((k : ℝ) + 1) = 2 * (1 / ((k : ℝ)+1)) by ring]
    linarith
  obtain ⟨a,b⟩ := lt_min_iff.mp q
  have d : dist ((0:ℝ),x) (t / ((k+1:ℕ) : ℝ),x) < δ := by
    simpa [dist_prod_same_right, abs_div] using a
  simpa only [Ψ.map_zero, id_eq] using H (0,x) ⟨by constructor <;> norm_num,mem_univ x⟩
    (_,x) ⟨abs_le.mp b.le,mem_univ x⟩ d

/- Add the smooth increments over a common finite subdivision. -/
omit [IsManifold (𝓡 n) ∞ M] in
theorem smooth_development [CompactSpace M] (Ψ : Flow ℝ M)
    (hΨ : ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓡 n)) (𝓡 n) 1 (fun p : ℝ × M => Ψ p.1 p.2))
    (d : M → M → ℝ)
    (sm : ContMDiff ((𝓡 n).prod (𝓡 n)) 𝓘(ℝ, ℝ) 1 (fun p : M × M => d p.1 p.2))
    (c : M → Circle200) {ρ : ℝ} (hr : 0 < ρ)
    (loc : ∀ x y, dist x y < ρ → (d x y : Circle200) = c y - c x) :
    ∃ F : ℝ → M → ℝ,
      ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓡 n)) 𝓘(ℝ, ℝ) 1 (fun p : ℝ × M => F p.1 p.2) ∧
      ∀ t : ℝ, |t| ≤ 2 → ∀ x, (F t x : Circle200) = c (Ψ t x) - c x := by
  obtain ⟨k,hk,H⟩ := small_times Ψ hr
  let a (t : ℝ) (i : ℕ) := (i : ℝ) * (t / k)
  let f (i : ℕ) (p : ℝ × M) := Ψ (a p.1 i) p.2
  have L (i : ℕ) : ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓡 n)) (𝓡 n) 1 (f i) := by
    have D : ContDiff ℝ 1 (fun t : ℝ => a t i) := contDiff_const.mul (contDiff_id.div_const _)
    exact hΨ.comp ((D.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  refine ⟨fun t x => ∑ i ∈ Finset.range k, d (f i (t,x)) (f (i+1) (t,x)), ?_, ?_⟩
  · exact ContMDiff.sum (f := fun (i:ℕ) p => d (f i p) (f (i+1) p)) (t := Finset.range k)
      fun i _ => sm.comp ((L i).prodMk (L (i+1)))
  intro t ht x
  have A : f k (t,x) = Ψ t x := by
    dsimp [f,a]
    rw [mul_div_cancel₀ t hk.ne']
  have B : f 0 (t,x) = x := by simp [f,a,Ψ.map_zero]
  apply Eq.trans (telescope_circle d c (fun i => f i (t,x)) k ?_)
  · rw [A,B]
  intro i _
  apply loc
  have E : f (i+1) (t,x) = Ψ (t/k) (f i (t,x)) := by
    dsimp [f,a]
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm, Ψ.map_add]
  rw [E]
  exact H t ht _

/-- Nearby real lifts agreeing at the origin agree as germs. -/
theorem lift_germ {f g : ℝ → ℝ} (h : ContinuousAt f 0)
    (h' : ContinuousAt g 0) (h0 : f 0 = g 0)
    (eq : ∀ᶠ s : ℝ in 𝓝 0, (f s : Circle200) = (g s : Circle200)) :
    ∀ᶠ s : ℝ in 𝓝 0, f s = g s := by
  have A : ∀ᶠ s : ℝ in 𝓝 0, |f s - g s| < 80 :=
    (h.sub h').abs.eventually (gt_mem_nhds (by simp [h0]))
  filter_upwards [A,eq] with s hs e
  apply sub_eq_zero.mp
  rw [← liftShort_coe hs.le, AddCircle.coe_sub, e, sub_self, ← AddCircle.coe_zero (200:ℝ)]
  exact liftShort_coe (by norm_num)

theorem development_shift {X : Type*} [MetricSpace X] (Ψ : Flow ℝ X)
    (d : X → X → ℝ) (zero : ∀ x, d x x = 0)
    (sm : Continuous (fun p : X × X => d p.1 p.2))
    (c : X → Circle200) {ρ : ℝ} (hr : 0 < ρ)
    (loc : ∀ x y, dist x y < ρ → (d x y : Circle200) = c y - c x)
    (F : ℝ → X → ℝ) (hf : Continuous (fun p : ℝ × X => F p.1 p.2))
    (lift : ∀ t : ℝ, |t| ≤ 2 → ∀ x, (F t x : Circle200) = c (Ψ t x) - c x)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (x : X) :
    ∀ᶠ s : ℝ in 𝓝 0, d x (Ψ s x) + F t (Ψ s x) = F (t+s) x := by
  have C : Continuous (fun s : ℝ => Ψ s x) := Ψ.continuous continuous_id continuous_const
  apply lift_germ
  · exact ((sm.comp (continuous_const.prodMk C)).add
      (hf.comp (continuous_const.prodMk C))).continuousAt
  · exact (hf.comp ((continuous_const.add continuous_id).prodMk continuous_const)).continuousAt
  · simp [Ψ.map_zero,zero]
  have A : ∀ᶠ s : ℝ in 𝓝 0, dist x (Ψ s x) < ρ :=
    (continuous_const.dist C).continuousAt.eventually (gt_mem_nhds (by simpa [Ψ.map_zero]))
  filter_upwards [A, Metric.ball_mem_nhds (0:ℝ) zero_lt_one] with s hs h
  have B : |t| ≤ 1 := by rw [abs_of_nonneg ht.1]; exact ht.2
  have S : |s| < 1 := by simpa [Metric.mem_ball] using h
  have E : |t+s| ≤ 2 := (abs_add_le _ _).trans (by linarith)
  rw [AddCircle.coe_add,loc _ _ hs,lift t (B.trans (by norm_num)),lift _ E,Ψ.map_add]
  exact sub_add_sub_cancel' _ _ _

theorem corrected_return [CompactSpace M] (Ψ : Flow ℝ M)
    (hΨ : ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓡 n)) (𝓡 n) 1 (fun p : ℝ × M => Ψ p.1 p.2))
    (d : M → M → ℝ) (zero : ∀ x, d x x = 0)
    (sm : ContMDiff ((𝓡 n).prod (𝓡 n)) 𝓘(ℝ, ℝ) 1 (fun p : M × M => d p.1 p.2))
    (c : M → Circle200) {ρ : ℝ} (hr : 0 < ρ)
    (loc : ∀ x y, dist x y < ρ → (d x y : Circle200) = c y - c x)
    (crit : ∀ f : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) 1 f → ∃ x : M,
      ∀ γ : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) 1 γ → γ 0 = x →
        HasDerivAt (fun s => d x (γ s) + f (γ s)) 0 0) :
    ∃ x, c (Ψ 1 x) = c x := by
  obtain ⟨F,hf,L⟩ := smooth_development Ψ hΨ d sm c hr loc
  obtain ⟨x,hx⟩ := mesh_return Ψ hΨ d F hf
    (development_shift Ψ d zero sm.continuous c hr loc F hf.continuous L) crit
  refine ⟨x,sub_eq_zero.mp ?_⟩
  rw [← L 1 (by norm_num), hx, L 0 (by norm_num),Ψ.map_zero, id_eq,sub_self]

/-- Every jointly continuously differentiable flow returns to some phase at time one. -/
theorem phase_return [CompactSpace M] (p : M → Circle200) (hp : Continuous p)
    (crit : ForcedCritical n (turn p)) (Ψ : Flow ℝ M)
    (hΨ : ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓡 n)) (𝓡 n) 1 (fun p : ℝ × M => Ψ p.1 p.2)) :
    ∃ x, p (Ψ 1 x) = p x := by
  by_contra! h
  have dc : Continuous (fun x : M => dist (p (Ψ 1 x)) (p x)) :=
    (hp.comp (Ψ.continuous continuous_const continuous_id)).dist hp
  obtain ⟨δ,hδ,H⟩ := isCompact_univ.exists_forall_le' dc.continuousOn
    (a := (0:ℝ)) (fun x _ => dist_pos.mpr (h x))
  let β := min (δ/4) 1
  have hβ : 0 < β := lt_min (by positivity) zero_lt_one
  have b1 : β ≤ 1 := min_le_right _ _
  obtain ⟨ρ,hρ,P⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hp) β hβ
  have small (x y : M) (e : dist x y < ρ) : |turn p x y| ≤ β := by
    rw [turn,liftShort_norm,← dist_eq_norm,dist_comm]
    exact (P e).le
  have zero (x : M) : turn p x x = 0 := by
    apply abs_eq_zero.mp
    rw [turn,liftShort_norm,sub_self,norm_zero]
  obtain ⟨d,g,sm,B,E⟩ := smooth_increment (n := n) (turn p) zero (turn_add p) b1 hρ small
  have Z (x : M) : d x x = 0 := by rw [E _ _ (by rw [zero]; norm_num),zero,zero_add,sub_self]
  let c := fun x => p x + (g x : Circle200)
  have loc (x y : M) (e : dist x y < ρ) : (d x y : Circle200) = c y - c x := by
    rw [E x y ((small x y e).trans (by linarith)), AddCircle.coe_sub,AddCircle.coe_add,turn,coe_liftShort]
    dsimp [c]
    simp only [sub_eq_add_neg,neg_add_rev,add_assoc,add_left_comm,add_comm]
  obtain ⟨x,hx⟩ := corrected_return Ψ hΨ d Z sm c hρ loc
    (change_phase g hρ (fun x y e => (small x y e).trans b1) E sm crit)
  have r : p (Ψ 1 x) - p x = ((g x - g (Ψ 1 x) : ℝ) : Circle200) := by
    rw [AddCircle.coe_sub, sub_eq_sub_iff_add_eq_add]
    exact hx.trans (add_comm _ _)
  have bound : |g x - g (Ψ 1 x)| ≤ β+β :=
    (abs_sub _ _).trans (add_le_add (B x) (B _))
  have w := H x (mem_univ x)
  rw [dist_eq_norm,r,← liftShort_norm,liftShort_coe (bound.trans (by linarith))] at w
  linarith only [hδ, w, bound, show β ≤ δ/4 from min_le_left _ _]

/-- The same holds for any prescribed real time. -/
theorem phase_return_at [CompactSpace M] (p : M → Circle200) (hp : Continuous p)
    (crit : ForcedCritical n (turn p)) (Ψ : Flow ℝ M)
    (hΨ : ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓡 n)) (𝓡 n) 1 (fun p : ℝ × M => Ψ p.1 p.2))
    (T : ℝ) : ∃ x, p (Ψ T x) = p x := by
  let Φ : Flow ℝ M := ⟨fun t x => Ψ (T*t) x,
    Ψ.continuous (continuous_const.mul continuous_fst) continuous_snd,
    fun t s x => by rw [mul_add,Ψ.map_add],fun x => by simp [Ψ.map_zero]⟩
  have D : ContDiff ℝ 1 (fun t : ℝ => T*t) := contDiff_const.mul contDiff_id
  have H : ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓡 n)) (𝓡 n) 1 (fun p : ℝ × M => Φ p.1 p.2) :=
    hΨ.comp ((D.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  obtain ⟨x,hx⟩ := phase_return p hp crit Φ H
  change p (Ψ (T*1) x) = p x at hx
  exact ⟨x, by simpa only [mul_one] using hx⟩

/-- Continuous maps moving all phases are uniformly separated from all such time maps. -/
theorem away_from_time_maps [CompactSpace M] (p : M → Circle200) (hp : Continuous p)
    (crit : ForcedCritical n (turn p)) (A : M → M) (ha : Continuous A)
    (move : ∀ x, p (A x) ≠ p x) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ Ψ : Flow ℝ M,
      ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓡 n)) (𝓡 n) 1 (fun p : ℝ × M => Ψ p.1 p.2) →
        ∀ T : ℝ, ∃ x : M, ε ≤ dist (A x) (Ψ T x) := by
  have dc : Continuous (fun x : M => dist (p (A x)) (p x)) := (hp.comp ha).dist hp
  obtain ⟨δ,hδ,H⟩ := isCompact_univ.exists_forall_le' dc.continuousOn
    (a := (0:ℝ)) (fun x _ => dist_pos.mpr (move x))
  obtain ⟨ε,hε,P⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hp) δ hδ
  refine ⟨ε,hε,fun Ψ hΨ T => ?_⟩
  obtain ⟨x,hx⟩ := phase_return_at p hp crit Ψ hΨ T
  refine ⟨x,le_of_not_gt fun h => ?_⟩
  have E := P h
  rw [hx] at E
  exact (H x (mem_univ x)).not_gt E

namespace Involution
variable {X : Type u} [TopologicalSpace X] (J : Involution X)

/-- At half the return time the phase shifts by half the circumference. -/
theorem isolated_half_return [T2Space X] [CompactSpace X] [SecondCountableTopology X]
    (n : ℕ) [ChartedSpace (EuclideanSpace ℝ (Fin n)) J.Torus] [IsManifold (𝓡 n) ∞ J.Torus]
    (crit : let _ := @TopologicalSpace.metrizableSpaceMetric J.Torus _ J.metrizable
            ForcedCritical n (turn J.phase)) :
    let _ := @TopologicalSpace.metrizableSpaceMetric J.Torus _ J.metrizable
    ∃ ε : ℝ, 0 < ε ∧ ∀ Ψ : Flow ℝ J.Torus,
      ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓡 n)) (𝓡 n) 1 (fun p : ℝ × J.Torus => Ψ p.1 p.2) →
        ∀ T : ℝ, ∃ x, ε ≤ dist (J.flow 25 x) (Ψ T x) := by
  let _ := @TopologicalSpace.metrizableSpaceMetric J.Torus _ J.metrizable
  refine away_from_time_maps J.phase J.phase_continuous crit _
    (J.flow.continuous continuous_const continuous_id) ?_
  intro x h
  rw [phase_translate, show (4:ℝ) * 25 = 100 by norm_num] at h
  have e : ((100:ℝ) : Circle200) = 0 := add_right_cancel (h.trans (zero_add _).symm)
  have z := congrArg liftShort e
  rw [← AddCircle.coe_zero (200:ℝ), liftShort_coe (t := 0) (by norm_num)] at z
  have u : liftShort ((100:ℝ) : Circle200) = -100 := by
    have a : (-100:ℝ) ∈ Ico (-100:ℝ) (-100+200) := by constructor <;> norm_num
    rw [show (((100:ℝ)) : Circle200) = ((-100:ℝ) : Circle200) by
      exact (congrArg (fun z : ℝ => (z : Circle200)) (show (100:ℝ) = -100+200 by norm_num)).trans
        (by rw [AddCircle.coe_add,AddCircle.coe_period,add_zero])]
    exact AddCircle.equivIco_coe_of_mem a
  linarith only [z,u]

end Involution
/-! ## The remaining condition in terms of the differential -/

theorem singular_scalar {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (A : E →L[ℝ] ℝ) (h : ¬ Function.Surjective A) : A = 0 := by
  apply ContinuousLinearMap.ext
  intro x
  change A x = 0
  by_contra h0
  apply h
  intro r
  refine ⟨(r / A x) • x, ?_⟩
  rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ h0]

omit [IsManifold (𝓡 n) ∞ M] in
theorem singular_along {f : M → ℝ} {x : M} (hf : ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) 1 f x)
    (hs : ¬ Function.Surjective (mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f x))
    {γ : ℝ → M} (hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) 1 γ) (h0 : γ 0 = x) :
    HasDerivAt (fun s => f (γ s)) 0 0 := by
  subst x
  have A := hf.mdifferentiableAt one_ne_zero
  have B := hc.mdifferentiable one_ne_zero (0 : ℝ)
  have z : mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f (γ 0) = 0 :=
    singular_scalar (E := TangentSpace (𝓡 n) (γ 0)) (mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f (γ 0)) hs
  have h := mfderiv_comp 0 A B
  rw [mfderiv_eq_fderiv,z,ContinuousLinearMap.zero_comp] at h
  have d := (mdifferentiableAt_iff_differentiableAt.mp (A.comp 0 B)).hasFDerivAt
  have hh : fderiv ℝ (f ∘ γ) 0 = 0 := h
  rw [hh] at d
  exact d.hasDerivAt

theorem turn_continuousAt {X : Type*} [TopologicalSpace X] {p : X → Circle200}
    (hp : Continuous p) (x : X) : ContinuousAt (turn p x) x := by
  have h : turn p x x = 0 := by
    apply abs_eq_zero.mp
    rw [turn,liftShort_norm,sub_self,norm_zero]
  rw [ContinuousAt, h, tendsto_zero_iff_abs_tendsto_zero]
  have E : abs ∘ turn p x = fun y => ‖p y - p x‖ := funext fun _ => liftShort_norm _
  rw [E]
  simpa [ContinuousAt] using (hp.sub (continuous_const (y := p x))).norm.continuousAt (x := x)

theorem turn_shift {X : Type*} [TopologicalSpace X] {p : X → Circle200}
    (hp : Continuous p) {u : X → ℝ} (hu : Continuous u) (x : X) :
    ∀ᶠ y in 𝓝 x, turn (fun z => p z + (u z : Circle200)) x y =
      turn p x y + u y - u x := by
  have Z : turn p x x = 0 := by
    apply abs_eq_zero.mp
    rw [turn,liftShort_norm,sub_self,norm_zero]
  have A : ∀ᶠ y in 𝓝 x, |turn p x y + u y - u x| < 80 :=
    (((turn_continuousAt hp x).add hu.continuousAt).sub continuousAt_const).abs.eventually
      (gt_mem_nhds (by simp [Z]))
  filter_upwards [A] with y hy
  have E : ((turn p x y + u y - u x : ℝ) : Circle200) =
      p y + (u y : Circle200) - (p x + (u x : Circle200)) := by
    rw [AddCircle.coe_sub,AddCircle.coe_add,turn,coe_liftShort]
    simp only [sub_eq_add_neg,neg_add_rev,add_assoc,add_left_comm,add_comm]
  exact (congrArg liftShort E.symm).trans (liftShort_coe hy.le)

/-- No representative in the homotopy class has everywhere surjective differential.
The real coordinate at q x is the principal lift of q y - q x near x.
A homotopy on [0,1] may be extended constantly beyond both endpoints. -/
def NoSubmersion (n : ℕ) {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] (p : X → Circle200) : Prop :=
  ∀ q : X → Circle200, (∃ H : ℝ × X → Circle200, Continuous H ∧
      (∀ x, H (0,x) = p x) ∧ (∀ x, H (1,x) = q x)) →
    (∀ x, ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) 1 (turn q x) x) →
      ∃ x, ¬ Function.Surjective (mfderiv (𝓡 n) 𝓘(ℝ, ℝ) (turn q x) x)

omit [IsManifold (𝓡 n) ∞ M] in
theorem NoSubmersion.critical {p : M → Circle200} (h : NoSubmersion n p)
    (hp : Continuous p) : ForcedCritical n (turn p) := by
  intro u hu
  have U : Continuous u := by
    rw [continuous_iff_continuousAt]
    intro x
    have e := (hu x).continuousAt.sub (turn_continuousAt hp x)
    change ContinuousAt (fun y => turn p x y + u y - turn p x y) x at e
    simpa only [add_sub_cancel_left] using e
  let q (x : M) := p x + (u x : Circle200)
  have H : ∃ F : ℝ × M → Circle200, Continuous F ∧
      (∀ x, F (0,x) = p x) ∧ (∀ x, F (1,x) = q x) := by
    refine ⟨fun z => p z.2 + ((z.1 * u z.2 : ℝ) : Circle200), ?_, ?_, ?_⟩
    · exact (hp.comp continuous_snd).add ((AddCircle.continuous_mk' 200).comp
        (continuous_fst.mul (U.comp continuous_snd)))
    · intro x; simp
    · intro x; simp [q]
  have D (x : M) : ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) 1 (turn q x) x :=
    ((hu x).sub (contMDiffAt_const (c := u x))).congr_of_eventuallyEq (turn_shift hp U x)
  obtain ⟨x,hx⟩ := h q H D
  refine ⟨x, fun γ hγ h0 => ?_⟩
  have d := (singular_along (D x) hx hγ h0).add_const (u x)
  apply d.congr_of_eventuallyEq
  have C : Tendsto γ (𝓝 0) (𝓝 x) := h0 ▸ hγ.continuous.continuousAt (x := 0)
  filter_upwards [C.eventually (turn_shift hp U x)] with s hs
  change turn p x (γ s) + u (γ s) = turn _ x (γ s) + u x
  rw [show turn q x (γ s) = _ from hs, sub_add_cancel]

namespace Involution
variable {X : Type u} [TopologicalSpace X] (J : Involution X)

theorem refutation_of_noSubmersion [T2Space X] [CompactSpace X] [SecondCountableTopology X]
    (n : ℕ) [ChartedSpace (EuclideanSpace ℝ (Fin n)) J.Torus] [IsManifold (𝓡 n) ∞ J.Torus]
    (ob : NoSubmersion n J.phase) :
    ¬ (∀ (n : ℕ) (M : Type u) [MetricSpace M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (Φ : Flow ℝ M) (ε : ℝ), 0 < ε →
    ∃ Ψ : Flow ℝ M,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) 1
        (fun p : ℝ × M => Ψ p.1 p.2) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x : M, dist (Φ t x) (Ψ t x) < ε) := by
  let _ := @TopologicalSpace.metrizableSpaceMetric J.Torus _ J.metrizable
  exact J.obstruction n (ob.critical J.phase_continuous)

end Involution

/-! ## Fiber comparison without covering-space classification -/

variable {X : Type u} [TopologicalSpace X]

theorem liftShort_continuousAt {x : Circle200} (hx : ‖x‖ ≤ 1) :
    ContinuousAt liftShort x := by
  have e : x ≠ ((-100:ℝ) : Circle200) := by
    intro h
    have a : (-100:ℝ) ∈ Ico (-100:ℝ) (-100+200) := by constructor <;> norm_num
    have E : liftShort ((-100:ℝ) : Circle200) = -100 := AddCircle.equivIco_coe_of_mem a
    rw [← liftShort_norm,h,E] at hx
    norm_num at hx
  exact continuous_subtype_val.continuousAt.comp (AddCircle.continuousAt_equivIco (200:ℝ) (-100) e)

theorem homotopy_lift {M : Type*} [MetricSpace M] [CompactSpace M]
    (H : ℝ × M → Circle200) (hc : Continuous H) :
    ∃ b : M → ℝ, Continuous b ∧ ∀ x, (b x : Circle200) = H (1,x) - H (0,x) := by
  have cc : IsCompact (Icc (0:ℝ) 1 ×ˢ (univ : Set M)) := isCompact_Icc.prod isCompact_univ
  obtain ⟨δ,hδ,L⟩ := Metric.uniformContinuousOn_iff.mp
    (cc.uniformContinuousOn_of_continuous hc.continuousOn) 1 zero_lt_one
  obtain ⟨m,hm⟩ := exists_nat_one_div_lt hδ
  let k := m+1
  have hk : 0 < (k:ℝ) := by positivity
  let a := fun i : ℕ => (i:ℝ)/k
  have hi (i : ℕ) (h : i ≤ k) (x : M) : (a i,x) ∈ Icc (0:ℝ) 1 ×ˢ (univ : Set M) :=
    ⟨⟨by unfold a; positivity, (div_le_one hk).mpr (by exact_mod_cast h)⟩,mem_univ _⟩
  have bd (i : ℕ) (h : i < k) (x : M) : ‖H (a (i+1),x) - H (a i,x)‖ ≤ 1 := by
    rw [← dist_eq_norm]
    apply le_of_lt
    apply L _ (hi _ h x) _ (hi i h.le x)
    rw [dist_prod_same_right, Real.dist_eq,show a (i+1)-a i = 1/(k:ℝ) by simp [a,← sub_div],abs_of_pos (one_div_pos.mpr hk)]
    simpa [k] using hm
  refine ⟨fun x => ∑ i ∈ Finset.range k, liftShort (H (a (i+1),x) - H (a i,x)),?_,?_⟩
  · apply continuous_finsetSum
    intro i his
    rw [continuous_iff_continuousAt]
    intro x
    have C (t:ℝ) : Continuous (fun y => H (t,y)) := hc.comp (continuous_const.prodMk continuous_id)
    have D : Continuous (fun y => H (a (i+1),y) - H (a i,y)) := (C _).sub (C _)
    exact (liftShort_continuousAt (bd _ (Finset.mem_range.mp his) x)).comp (f := fun y => H (a (i+1),y) - H (a i,y)) D.continuousAt
  intro x
  have E := telescope_circle (fun u v : Circle200 => liftShort (v-u)) id (fun i => H (a i,x)) k
    (fun i _ => coe_liftShort _)
  simpa only [id_eq,show a 0 = 0 by simp [a],show a k = 1 from div_self hk.ne'] using E

/-- Circle phase with a chosen lift of translation to the total space. -/
structure CircleMotion (X : Type u) [TopologicalSpace X] where
  phase : X → Circle200
  cont : Continuous phase
  act : Flow ℝ X
  move : ∀ t x, phase (act t x) = (t : Circle200) + phase x

namespace CircleMotion

variable (A B : CircleMotion X)
abbrev Fiber := {x : X // A.phase x = 0}

def monodromy (x : A.Fiber) : A.Fiber :=
  ⟨A.act 200 x.val, by rw [A.move,AddCircle.coe_period,x.property,zero_add]⟩

/-- An explicit lift of a phase change. -/
structure Change where
  b : X → ℝ
  cont : Continuous b
  eq : ∀ x, (b x : Circle200) = B.phase x - A.phase x

end CircleMotion

namespace CircleMotion
variable {A B : CircleMotion X}

def Change.symm (h : A.Change B) : B.Change A where
  b x := -h.b x
  cont := h.cont.neg
  eq x := by
    rw [AddCircle.coe_neg,h.eq,neg_sub]

def Change.transfer (h : A.Change B) (x : A.Fiber) : B.Fiber :=
  ⟨B.act (-h.b x.val) x.val, by
    rw [B.move,AddCircle.coe_neg,h.eq,x.property,sub_zero,neg_add_cancel]⟩

theorem Change.continuous_transfer (h : A.Change B) : Continuous h.transfer := by
  apply Continuous.subtype_mk
  exact B.act.continuous (h.cont.comp continuous_subtype_val).neg continuous_subtype_val

theorem Change.inverse_homotopy (h : A.Change B) :
    ∃ H : ℝ × A.Fiber → A.Fiber, Continuous H ∧
      (∀ x, H (0,x) = x) ∧ (∀ x, H (1,x) = h.symm.transfer (h.transfer x)) := by
  let z := fun p : ℝ × A.Fiber => h.b p.2.val
  let a := fun p : ℝ × A.Fiber => -(p.1 * z p)
  let y := fun p : ℝ × A.Fiber => B.act (a p) p.2.val
  let r := fun p : ℝ × A.Fiber => h.b (y p) - (a p + z p)
  have C : Continuous z := h.cont.comp (continuous_subtype_val.comp continuous_snd)
  have D : Continuous a := (continuous_fst.mul C).neg
  have Y : Continuous y := B.act.continuous D (continuous_subtype_val.comp continuous_snd)
  have V : Continuous r := (h.cont.comp Y).sub (D.add C)
  have E (p : ℝ × A.Fiber) : A.phase (A.act (r p) (y p)) = 0 := by
    have q : B.phase (y p) = ((a p + z p : ℝ) : Circle200) := by
      dsimp only [y,z]
      rw [B.move, AddCircle.coe_add,h.eq,p.2.property,sub_zero]
    dsimp only [r]
    rw [A.move,AddCircle.coe_sub,h.eq,q,sub_right_comm,sub_self,zero_sub,neg_add_cancel]
  refine ⟨fun p => ⟨_,E p⟩, (A.act.continuous V Y).subtype_mk E, ?_, ?_⟩
  · intro x
    apply Subtype.ext
    simp [r,y,a,z,A.act.map_zero,B.act.map_zero]
  intro x
  apply Subtype.ext
  simp [r,y,a,z,Change.symm,Change.transfer]

theorem Change.monodromy_homotopy (h : A.Change B) :
    ∃ H : ℝ × A.Fiber → B.Fiber, Continuous H ∧
      (∀ x, H (0,x) = B.monodromy (h.transfer x)) ∧
      (∀ x, H (1,x) = h.transfer (A.monodromy x)) := by
  let a := fun p : ℝ × A.Fiber => 200 * p.1
  let y := fun p : ℝ × A.Fiber => A.act (a p) p.2.val
  let r := fun p : ℝ × A.Fiber => 200 - (h.b (y p) + a p)
  have D : Continuous a := continuous_const.mul continuous_fst
  have Y : Continuous y := A.act.continuous D (continuous_subtype_val.comp continuous_snd)
  have V : Continuous r := continuous_const.sub ((h.cont.comp Y).add D)
  have E (p : ℝ × A.Fiber) : B.phase (B.act (r p) (y p)) = 0 := by
    have q : A.phase (y p) = (a p : Circle200) := by rw [show y p = _ from rfl, A.move,p.2.property,add_zero]
    dsimp only [r]
    rw [B.move,AddCircle.coe_sub,AddCircle.coe_period,AddCircle.coe_add,h.eq,q,
      sub_add_cancel,zero_sub,neg_add_cancel]
  refine ⟨fun p => ⟨_,E p⟩, (B.act.continuous V Y).subtype_mk E, ?_, ?_⟩
  · intro x
    apply Subtype.ext
    simp [r,y,a,A.act.map_zero,Change.transfer,monodromy,sub_eq_add_neg,B.act.map_add]
  intro x
  apply Subtype.ext
  simp [r,y,a,Change.transfer,monodromy]

theorem change_of_homotopy {M : Type*} [MetricSpace M] [CompactSpace M] (P Q : CircleMotion M)
    (H : ℝ × M → Circle200) (hc : Continuous H) (h0 : ∀ x, H (0,x) = P.phase x)
    (h1 : ∀ x, H (1,x) = Q.phase x) : Nonempty (P.Change Q) := by
  obtain ⟨b,hb,E⟩ := homotopy_lift H hc
  exact ⟨⟨b,hb,fun x => by rw [E,h0,h1]⟩⟩

def returnHomeomorph (P : CircleMotion X) : P.Fiber ≃ₜ P.Fiber := by
  let g : P.Fiber → P.Fiber := fun x => ⟨P.act (-200) x.val, by
    rw [P.move,AddCircle.coe_neg,AddCircle.coe_period,x.property,neg_zero,zero_add]⟩
  refine ⟨⟨P.monodromy,g,?_,?_⟩,?_,?_⟩
  · intro x
    apply Subtype.ext
    simp [monodromy,g,← P.act.map_add,P.act.map_zero]
  · intro x
    apply Subtype.ext
    simp [monodromy,g,← P.act.map_add,P.act.map_zero]
  · exact (P.act.continuous continuous_const continuous_subtype_val).subtype_mk _
  exact (P.act.continuous continuous_const continuous_subtype_val).subtype_mk _

/-- A homotopy equivalence together with a homotopy comparing endomorphisms. -/
def Related {U V : Type*} [TopologicalSpace U] [TopologicalSpace V]
    (r : U → U) (s : V → V) : Prop :=
  ∃ f : U → V, ∃ g : V → U, Continuous f ∧ Continuous g ∧
    (∃ H : ℝ × U → U, Continuous H ∧ (∀ x, H (0,x) = x) ∧ (∀ x, H (1,x) = g (f x))) ∧
    (∃ H : ℝ × V → V, Continuous H ∧ (∀ y, H (0,y) = y) ∧ (∀ y, H (1,y) = f (g y))) ∧
    (∃ H : ℝ × U → V, Continuous H ∧ (∀ x, H (0,x) = s (f x)) ∧
      (∀ x, H (1,x) = f (r x)))

theorem Change.related (h : A.Change B) : Related A.monodromy B.monodromy := by
  refine ⟨h.transfer,h.symm.transfer,h.continuous_transfer,h.symm.continuous_transfer,
    h.inverse_homotopy,?_,h.monodromy_homotopy⟩
  obtain ⟨F,C,f0,f1⟩ := h.symm.inverse_homotopy
  refine ⟨F,C,f0,fun y => ?_⟩
  rw [f1]
  apply Subtype.ext
  simp [Change.transfer,Change.symm]

theorem Related.conjugate {U V W : Type*} [TopologicalSpace U] [TopologicalSpace V]
    [TopologicalSpace W] {r : U → U} {s : V → V} {τ : W → W} (h : Related r s)
    (e : W ≃ₜ U) (he : ∀ x, r (e x) = e (τ x)) : Related τ s := by
  obtain ⟨f,g,hf,hg,⟨P,hP,p0,p1⟩,⟨Q,hQ,q0,q1⟩,⟨S,hS,s0,s1⟩⟩ := h
  have C : Continuous (fun z : ℝ × W => (z.1,e z.2)) :=
    continuous_fst.prodMk (e.continuous.comp continuous_snd)
  refine ⟨f ∘ e,e.symm ∘ g,hf.comp e.continuous,e.symm.continuous.comp hg,?_,?_,?_⟩
  · refine ⟨fun z => e.symm (P (z.1,e z.2)),e.symm.continuous.comp (hP.comp C),?_,?_⟩
    · intro x; simp [p0]
    intro x; simp [p1]
  · refine ⟨Q,hQ,q0,?_⟩
    intro y; simp [q1]
  refine ⟨fun z => S (z.1,e z.2),hS.comp C,?_,?_⟩
  · intro x; simp [s0]
  intro x; simp [s1,he]

end CircleMotion

/-- A map to the circle, up to homotopy through continuous maps. -/
def SameClass {W : Type*} [TopologicalSpace W] (p q : W → Circle200) : Prop :=
  ∃ H : ℝ × W → Circle200, Continuous H ∧
    (∀ x, H (0,x) = p x) ∧ (∀ x, H (1,x) = q x)

/-- Both the homeomorphism and its inverse are smooth in some smooth atlas. -/
def SmoothableReturn {W : Type*} [TopologicalSpace W] (d : ℕ) (f : W ≃ₜ W) : Prop :=
  ∃ (_ : ChartedSpace (EuclideanSpace ℝ (Fin d)) W), IsManifold (𝓡 d) ∞ W ∧
    ContMDiff (𝓡 d) (𝓡 d) ∞ f ∧ ContMDiff (𝓡 d) (𝓡 d) ∞ f.symm

/-- The smoothing and fibration input, independent of the chosen involution. -/
def BundlePrinciple (d : ℕ) (W : Type u) [TopologicalSpace W]
    [ChartedSpace (EuclideanSpace ℝ (Fin (d+1))) W] : Prop :=
  ∀ p q : W → Circle200, Continuous p → SameClass p q →
    (∀ x, ContMDiffAt (𝓡 (d+1)) 𝓘(ℝ, ℝ) 1 (turn q x) x) →
    (∀ x, Function.Surjective (mfderiv (𝓡 (d+1)) 𝓘(ℝ, ℝ) (turn q x) x)) →
      ∃ B : CircleMotion W, SameClass p B.phase ∧ SmoothableReturn d B.returnHomeomorph

/-- An obstruction over every homotopy-equivalent smooth fiber. -/
def NoSmoothReturn (d : ℕ) (τ : X → X) : Prop :=
  ∀ (Y : Type u) [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
      [SecondCountableTopology Y] (s : Y ≃ₜ Y), SmoothableReturn d s →
        ¬ CircleMotion.Related τ s

namespace Involution
variable (J : Involution X)

def normalized : CircleMotion J.Torus := by
  let α : Flow ℝ J.Torus := ⟨fun t x => J.flow (t / 4) x,
    J.flow.continuous (continuous_fst.div_const 4) continuous_snd,
    fun t s x => by rw [add_div,J.flow.map_add],fun x => by simp [J.flow.map_zero]⟩
  refine ⟨J.phase,J.phase_continuous,α,fun t x => ?_⟩
  change J.phase (J.flow (t/4) x) = _
  rw [J.phase_translate,show 4*(t/4) = t by ring]

theorem half_nonzero : half ≠ 0 := by
  intro h
  obtain ⟨m,hm⟩ := (AddCircle.coe_eq_zero_iff (200:ℝ)).mp h
  rw [zsmul_eq_mul] at hm
  rcases le_or_gt m 0 with e|e
  · linarith only [hm,show (m:ℝ) ≤ 0 by exact_mod_cast e]
  have a : 1 ≤ m := by omega
  linarith only [hm,show (1:ℝ) ≤ m by exact_mod_cast a]

theorem twice_zero (z : Circle200) (h : z + z = 0) :
    z = 0 ∨ z = half := by
  let r := liftShort z
  have hr : r ∈ Ico (-100:ℝ) (-100+200) := (AddCircle.equivIco (200:ℝ) (-100) z).property
  have e : ((r+r : ℝ) : Circle200) = 0 := by rw [AddCircle.coe_add,show (r:Circle200) = z from coe_liftShort z,h]
  obtain ⟨m,hm⟩ := (AddCircle.coe_eq_zero_iff (200:ℝ)).mp e
  rw [zsmul_eq_mul] at hm
  have lo : (-1:ℤ) ≤ m := by exact_mod_cast (show (-1:ℝ) ≤ m by linarith only [hm,hr.1])
  have up : m < 1 := by exact_mod_cast (show (m:ℝ) < 1 by linarith only [hm,hr.2])
  rcases show m = 0 ∨ m = -1 by omega with e|e
  · left
    rw [← coe_liftShort z,show liftShort z = 0 from show r = 0 by rw [e] at hm; norm_num at hm; linarith,AddCircle.coe_zero]
  right
  rw [e] at hm
  norm_num at hm
  have E : r = -100 := by linarith
  rw [← coe_liftShort z,show liftShort z = -100 from E,AddCircle.coe_neg]
  exact neg_eq_of_add_eq_zero_left half_add

def sectionMap (x : X) : J.normalized.Fiber :=
  ⟨J.proj (x,0), by
    change J.phase (J.proj (x,0)) = _
    simp⟩

theorem section_bijective : Function.Bijective J.sectionMap := by
  constructor
  · intro x y h
    have H : J.proj (x,0) = J.proj (y,0) := congrArg Subtype.val h
    rcases (J.proj_eq _ _).mp H with h1|h1
    · exact congrArg Prod.fst h1
    exact False.elim (half_nonzero (by simpa [twist] using congrArg Prod.snd h1))
  rintro ⟨x,hx⟩
  change J.phase x = 0 at hx
  obtain ⟨⟨y,z⟩,rfl⟩ := J.onto x
  rw [J.phase_proj] at hx
  rcases twice_zero z hx with rfl|rfl
  · exact ⟨y,rfl⟩
  refine ⟨J.flip y,Subtype.ext ?_⟩
  change J.proj (J.flip y,0) = J.proj (y,half)
  apply Eq.symm
  apply (J.proj_eq _ _).mpr
  right
  simp [twist,half_add]

def sectionHomeomorph [CompactSpace X] [T2Space X] : X ≃ₜ J.normalized.Fiber := by
  let _ : T2Space J.Torus := J.hausdorff
  let e := Equiv.ofBijective J.sectionMap J.section_bijective
  have C : Continuous e := (J.quotient.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _
  exact C.homeoOfEquivCompactToT2

theorem section_return (x : X) :
    J.normalized.monodromy (J.sectionMap x) = J.sectionMap (J.flip x) := by
  apply Subtype.ext
  change J.flow (200/4) (J.proj (x,0)) = J.proj (J.flip x,0)
  rw [show (200:ℝ) / 4 = 50 by norm_num]
  exact J.return_map x

theorem monodromy_related [CompactSpace X] [T2Space X] [SecondCountableTopology X]
    (B : CircleMotion J.Torus) (H : ℝ × J.Torus → Circle200) (h : Continuous H)
    (h0 : ∀ x, H (0,x) = J.phase x) (h1 : ∀ x, H (1,x) = B.phase x) :
    CircleMotion.Related J.flip B.monodromy := by
  let _ := @TopologicalSpace.metrizableSpaceMetric J.Torus _ J.metrizable
  obtain ⟨b⟩ := CircleMotion.change_of_homotopy J.normalized B H h h0 h1
  exact b.related.conjugate J.sectionHomeomorph J.section_return

theorem no_submersion [CompactSpace X] [T2Space X] [SecondCountableTopology X]
    (d : ℕ) [ChartedSpace (EuclideanSpace ℝ (Fin (d+1))) J.Torus]
    (smooth : BundlePrinciple d J.Torus)
    (ob : NoSmoothReturn d J.flip) :
    NoSubmersion (d+1) J.phase := by
  intro q hq hC
  by_contra! h
  obtain ⟨B,⟨H,hH,h0,h1⟩,S⟩ := smooth J.phase q J.phase_continuous hq hC h
  let _ := @TopologicalSpace.metrizableSpaceMetric J.Torus _ J.metrizable
  have cls : IsClosed {x | B.phase x = 0} := isClosed_eq B.cont continuous_const
  let _ : CompactSpace B.Fiber := isCompact_iff_compactSpace.mp cls.isCompact
  apply ob B.Fiber B.returnHomeomorph S
  exact J.monodromy_related B H hH h0 h1

theorem separation_from_all_times [CompactSpace X] [T2Space X] [SecondCountableTopology X]
    (d : ℕ) [ChartedSpace (EuclideanSpace ℝ (Fin (d+1))) J.Torus]
    [IsManifold (𝓡 (d+1)) ∞ J.Torus] (smooth : BundlePrinciple d J.Torus)
    (ob : NoSmoothReturn d J.flip) :
    let _ := @TopologicalSpace.metrizableSpaceMetric J.Torus _ J.metrizable
    ∃ ε : ℝ, 0 < ε ∧ ∀ Ψ : Flow ℝ J.Torus,
      ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓡 (d+1))) (𝓡 (d+1)) 1 (fun p : ℝ × J.Torus => Ψ p.1 p.2) →
        ∀ T : ℝ, ∃ x, ε ≤ dist (J.flow 25 x) (Ψ T x) := by
  let _ := @TopologicalSpace.metrizableSpaceMetric J.Torus _ J.metrizable
  exact J.isolated_half_return (d+1) ((J.no_submersion d smooth ob).critical J.phase_continuous)

theorem refutation [CompactSpace X] [T2Space X] [SecondCountableTopology X]
    (d : ℕ) [ChartedSpace (EuclideanSpace ℝ (Fin (d+1))) J.Torus]
    [IsManifold (𝓡 (d+1)) ∞ J.Torus] (smooth : BundlePrinciple d J.Torus)
    (ob : NoSmoothReturn d J.flip) :
    ¬ (∀ (n : ℕ) (M : Type u) [MetricSpace M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (Φ : Flow ℝ M) (ε : ℝ), 0 < ε →
    ∃ Ψ : Flow ℝ M,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) 1
        (fun p : ℝ × M => Ψ p.1 p.2) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x : M, dist (Φ t x) (Ψ t x) < ε) := by
  exact J.refutation_of_noSubmersion (d+1) (J.no_submersion d smooth ob)

end Involution
end PhaseObstruction
end
