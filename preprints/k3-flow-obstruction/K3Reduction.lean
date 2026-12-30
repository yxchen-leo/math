import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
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
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# A single moving time map, a C¹ return and its integral intersection lattice

A standalone refinement of PhaseObstruction for MathOverflow 239470.
The proof of motion_of_time_map and CircleMotion.COne.return_map uses
finite smooth averaging, a real orbit lift and two inverse function
arguments. It does not need a smoothing theorem or Ehresmann's theorem.

The application to a suspension is conditional on the indicated smooth
atlas for the total space and the four-dimensional return obstruction.
The last part builds degree-two cubical cohomology, the pairing on four-cycles
and its naturality. It computes the required lattice signs. Cubical.refutation
is conditional on Cubical.Realization and Cubical.FamiliesBound. The former
includes the topological four-manifold and a smooth atlas on its suspension.
The latter is a specialized consequence of the families inequality for
spin four-manifolds, including the passage from C¹ to smooth diffeomorphisms.
Neither hypothesis is discharged here.

@yxchen-leo with Codex (model gpt-6.3-astra).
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

end Involution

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

theorem telescope_circle {A : Type*} (d : A → A → ℝ) (c : A → Circle200)
    (x : ℕ → A) (k : ℕ) (h : ∀ i < k, (d (x i) (x (i+1)) : Circle200) = c (x (i+1)) - c (x i)) :
    ((∑ i ∈ Finset.range k, d (x i) (x (i+1)) : ℝ) : Circle200) = c (x k) - c (x 0) := by
  induction k
  · simp
  rename_i k ih
  rw [Finset.sum_range_succ, AddCircle.coe_add, ih (fun i hi => h i (by omega)), h k (by omega)]
  exact sub_add_sub_cancel' _ _ _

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

end Involution
end PhaseObstruction
end


open scoped Manifold ContDiff Topology
open Filter Set
noncomputable section
namespace PhaseObstruction
attribute [local instance] period_pos
universe u v
variable {X : Type u} [TopologicalSpace X] {n : ℕ} {M : Type v} [MetricSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]

/-! ## Global lifts and time changes -/

/-- A real lift of the phase advance, anchored on each orbit at time zero. -/
structure OrbitLift (Ψ : Flow ℝ X) (q : X → Circle200) where
  step : ℝ → X → ℝ
  cont : Continuous (fun p : ℝ × X => step p.1 p.2)
  zero : ∀ x, step 0 x = 0
  lift : ∀ t x, (step t x : Circle200) = q (Ψ t x) - q x

theorem orbitLift_of_lift (Ψ : Flow ℝ X) (q : X → Circle200)
    (L : ℝ → X → ℝ) (C : Continuous (fun p : ℝ × X => L p.1 p.2))
    (h : ∀ t x, (L t x : Circle200) = q (Ψ t x) - q x) :
    Nonempty (OrbitLift Ψ q) := by
  have D : Continuous (fun p : ℝ × X => L 0 p.2) :=
    C.comp (show Continuous (fun p : ℝ × X => ((0:ℝ),p.2)) from continuous_const.prodMk continuous_snd)
  refine ⟨⟨fun t x => L t x - L 0 x, C.sub D, fun _ => sub_self _,?_⟩⟩
  intro t x
  rw [AddCircle.coe_sub,h,h,Ψ.map_zero,id_eq,sub_self,sub_zero]

theorem orbitLift_nonempty (Ψ : Flow ℝ X) (q : X → Circle200) (hq : Continuous q) :
    Nonempty (OrbitLift Ψ q) := by
  let H : C(↥unitInterval × (ℝ × X), Circle200) :=
    ⟨fun p => q (Ψ ((p.1:ℝ) * p.2.1) p.2.2) - q p.2.2,
      (hq.comp (Ψ.continuous ((continuous_subtype_val.comp continuous_fst).mul
        (continuous_fst.comp continuous_snd)) (continuous_snd.comp continuous_snd))).sub
        (hq.comp (continuous_snd.comp continuous_snd))⟩
  let v := ContinuousMap.const (ℝ × X) (0:ℝ)
  let π : ℝ → Circle200 := fun r => (r : Circle200)
  have h0 (a : ℝ × X) : H (0,a) = π (v a) := by simp [H,π,v,Ψ.map_zero]
  have P : IsCoveringMap π := AddCircle.isCoveringMap_coe (200:ℝ)
  let F := P.liftHomotopy H v h0
  let L := fun (t : ℝ) x => F (1,t,x)
  have C : Continuous (fun p : ℝ × X => L p.1 p.2) := F.continuous.comp (continuous_const.prodMk continuous_id)
  have h (t : ℝ) (x : X) : (L t x : Circle200) = q (Ψ t x) - q x := by
    simpa [L,F,H,π] using congr_fun (P.liftHomotopy_lifts H v h0) (1,t,x)
  exact orbitLift_of_lift Ψ q L C h

namespace OrbitLift
variable {Ψ : Flow ℝ X} {q : X → Circle200} (A : OrbitLift Ψ q)

theorem add (s t : ℝ) (x : X) :
    A.step (s + t) x = A.step s (Ψ t x) + A.step t x := by
  have hu : Continuous (fun r : ℝ => A.step (r+t) x) :=
    A.cont.comp ((continuous_id.add continuous_const).prodMk continuous_const)
  have hv : Continuous (fun r : ℝ => A.step r (Ψ t x) + A.step t x) :=
    (A.cont.comp (continuous_id.prodMk continuous_const)).add continuous_const
  apply congr_fun ((AddCircle.isCoveringMap_coe (200:ℝ)).eq_of_comp_eq hu hv ?_ 0 ?_) s
  · funext z
    simp only [Function.comp_apply,AddCircle.coe_add,A.lift,Ψ.map_add]
    abel
  simp [A.zero]

theorem at_time (v : X → ℝ)
    (hd : ∀ x, HasDerivAt (fun s => A.step s x) (v x) 0)
    (t : ℝ) (x : X) : HasDerivAt (fun s => A.step s x) (v (Ψ t x)) t := by
  have B := ((hd (Ψ t x)).comp_of_eq t ((hasDerivAt_id' t).sub_const t) (sub_self t).symm).add_const (A.step t x)
  rw [mul_one] at B
  apply B.congr_of_eventuallyEq
  exact Filter.Eventually.of_forall fun s => by simpa only [sub_add_cancel,Function.comp_apply] using A.add (s-t) t x

theorem expansion [CompactSpace X] {v : X → ℝ} (hc : Continuous v) (hn : ∀ x, v x ≠ 0)
    (hd : ∀ x, HasDerivAt (fun s => A.step s x) (v x) 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (t s : ℝ) (x : X), δ * dist t s ≤ dist (A.step t x) (A.step s x) := by
  obtain ⟨δ,hδ,hv⟩ := isCompact_univ.exists_forall_le' hc.abs.continuousOn
    (a := (0:ℝ)) (fun x _ => abs_pos.mpr (hn x))
  have B (a b : ℝ) (hab : a < b) (x : X) :
      δ * dist b a ≤ dist (A.step b x) (A.step a x) := by
    obtain ⟨r,_,e⟩ := exists_hasDerivAt_eq_slope (fun t => A.step t x) (fun t => v (Ψ t x)) hab
      (A.cont.comp (continuous_id.prodMk continuous_const)).continuousOn (fun t _ => A.at_time v hd t x)
    have T := hv (Ψ r x) (mem_univ _)
    rw [e,abs_div] at T
    rw [Real.dist_eq,Real.dist_eq]
    exact (le_div_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hab.ne'))).mp T
  refine ⟨δ,hδ,fun t s x => ?_⟩
  rcases lt_trichotomy s t with h|h|h
  · exact B _ _ h x
  · simp [h]
  simpa only [dist_comm s t,dist_comm (A.step s x) (A.step t x)] using B _ _ h x

theorem line_bijective {f : ℝ → ℝ} (hf : Continuous f) (h0 : f 0 = 0)
    {δ : ℝ} (hδ : 0 < δ) (hw : ∀ s t, δ * dist s t ≤ dist (f s) (f t)) :
    Function.Bijective f := by
  have I : Function.Injective f := by
    intro s t e
    by_contra H
    have b := (mul_pos hδ (dist_pos.mpr H)).trans_le (hw s t)
    exact (dist_pos.mp b) e
  refine ⟨I,fun y => ?_⟩
  let a := |y| / δ
  have ha : 0 ≤ a := by unfold a; positivity
  have he : δ * a = |y| := mul_div_cancel₀ _ hδ.ne'
  have p := hw a 0
  have m := hw (-a) 0
  rw [h0,Real.dist_eq,Real.dist_eq,sub_zero,sub_zero,abs_of_nonneg ha,he] at p
  rw [h0,Real.dist_eq,Real.dist_eq,sub_zero,sub_zero,abs_neg,abs_of_nonneg ha,he] at m
  rcases hf.strictMono_of_inj I with h|h
  · rw [abs_of_nonneg (h0.ge.trans (h.monotone ha))] at p
    rw [abs_of_nonpos ((h.monotone (neg_nonpos.mpr ha)).trans h0.le)] at m
    exact intermediate_value_univ (-a) a hf
      ⟨(le_neg.mp m).trans (neg_abs_le y),(le_abs_self y).trans p⟩
  rw [abs_of_nonpos ((h.antitone ha).trans h0.le)] at p
  rw [abs_of_nonneg (h0.ge.trans (h.antitone (neg_nonpos.mpr ha)))] at m
  exact intermediate_value_univ a (-a) hf
    ⟨(le_neg.mp p).trans (neg_abs_le y),(le_abs_self y).trans m⟩

theorem inverse_cont {δ : ℝ} (hδ : 0 < δ)
    (hw : ∀ t s x, δ * dist t s ≤ dist (A.step t x) (A.step s x))
    (T : ℝ → X → ℝ) (right : ∀ t x, A.step (T t x) x = t) :
    Continuous (fun p : ℝ × X => T p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  intro p
  let t := T p.1 p.2
  have B : Continuous (fun z : ℝ × X => A.step t z.2) :=
    A.cont.comp ((continuous_const (y:=t)).prodMk continuous_snd)
  have C := continuous_fst.dist B
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have h : dist p.1 (A.step t p.2) < δ*ε := by
    dsimp [t]
    rw [right,dist_self]
    exact mul_pos hδ he
  filter_upwards [C.continuousAt.eventually (gt_mem_nhds h)] with z hz
  apply (mul_lt_mul_iff_right₀ hδ).mp
  apply lt_of_le_of_lt (hw (T z.1 z.2) t z.2)
  rwa [right]

structure Inverse where
  time : ℝ → X → ℝ
  cont : Continuous (fun p : ℝ × X => time p.1 p.2)
  rt : ∀ t x, A.step (time t x) x = t
  lt : ∀ t x, time (A.step t x) x = t

theorem inverse_nonempty [CompactSpace X] {v : X → ℝ} (hc : Continuous v) (hn : ∀ x, v x ≠ 0)
    (hd : ∀ x, HasDerivAt (fun s => A.step s x) (v x) 0) :
    Nonempty A.Inverse := by
  obtain ⟨δ,hδ,L⟩ := A.expansion hc hn hd
  let e (x : X) : ℝ ≃ ℝ := Equiv.ofBijective (fun s => A.step s x)
    (line_bijective (A.cont.comp (continuous_id.prodMk continuous_const)) (A.zero x)
      hδ (fun s t => L s t x))
  let T (s : ℝ) (x : X) := (e x).symm s
  have right (s : ℝ) (x : X) : A.step (T s x) x = s := (e x).apply_symm_apply s
  exact ⟨⟨T,A.inverse_cont hδ L T right,right,fun s x => (e x).symm_apply_apply s⟩⟩

namespace Inverse
variable {A : OrbitLift Ψ q} (T : A.Inverse)

theorem time_add (t s : ℝ) (x : X) :
    T.time (t+s) x = T.time t (Ψ (T.time s x) x) + T.time s x := by
  let z := T.time t (Ψ (T.time s x) x)
  have h := T.lt (z + T.time s x) x
  rw [A.add,show A.step z (Ψ (T.time s x) x) = t from T.rt _ _, T.rt] at h
  exact h

def flow : Flow ℝ X := by
  refine ⟨fun t x => Ψ (T.time t x) x,Ψ.continuous T.cont continuous_snd,?_,?_⟩
  · intro t s x
    rw [T.time_add,Ψ.map_add]
  intro x
  have h := T.lt 0 x
  rw [A.zero] at h
  rw [h,Ψ.map_zero,id_eq]

def motion (h : Continuous q) : CircleMotion X := by
  refine ⟨q,h,T.flow,fun t x => ?_⟩
  change q (Ψ (T.time t x) x) = (t : Circle200) + q x
  have e := A.lift (T.time t x) x
  rw [T.rt] at e
  exact sub_eq_iff_eq_add.mp e.symm

end Inverse
end OrbitLift

/-! ## Choosing a transverse phase -/

theorem lift_local_eq {Z : Type*} [TopologicalSpace Z] {f g : Z → ℝ} {z : Z}
    (h : ContinuousAt f z) (h' : ContinuousAt g z) (h0 : f z = g z)
    (eq : ∀ᶠ s in 𝓝 z, (f s : Circle200) = (g s : Circle200)) :
    f =ᶠ[𝓝 z] g := by
  have A : ∀ᶠ s in 𝓝 z, |f s - g s| < 80 :=
    (h.sub h').abs.eventually (gt_mem_nhds (by simp [h0]))
  filter_upwards [A,eq] with s hs e
  apply sub_eq_zero.mp
  rw [← liftShort_coe hs.le, AddCircle.coe_sub, e, sub_self, ← AddCircle.coe_zero (200:ℝ)]
  exact liftShort_coe (by norm_num)

omit [TopologicalSpace X] in
theorem turn_self (p : X → Circle200) (x : X) : turn p x x = 0 := by
  apply abs_eq_zero.mp
  rw [turn,liftShort_norm,sub_self,norm_zero]

omit [IsManifold (𝓡 n) ∞ M] in
theorem OrbitLift.smooth {Ψ : Flow ℝ M} {q : M → Circle200} (A : OrbitLift Ψ q)
    (hΨ : ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓡 n)) (𝓡 n) 1 (fun p : ℝ × M => Ψ p.1 p.2))
    (hq : ∀ x, ContMDiffAt (𝓡 n) 𝓘(ℝ,ℝ) 1 (turn q x) x) :
    ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓡 n)) 𝓘(ℝ,ℝ) 1 (fun p : ℝ × M => A.step p.1 p.2) := by
  rintro ⟨t,x⟩
  let D (p : ℝ × M) := A.step t x + turn q (Ψ t x) (Ψ p.1 p.2) - turn q x p.2
  have hD : ContMDiffAt ((𝓘(ℝ, ℝ)).prod (𝓡 n)) 𝓘(ℝ,ℝ) 1 D (t,x) :=
    (contMDiffAt_const.add ((hq _).comp (t,x) (hΨ (t,x)))).sub ((hq _).comp (t,x) contMDiffAt_snd)
  apply hD.congr_of_eventuallyEq
  apply lift_local_eq A.cont.continuousAt hD.continuousAt
  · simp [D,turn_self]
  filter_upwards with p
  rw [A.lift]
  dsimp only [D]
  rw [AddCircle.coe_sub,AddCircle.coe_add,A.lift,turn,turn,coe_liftShort,coe_liftShort]
  abel

theorem smooth_moved_phase [CompactSpace M] {p : M → Circle200} (hp : Continuous p)
    (f : M → M) (hf : Continuous f) (hm : ∀ x, p (f x) ≠ p x) :
    ∃ g : M → ℝ, Continuous g ∧
      let q := fun x => p x + (g x : Circle200)
      (∀ x, ContMDiffAt (𝓡 n) 𝓘(ℝ,ℝ) 1 (turn q x) x) ∧ ∀ x, q (f x) ≠ q x := by
  have dc : Continuous (fun x : M => dist (p (f x)) (p x)) := (hp.comp hf).dist hp
  obtain ⟨δ,hδ,H⟩ := isCompact_univ.exists_forall_le' dc.continuousOn
    (a := (0:ℝ)) (fun x _ => dist_pos.mpr (hm x))
  let β := min (δ/4) 1
  have hβ : 0 < β := lt_min (by positivity) zero_lt_one
  have b1 : β ≤ 1 := min_le_right _ _
  obtain ⟨ρ,hρ,P⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hp) β hβ
  have small (x y : M) (e : dist x y < ρ) : |turn p x y| ≤ β := by
    rw [turn,liftShort_norm,← dist_eq_norm,dist_comm]
    exact (P e).le
  obtain ⟨d,g,sm,B,E⟩ := smooth_increment (n := n) (turn p) (turn_self p) (turn_add p) b1 hρ small
  have U (x : M) : ContMDiffAt (𝓡 n) 𝓘(ℝ,ℝ) 1 (fun y => turn p x y + g y) x := by
    have v : ContMDiff (𝓡 n) 𝓘(ℝ,ℝ) 1 (fun y => d x y) :=
      sm.comp (contMDiff_const.prodMk contMDiff_id)
    apply ((v x).add (contMDiffAt_const (c := g x))).congr_of_eventuallyEq
    filter_upwards [Metric.ball_mem_nhds x hρ] with y hy
    have e := small x y (by rw [dist_comm]; exact hy)
    change turn p x y + g y = d x y + g x
    rw [E _ _ (by linarith), sub_add_cancel]
  have V : Continuous g := by
    rw [continuous_iff_continuousAt]
    intro x
    have e := (U x).continuousAt.sub (turn_continuousAt hp x)
    change ContinuousAt (fun y => turn p x y + g y - turn p x y) x at e
    simpa only [add_sub_cancel_left] using e
  refine ⟨g,V,fun x =>
    ((U x).sub (contMDiffAt_const (c := g x))).congr_of_eventuallyEq (turn_shift hp V x),?_⟩
  intro x hx
  have r : p (f x) - p x = ((g x - g (f x) : ℝ) : Circle200) := by
    rw [AddCircle.coe_sub, sub_eq_sub_iff_add_eq_add]
    exact hx.trans (add_comm _ _)
  have bound : |g x - g (f x)| ≤ β+β := (abs_sub _ _).trans (add_le_add (B x) (B _))
  have w := H x (mem_univ x)
  rw [dist_eq_norm,r,← liftShort_norm,liftShort_coe (bound.trans (by linarith))] at w
  linarith only [hδ, w, bound, show β ≤ δ/4 from min_le_left _ _]

namespace OrbitLift
variable {Ψ : Flow ℝ X} {q : X → Circle200} (A : OrbitLift Ψ q)

def shift (f : X → ℝ) (hf : Continuous f) :
    OrbitLift Ψ (fun x => q x + (f x : Circle200)) := by
  refine ⟨fun t x => A.step t x + f (Ψ t x) - f x,?_,?_,?_⟩
  · exact (A.cont.add (hf.comp (Ψ.continuous continuous_fst continuous_snd))).sub (hf.comp continuous_snd)
  · intro x
    simp [A.zero,Ψ.map_zero]
  intro t x
  rw [AddCircle.coe_sub,AddCircle.coe_add,A.lift]
  abel

end OrbitLift

theorem OrbitLift.regularize [CompactSpace M] {Ψ : Flow ℝ M} {q : M → Circle200}
    (A : OrbitLift Ψ q)
    (hΨ : ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓡 n)) (𝓡 n) 1 (fun p : ℝ × M => Ψ p.1 p.2))
    (hq : ∀ x, ContMDiffAt (𝓡 n) 𝓘(ℝ,ℝ) 1 (turn q x) x)
    (hm : ∀ x, q (Ψ 1 x) ≠ q x) :
    ∃ f : M → ℝ, ∃ hf : ContMDiff (𝓡 n) 𝓘(ℝ,ℝ) 1 f, ∃ v : M → ℝ,
      Continuous v ∧ (∀ x, v x ≠ 0) ∧
      ∀ x, HasDerivAt (fun s => (A.shift f hf.continuous).step s x) (v x) 0 := by
  have U := A.smooth hΨ hq
  let G := fun t x => deriv (fun r => A.step r x) t
  have C : Continuous (fun p : ℝ × M => G p.1 p.2) := time_deriv_continuous U
  have Fc (r : ℝ) : Continuous (A.step r) := A.cont.comp (continuous_const.prodMk continuous_id)
  have N (x : M) : A.step 1 x ≠ A.step 0 x := by
    intro h
    apply hm x
    apply sub_eq_zero.mp
    rw [← A.lift,h,A.zero,AddCircle.coe_zero]
  obtain ⟨m,hm',hs⟩ := nonzero_mesh A.step G C (has_time_deriv U)
    ((Fc 1).sub (Fc 0)) N
  have hpos : 0 < (m : ℝ) := by exact_mod_cast hm'
  let t := fun i : ℕ => (i:ℝ) / m
  let f := fun x => (∑ i ∈ Finset.range m, A.step (t i) x) / (m : ℝ)
  have hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) 1 f := by
    have D : ContDiff ℝ 1 (fun y : ℝ => y / (m:ℝ)) := contDiff_id.div_const _
    exact D.contMDiff.comp (ContMDiff.sum (f := fun (i:ℕ) x => A.step (t i) x) (t := Finset.range m) fun i _ =>
      U.comp (contMDiff_const.prodMk contMDiff_id))
  let v := fun x => (∑ i ∈ Finset.range m, G (t i) x) / (m : ℝ)
  refine ⟨f,hf,v,?_,fun x => div_ne_zero (hs x) hpos.ne',fun x => ?_⟩
  · exact (continuous_finsetSum _ fun i _ => C.comp (continuous_const.prodMk continuous_id)).div_const _
  have Q (i : ℕ) (_ : i ∈ Finset.range m) :
      HasDerivAt (fun s => A.step s x + A.step (t i) (Ψ s x)) (G (t i) x) 0 := by
    have B : HasDerivAt (fun s : ℝ => A.step (t i+s) x) (G (t i) x) 0 := by
      simpa only [mul_one, Function.comp_def] using
        (has_time_deriv U (t i) x).comp_of_eq 0 ((hasDerivAt_id' (0:ℝ)).const_add (t i)) (add_zero _).symm
    apply B.congr_of_eventuallyEq
    exact Filter.Eventually.of_forall fun s => (add_comm _ _).trans (A.add (t i) s x).symm
  have B := ((HasDerivAt.fun_sum Q).div_const (m : ℝ)).sub_const (f x)
  apply B.congr_of_eventuallyEq
  apply Filter.Eventually.of_forall
  intro r
  change A.step r x + f (Ψ r x) - f x = _
  dsimp only [f]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp

/-! ## Joint C¹ regularity of the inverse time function -/

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem shear_deriv (F : ℝ × E → ℝ) (a : ℝ) (x : E) (h : ContDiffAt ℝ 1 F (a,x))
    {v : ℝ} (hv : v ≠ 0) (hd : HasDerivAt (fun s => F (s,x)) v a) :
    ∃ L : (ℝ × E) ≃L[ℝ] (ℝ × E),
      HasFDerivAt (fun z => (F z,z.2)) (L : (ℝ × E) →L[ℝ] (ℝ × E)) (a,x) := by
  let D := fderiv ℝ F (a,x)
  have hD : HasFDerivAt F D (a,x) := (h.differentiableAt one_ne_zero).hasFDerivAt
  have hr : HasDerivAt (fun s => (s,x)) (1,(0:E)) a :=
    ((hasFDerivAt_id (𝕜:=ℝ) a).prodMk (hasFDerivAt_const x a)).hasDerivAt
  have H : D (1,0) = v := (hD.comp_hasDerivAt a hr).unique hd
  let L := D.prod (ContinuousLinearMap.snd ℝ ℝ E)
  have I : Function.Injective L := by
    rintro ⟨s,y⟩ ⟨t,z⟩ e
    have Y : y = z := congrArg Prod.snd e
    subst z
    have A : D (s,y) = D (t,y) := congrArg Prod.fst e
    have B : (s-t)*v = 0 := by
      rw [← H,← smul_eq_mul,← map_smul,
        show (s-t) • ((1:ℝ),(0:E)) = ((s,y) - (t,y)) by ext <;> simp,
        map_sub,A,sub_self]
    exact Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp B).resolve_right hv)) rfl
  let e := (LinearEquiv.ofInjectiveEndo L.toLinearMap I).toContinuousLinearEquiv
  exact ⟨e,hD.prodMk hasFDerivAt_snd⟩

theorem shear_inverse {F : ℝ × E → ℝ} {a : ℝ} {x : E} (h : ContDiffAt ℝ 1 F (a,x))
    {v : ℝ} (hv : v ≠ 0) (hd : HasDerivAt (fun s => F (s,x)) v a) :
    ∃ G : ℝ × E → ℝ, ContDiffAt ℝ 1 G (F (a,x),x) ∧
      ∀ᶠ z : ℝ × E in 𝓝 (a,x), G (F z,z.2) = z.1 := by
  obtain ⟨L,hL⟩ := shear_deriv F a x h hv hd
  let P : ℝ × E → ℝ × E := fun z => (F z,z.2)
  have hP : ContDiffAt ℝ 1 P (a,x) := h.prodMk contDiffAt_snd
  let k := hP.localInverse hL one_ne_zero
  let u := ContDiffAt.toOpenPartialHomeomorph P hP hL one_ne_zero
  have he : (a,x) ∈ u.source := hP.mem_toOpenPartialHomeomorph_source hL one_ne_zero
  refine ⟨fun z => (k z).1,(hP.to_localInverse hL one_ne_zero).fst,?_⟩
  filter_upwards [u.open_source.mem_nhds he] with z hz
  exact congrArg Prod.fst (u.left_inv hz)

end

omit [IsManifold (𝓡 n) ∞ M] in
theorem local_time_inverse (F : ℝ × M → ℝ) (a : ℝ) (x : M)
    (h : ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓡 n)) 𝓘(ℝ, ℝ) 1 F)
    {v : ℝ} (hv : v ≠ 0) (hd : HasDerivAt (fun s => F (s,x)) v a) :
    ∃ G : ℝ × M → ℝ, ContMDiffAt ((𝓘(ℝ, ℝ)).prod (𝓡 n)) 𝓘(ℝ, ℝ) 1 G (F (a,x),x) ∧
      ∀ᶠ z : ℝ × M in 𝓝 (a,x), G (F z,z.2) = z.1 := by
  let E := EuclideanSpace ℝ (Fin n)
  let e := extChartAt (𝓡 n) x
  have D : ContMDiffAt 𝓘(ℝ,E) (𝓡 n) 1 e.symm (e x) :=
    (contMDiffWithinAt_extChartAt_symm_target_self x).contMDiffAt (extChartAt_target_mem_nhds x)
  have L : e.symm (e x) = x := extChartAt_to_inv x
  let P (z : ℝ × E) := F (z.1,e.symm z.2)
  have p : ContDiffAt ℝ 1 P (a,e x) := by
    have fst : ContMDiffAt 𝓘(ℝ,ℝ × E) 𝓘(ℝ,ℝ) 1 Prod.fst (a,e x) := contDiffAt_fst.contMDiffAt
    have snd : ContMDiffAt 𝓘(ℝ,ℝ × E) 𝓘(ℝ,E) 1 Prod.snd (a,e x) := contDiffAt_snd.contMDiffAt
    exact ((h _).comp _ (fst.prodMk (D.comp_of_eq snd rfl))).contDiffAt
  have d : HasDerivAt (fun s => P (s,e x)) v a := by simpa only [P,L] using hd
  obtain ⟨G,hG,k⟩ := shear_inverse p hv d
  have A (t : ℝ) : ContMDiffAt ((𝓘(ℝ, ℝ)).prod (𝓡 n)) 𝓘(ℝ,ℝ × E) 1
      (fun z : ℝ × M => (z.1,e z.2)) (t,x) :=
    contMDiffAt_fst.prodMk_space (contMDiffAt_extChartAt.comp (t,x) contMDiffAt_snd)
  have hG' : ContDiffAt ℝ 1 G (F (a,x),e x) := by simpa only [P,L] using hG
  refine ⟨fun z => G (z.1,e z.2),hG'.contMDiffAt.comp_of_eq (A (F (a,x))) rfl,?_⟩
  filter_upwards [(A a).continuousAt.eventually k, (continuous_snd.tendsto (a,x)).eventually
    (show ∀ᶠ y in 𝓝 x, y ∈ e.source from extChartAt_source_mem_nhds x)] with z hz hmem
  change G (F (z.1,e.symm (e z.2)),e z.2) = z.1 at hz
  rwa [e.left_inv hmem] at hz

omit [IsManifold (𝓡 n) ∞ M] in
theorem OrbitLift.Inverse.smooth {Ψ : Flow ℝ M} {q : M → Circle200}
    {A : OrbitLift Ψ q} (T : A.Inverse)
    (hΨ : ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓡 n)) (𝓡 n) 1 (fun p : ℝ × M => Ψ p.1 p.2))
    (hq : ∀ x, ContMDiffAt (𝓡 n) 𝓘(ℝ,ℝ) 1 (turn q x) x)
    {v : M → ℝ} (hn : ∀ x, v x ≠ 0) (hd : ∀ x, HasDerivAt (fun s => A.step s x) (v x) 0) :
    ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓡 n)) 𝓘(ℝ,ℝ) 1 (fun p : ℝ × M => T.time p.1 p.2) := by
  rintro ⟨t,x⟩
  let a := T.time t x
  obtain ⟨G,B,L⟩ := local_time_inverse _ a x (A.smooth hΨ hq) (hn _) (A.at_time v hd a x)
  change ContMDiffAt _ _ 1 G (A.step (T.time t x) x,x) at B
  rw [T.rt] at B
  apply B.congr_of_eventuallyEq
  have H : Tendsto (fun p : ℝ × M => (T.time p.1 p.2,p.2)) (𝓝 (t,x)) (𝓝 (a,x)) :=
    (T.cont.prodMk continuous_snd).continuousAt
  filter_upwards [H.eventually L] with z hz
  change G (A.step (T.time z.1 z.2) z.2,z.2) = T.time z.1 z.2 at hz
  rw [T.rt] at hz
  exact hz.symm

def CircleMotion.COne (n : ℕ) {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] (B : CircleMotion X) : Prop :=
  (∀ x, ContMDiffAt (𝓡 n) 𝓘(ℝ,ℝ) 1 (turn B.phase x) x) ∧
  ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓡 n)) (𝓡 n) 1 (fun p : ℝ × X => B.act p.1 p.2)

omit [IsManifold (𝓡 n) ∞ M] in
theorem translate_smooth {p : M → Circle200} (hp : Continuous p)
    (h : ∀ x, ContMDiffAt (𝓡 n) 𝓘(ℝ,ℝ) 1 (turn p x) x)
    {f : M → ℝ} (hf : ContMDiff (𝓡 n) 𝓘(ℝ,ℝ) 1 f) :
    ∀ x, ContMDiffAt (𝓡 n) 𝓘(ℝ,ℝ) 1 (turn (fun z => p z + (f z : Circle200)) x) x := by
  intro x
  exact (((h x).add (hf x)).sub (contMDiffAt_const (c := f x))).congr_of_eventuallyEq
    (turn_shift hp hf.continuous x)

theorem transverse_motion [CompactSpace M] {p : M → Circle200} (hp : Continuous p)
    (Ψ : Flow ℝ M)
    (hΨ : ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓡 n)) (𝓡 n) 1 (fun z : ℝ × M => Ψ z.1 z.2))
    (hm : ∀ x, p (Ψ 1 x) ≠ p x) :
    ∃ B : CircleMotion M, SameClass p B.phase ∧ B.COne n := by
  obtain ⟨g,hg,hq,move⟩ := smooth_moved_phase (n:=n) hp (Ψ 1) (Ψ.continuous continuous_const continuous_id) hm
  let q := fun x => p x + (g x : Circle200)
  have cq : Continuous q := hp.add ((AddCircle.continuous_mk' 200).comp hg)
  obtain ⟨A⟩ := orbitLift_nonempty Ψ q cq
  obtain ⟨f,hf,v,hv,hn,hd⟩ := A.regularize hΨ hq move
  obtain ⟨T⟩ := (A.shift f hf.continuous).inverse_nonempty hv hn hd
  let c := fun x => q x + (f x : Circle200)
  have cc : Continuous c := cq.add ((AddCircle.continuous_mk' 200).comp hf.continuous)
  have hc := translate_smooth cq hq hf
  refine ⟨T.motion cc,?_,hc,?_⟩
  · refine ⟨fun z => p z.2 + ((z.1 * (g z.2 + f z.2) : ℝ) : Circle200), ?_, ?_, ?_⟩
    · exact (hp.comp continuous_snd).add ((AddCircle.continuous_mk' 200).comp
        (continuous_fst.mul ((hg.add hf.continuous).comp continuous_snd)))
    · intro x; simp
    intro x
    change p x + (((1:ℝ) * (g x + f x) : ℝ) : Circle200) = (p x + (g x : Circle200)) + (f x : Circle200)
    rw [one_mul,AddCircle.coe_add,add_assoc]
  exact hΨ.comp ((T.smooth hΨ hc hn hd).prodMk contMDiff_snd)

/-! ## Regular level charts -/

/-- Coordinate space for a level of a real function. -/
abbrev Coord (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {d : ℕ}

theorem split_scalar (D : Coord (d+1) →L[ℝ] ℝ)
    (h : ∃ v, D v = 1) :
    ∃ K : Coord (d+1) →L[ℝ] Coord d, ∃ L : Coord (d+1) ≃L[ℝ] ℝ × Coord d,
      D.prod K = L.toContinuousLinearMap := by
  obtain ⟨v,hv⟩ := h
  let F := D.toLinearMap
  have S : LinearMap.range F = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro t
    exact ⟨t • v,by change D (t • v) = t; rw [map_smul,hv,smul_eq_mul,mul_one]⟩
  have dim : Module.finrank ℝ (LinearMap.ker F) = Module.finrank ℝ (Coord d) := by
    have w := F.finrank_range_add_finrank_ker
    rw [S,finrank_top,Module.finrank_self,finrank_euclideanSpace_fin] at w
    rw [finrank_euclideanSpace_fin]
    omega
  let k := LinearEquiv.ofFinrankEq _ _ dim
  obtain ⟨g,hg⟩ := LinearMap.exists_extend k.toLinearMap
  let K := g.toContinuousLinearMap
  have I : Function.Injective (D.prod K) := by
    intro x y e
    have X : D (x-y) = 0 := by
      rw [map_sub]
      exact sub_eq_zero.mpr (congrArg Prod.fst e)
    have Y : g (x-y) = 0 := by
      rw [map_sub]
      exact sub_eq_zero.mpr (congrArg Prod.snd e)
    let z : LinearMap.ker F := ⟨x-y,X⟩
    have Z : k z = 0 := by
      change k.toLinearMap z = 0
      rw [← hg]
      exact Y
    have h0 := k.injective (Z.trans (map_zero k).symm)
    exact sub_eq_zero.mp (congrArg Subtype.val h0)
  have hr : Module.finrank ℝ (Coord (d+1)) = Module.finrank ℝ (ℝ × Coord d) := by
    rw [Module.finrank_prod,Module.finrank_self,finrank_euclideanSpace_fin,finrank_euclideanSpace_fin,add_comm]
  let r := LinearEquiv.ofInjectiveOfFinrankEq (D.prod K).toLinearMap I hr
  exact ⟨K,r.toContinuousLinearEquiv,rfl⟩

theorem split_germ {F : Coord (d+1) → ℝ} {a : Coord (d+1)}
    (h : ContDiffAt ℝ 1 F a) (h0 : F a = 0) (hv : ∃ v, fderiv ℝ F a v = 1) :
    ∃ K : Coord (d+1) →L[ℝ] Coord d, ∃ G : Coord d → Coord (d+1),
      ContDiffAt ℝ 1 G (K a) ∧ G (K a) = a ∧
      (∀ᶠ z in 𝓝 a, F z = 0 → G (K z) = z) ∧
      (∀ᶠ y in 𝓝 (K a), F (G y) = 0 ∧ K (G y) = y) := by
  obtain ⟨K,L,e⟩ := split_scalar _ hv
  let P := fun z => (F z,K z)
  have D : HasFDerivAt P L.toContinuousLinearMap a := by
    rw [← e]
    exact (h.differentiableAt one_ne_zero).hasFDerivAt.prodMk K.hasFDerivAt
  have H : ContDiffAt ℝ 1 P a := h.prodMk K.contDiff.contDiffAt
  let U := ContDiffAt.toOpenPartialHomeomorph P H D one_ne_zero
  have A : a ∈ U.source := H.mem_toOpenPartialHomeomorph_source D one_ne_zero
  let i : Coord d → ℝ × Coord d := fun y => (0,y)
  have B : i (K a) = P a := by simp [i,P,h0]
  have C : ContDiffAt ℝ 1 i (K a) := contDiffAt_const.prodMk contDiffAt_id
  refine ⟨K,U.symm ∘ i,?_,?_,?_,?_⟩
  · have W : ContDiffAt ℝ 1 U.symm (i (K a)) := B.symm ▸ H.to_localInverse D one_ne_zero
    exact W.comp _ C
  · exact (congrArg U.symm B).trans (U.left_inv A)
  · filter_upwards [U.open_source.mem_nhds A] with z hz e0
    have J : i (K z) = U z := by change ((0:ℝ),K z) = (F z,K z); rw [e0]
    exact (congrArg U.symm J).trans (U.left_inv hz)
  have Z : i (K a) ∈ U.target := B.symm ▸ U.map_source A
  filter_upwards [C.continuousAt.eventually (U.open_target.mem_nhds Z)] with y hy
  exact ⟨congrArg Prod.fst (U.right_inv hy),congrArg Prod.snd (U.right_inv hy)⟩

/-- A parametrization of a slice and an ambient coordinate map, as germs. -/
def SliceAt (d : ℕ) {W : Type*} [TopologicalSpace W] [ChartedSpace (Coord (d+1)) W]
    (S : Set W) (x : W) : Prop :=
  ∃ p : W → Coord d, ∃ g : Coord d → W,
    ContMDiffAt (𝓡 (d+1)) (𝓡 d) 1 p x ∧
    ContMDiffAt (𝓡 d) (𝓡 (d+1)) 1 g (p x) ∧
    g (p x) = x ∧ (∀ᶠ z in 𝓝 x, z ∈ S → g (p z) = z) ∧
    (∀ᶠ y in 𝓝 (p x), g y ∈ S ∧ p (g y) = y)

variable {W : Type u} [TopologicalSpace W] [ChartedSpace (Coord (d+1)) W]

theorem transverse_coordinate {x : W} {f : W → ℝ}
    (hf : ContMDiffAt (𝓡 (d+1)) 𝓘(ℝ,ℝ) 1 f x)
    (γ : ℝ → W) (hγ : ContMDiffAt 𝓘(ℝ,ℝ) (𝓡 (d+1)) 1 γ 0)
    (h0 : γ 0 = x) (h1 : HasDerivAt (f ∘ γ) 1 0) :
    let e := extChartAt (𝓡 (d+1)) x
    ∃ v, fderiv ℝ (f ∘ e.symm) (e x) v = 1 := by
  let e := extChartAt (𝓡 (d+1)) x
  have he : ContMDiffAt (𝓡 (d+1)) (𝓡 (d+1)) 1 (fun y : W => e y) x := contMDiffAt_extChartAt
  have D : ContMDiffAt (𝓡 (d+1)) (𝓡 (d+1)) 1 e.symm (e x) :=
    (contMDiffWithinAt_extChartAt_symm_target_self x).contMDiffAt (extChartAt_target_mem_nhds x)
  have L : e.symm (e x) = x := extChartAt_to_inv x
  have A := ((he.comp_of_eq hγ h0).contDiffAt.differentiableAt one_ne_zero).hasDerivAt
  have B := ((hf.comp_of_eq D L).contDiffAt.differentiableAt one_ne_zero).hasFDerivAt
  have e0 : (e ∘ γ) 0 = e x := by simp [h0]
  rw [← e0] at B
  have R := B.comp_hasDerivAt 0 A
  rw [e0] at R
  refine ⟨_, R.unique ?_⟩
  apply h1.congr_of_eventuallyEq
  have c : Tendsto γ (𝓝 0) (𝓝 x) := h0 ▸ hγ.continuousAt
  filter_upwards [c.eventually (show ∀ᶠ y in 𝓝 x, y ∈ e.source from extChartAt_source_mem_nhds x)] with t ht
  dsimp only [Function.comp_apply]
  rw [e.left_inv ht]

theorem slice_at_of_transverse {x : W} {f : W → ℝ} (hx : f x = 0)
    (hf : ContMDiffAt (𝓡 (d+1)) 𝓘(ℝ,ℝ) 1 f x)
    (γ : ℝ → W) (hγ : ContMDiffAt 𝓘(ℝ,ℝ) (𝓡 (d+1)) 1 γ 0)
    (h0 : γ 0 = x) (h1 : HasDerivAt (f ∘ γ) 1 0) :
    SliceAt d {z | f z = 0} x := by
  let e := extChartAt (𝓡 (d+1)) x
  have he : ContMDiffAt (𝓡 (d+1)) (𝓡 (d+1)) 1 (fun y : W => e y) x := contMDiffAt_extChartAt
  have D : ContMDiffAt (𝓡 (d+1)) (𝓡 (d+1)) 1 e.symm (e x) :=
    (contMDiffWithinAt_extChartAt_symm_target_self x).contMDiffAt (extChartAt_target_mem_nhds x)
  have L : e.symm (e x) = x := extChartAt_to_inv x
  have J : (f ∘ e.symm) (e x) = 0 := (congrArg f L).trans hx
  obtain ⟨K,G,hG,G0,Q,B⟩ := split_germ (hf.comp_of_eq D L).contDiffAt J
    (transverse_coordinate hf γ hγ h0 h1)
  refine ⟨K ∘ e,e.symm ∘ G,K.contDiff.contMDiff.contMDiffAt.comp _ he,
    D.comp_of_eq hG.contMDiffAt G0, (congrArg e.symm G0).trans L,?_,?_⟩
  · filter_upwards [he.continuousAt.eventually Q,show e.source ∈ 𝓝 x from extChartAt_source_mem_nhds x] with z hz hs fz
    have c : (f ∘ e.symm) (e z) = 0 := (congrArg f (e.left_inv hs)).trans fz
    exact (congrArg e.symm (hz c)).trans (e.left_inv hs)
  have CG : Tendsto G (𝓝 (K (e x))) (𝓝 (e x)) := by simpa only [ContinuousAt,G0] using hG.continuousAt
  filter_upwards [B,CG.eventually (show ∀ᶠ z in 𝓝 (e x), z ∈ e.target from extChartAt_target_mem_nhds x)] with y hy ht
  exact ⟨hy.1,(congrArg K (e.right_inv ht)).trans hy.2⟩

variable {Y : Type v} [TopologicalSpace Y]

theorem open_cut {p : X → Y} {s : Set X} {t : Set Y} (hs : IsOpen s) (ht : IsOpen t)
    (h : ∀ x ∈ s, ContinuousAt p x) : IsOpen (s ∩ p ⁻¹' t) := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  exact inter_mem (hs.mem_nhds hx.1) ((h x hx.1) (ht.mem_nhds hx.2))

theorem chart_of_germs {p : X → Y} {g : Y → X} {x : X}
    (S : X → Prop) (T : Y → Prop)
    (h : ∀ᶠ z in 𝓝 x, ContinuousAt p z ∧ g (p z) = z ∧ S z)
    (k : ∀ᶠ y in 𝓝 (p x), ContinuousAt g y ∧ p (g y) = y ∧ T y) :
    ∃ e : OpenPartialHomeomorph X Y, x ∈ e.source ∧ (⇑e) = p ∧ (⇑e.symm) = g ∧
      (∀ z ∈ e.source, S z) ∧ (∀ y ∈ e.target, T y) := by
  let A := {z | ContinuousAt p z ∧ g (p z) = z ∧ S z}
  let B := {y | ContinuousAt g y ∧ p (g y) = y ∧ T y}
  let a := interior A
  let b := interior B
  have H : a ⊆ A := interior_subset
  have K : b ⊆ B := interior_subset
  let E : PartialEquiv X Y :=
    ⟨p,g,a ∩ p ⁻¹' b,b ∩ g ⁻¹' a,
      fun w hw => ⟨hw.2,show g (p w) ∈ a from (H hw.1).2.1.symm ▸ hw.1⟩,
      fun w hw => ⟨hw.2,show p (g w) ∈ b from (K hw.1).2.1.symm ▸ hw.1⟩,
      fun _ hw => (H hw.1).2.1, fun _ hw => (K hw.1).2.1⟩
  let F : PartialHomeomorph X Y := ⟨E,fun _ hw => (H hw.1).1.continuousWithinAt,
    fun _ hw => (K hw.1).1.continuousWithinAt⟩
  let e : OpenPartialHomeomorph X Y :=
    ⟨F,open_cut isOpen_interior isOpen_interior (fun _ hw => (H hw).1),
       open_cut isOpen_interior isOpen_interior (fun _ hw => (K hw).1)⟩
  exact ⟨e,⟨mem_interior_iff_mem_nhds.mpr h,mem_interior_iff_mem_nhds.mpr k⟩,rfl,rfl,
    fun _ hw => (H hw.1).2.2,fun _ hw => (K hw.1).2.2⟩

variable {S : Set W}

def SliceChart (d : ℕ) {W : Type*} [TopologicalSpace W] [ChartedSpace (Coord (d+1)) W]
    {S : Set W} (e : OpenPartialHomeomorph (↥S) (Coord d)) : Prop :=
  ∃ p : W → Coord d, (∀ z, e z = p z.val) ∧
    (∀ z ∈ e.source, ContMDiffAt (𝓡 (d+1)) (𝓡 d) 1 p z.val) ∧
    ∀ y ∈ e.target, ContMDiffAt (𝓡 d) (𝓡 (d+1)) 1 (Subtype.val ∘ e.symm) y

section
variable [IsManifold (𝓡 (d+1)) 1 W]

theorem SliceAt.chart (x : ↥S) (h : SliceAt d S x.val) :
    ∃ e : OpenPartialHomeomorph (↥S) (Coord d), x ∈ e.source ∧ SliceChart d e := by
  classical
  obtain ⟨p,g,hp,hg,_,L,R⟩ := h
  let f := fun z : ↥S => p z.val
  let j : Coord d → ↥S := fun y => if e : g y ∈ S then ⟨g y,e⟩ else x
  have w (y : Coord d) (e : g y ∈ S) : (j y).val = g y := by simp [j,e]
  let A := fun z : ↥S => ContMDiffAt (𝓡 (d+1)) (𝓡 d) 1 p z.val
  let B := fun y => ContMDiffAt (𝓡 d) (𝓡 (d+1)) 1 (Subtype.val ∘ j) y
  have V : ∀ᶠ y in 𝓝 (p x.val), (j y).val = g y := R.mono (fun y hy => w y hy.1)
  have U : ∀ᶠ z in 𝓝 x, ContinuousAt f z ∧ j (f z) = z ∧ A z := by
    have K := (contMDiffAt_iff_contMDiffAt_nhds (by simp)).mp hp
    have C : Tendsto (@Subtype.val W (· ∈ S)) (𝓝 x) (𝓝 x.val) := continuous_subtype_val.continuousAt
    filter_upwards [C.eventually L,C.eventually K] with z hz hz'
    have e : g (f z) = z.val := hz z.property
    exact ⟨hz'.continuousAt.comp continuous_subtype_val.continuousAt,
      Subtype.ext ((w _ (e.symm ▸ z.property)).trans e),hz'⟩
  have J : ∀ᶠ y in 𝓝 (f x), ContinuousAt j y ∧ f (j y) = y ∧ B y := by
    have H : B (p x.val) := hg.congr_of_eventuallyEq V
    have K := (contMDiffAt_iff_contMDiffAt_nhds (by simp)).mp H
    filter_upwards [K,V,R] with y hy e hy'
    exact ⟨Topology.IsInducing.subtypeVal.continuousAt_iff.mpr hy.continuousAt,
      (congrArg p e).trans hy'.2,hy⟩
  obtain ⟨e,hx,he,hj,u,v⟩ := chart_of_germs A B U J
  refine ⟨e,hx,p,fun z => congr_fun he z,u,?_⟩
  rw [hj]
  exact v

end

theorem SliceChart.compatible {e f : OpenPartialHomeomorph (↥S) (Coord d)}
    (he : SliceChart d e) (hf : SliceChart d f)
    {x : Coord d} (hx : x ∈ e.target) (hy : e.symm x ∈ f.source) :
    ContDiffAt ℝ 1 (fun y => f (e.symm y)) x := by
  obtain ⟨_,_,_,E⟩ := he
  obtain ⟨p,hp,H,_⟩ := hf
  have r := ((H _ hy).comp_of_eq (E _ hx) rfl).contDiffAt
  simpa only [hp, Function.comp_def] using r

theorem SliceChart.manifold [ChartedSpace (Coord d) (↥S)]
    (good : ∀ e ∈ atlas (Coord d) (↥S), SliceChart d e) :
    IsManifold (𝓡 d) 1 (↥S) := by
  apply isManifold_of_contDiffOn
  intro e f he hf x hx
  have h : x ∈ e.target ∧ e.symm x ∈ f.source := hx.1
  exact ((good _ he).compatible (good _ hf) h.1 h.2).contDiffWithinAt

theorem SliceChart.restrict_map [ChartedSpace (Coord d) (↥S)]
    (good : ∀ e ∈ atlas (Coord d) (↥S), SliceChart d e)
    {f : ↥S → ↥S} (hc : Continuous f) (g : W → W)
    (hg : ContMDiff (𝓡 (d+1)) (𝓡 (d+1)) 1 g) (h : ∀ z, (f z).val = g z.val) :
    ContMDiff (𝓡 d) (𝓡 d) 1 f := by
  intro x
  apply contMDiffAt_iff.mpr
  refine ⟨hc.continuousAt,?_⟩
  let e := chartAt (Coord d) x
  let b := chartAt (Coord d) (f x)
  obtain ⟨_,_,_,I⟩ := good e (chart_mem_atlas _ _)
  obtain ⟨p,hp,P,_⟩ := good b (chart_mem_atlas _ _)
  have hx : x ∈ e.source := mem_chart_source _ _
  have hy : f x ∈ b.source := mem_chart_source _ _
  have J := I (e x) (e.map_source hx)
  have G := (hg _).comp (e x) J
  have E : (g ∘ (Subtype.val ∘ e.symm)) (e x) = (f x).val := by
    simp only [Function.comp_apply,e.left_inv hx,h]
  have D := ((P _ hy).comp_of_eq G E).contDiffAt
  have V : ContDiffAt ℝ 1 (fun t => b (f (e.symm t))) (e x) := by
    simpa only [hp,h,Function.comp_def] using D
  exact V.contDiffWithinAt

section
variable [IsManifold (𝓡 (d+1)) 1 W]

theorem slice_atlas (hs : ∀ z ∈ S, SliceAt d S z) :
    ∃ (_ : ChartedSpace (Coord d) (↥S)), IsManifold (𝓡 d) 1 (↥S) ∧
      ∀ e ∈ atlas (Coord d) (↥S), SliceChart d e := by
  choose e he h using fun z : ↥S => (hs z.val z.property).chart z
  let A : ChartedSpace (Coord d) (↥S) := ⟨range e,e,he,fun z => mem_range_self z⟩
  let _ := A
  have H : ∀ c ∈ atlas (Coord d) (↥S), SliceChart d c := by
    rintro _ ⟨z,rfl⟩
    exact h z
  exact ⟨A,SliceChart.manifold H,H⟩

end

theorem CircleMotion.COne.level {B : CircleMotion W} (h : B.COne (d+1)) :
    ∀ z ∈ {w : W | B.phase w = 0}, SliceAt d {w : W | B.phase w = 0} z := by
  intro z hz
  have L : {w : W | B.phase w = 0} = {w | turn B.phase z w = 0} := by
    ext w
    have h0 : B.phase z = 0 := hz
    change B.phase w = 0 ↔ turn B.phase z w = 0
    constructor
    · intro hw
      rw [turn,hw,h0,sub_zero,← AddCircle.coe_zero (200:ℝ)]
      exact liftShort_coe (by norm_num)
    intro hw
    have E := coe_liftShort (B.phase w - B.phase z)
    rw [show liftShort (B.phase w - B.phase z) = 0 from hw,AddCircle.coe_zero,h0,sub_zero] at E
    exact E.symm
  let γ := fun t => B.act t z
  have H : ContMDiff 𝓘(ℝ,ℝ) (𝓡 (d+1)) 1 γ := h.2.comp (contMDiff_id.prodMk contMDiff_const)
  have A : HasDerivAt (turn B.phase z ∘ γ) 1 0 := by
    apply (hasDerivAt_id' (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) (by norm_num : (0:ℝ)<80)] with t ht
    have a : |t| < 80 := by simpa [Metric.mem_ball] using ht
    change liftShort (B.phase (B.act t z) - B.phase z) = t
    rw [B.move,add_sub_cancel_right,liftShort_coe a.le]
  rw [L]
  exact slice_at_of_transverse (turn_self B.phase z) (h.1 z) γ (H 0) (by simp [γ,B.act.map_zero]) A

/-- The global Poincaré return is a C¹ diffeomorphism in some C¹ atlas. -/
def COneReturn (d : ℕ) {Y : Type*} [TopologicalSpace Y] (s : Y ≃ₜ Y) : Prop :=
  ∃ (_ : ChartedSpace (Coord d) Y), IsManifold (𝓡 d) 1 Y ∧
    ContMDiff (𝓡 d) (𝓡 d) 1 s ∧ ContMDiff (𝓡 d) (𝓡 d) 1 s.symm

/-- No such diffeomorphism can be related to the given topological map. -/
def NoCOneReturn (d : ℕ) (τ : X → X) : Prop :=
  ∀ (Y : Type u) [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
      [SecondCountableTopology Y] (s : Y ≃ₜ Y), COneReturn d s →
        ¬ CircleMotion.Related τ s

section
variable [IsManifold (𝓡 (d+1)) 1 W]

theorem CircleMotion.COne.return_map {B : CircleMotion W} (h : B.COne (d+1)) :
    COneReturn d B.returnHomeomorph := by
  obtain ⟨a,i,H⟩ := slice_atlas h.level
  refine ⟨a,i,?_,?_⟩
  · exact SliceChart.restrict_map H B.returnHomeomorph.continuous (B.act 200)
      (h.2.comp (contMDiff_const.prodMk contMDiff_id)) (fun _ => rfl)
  exact SliceChart.restrict_map H B.returnHomeomorph.symm.continuous (B.act (-200))
    (h.2.comp (contMDiff_const.prodMk contMDiff_id)) (fun _ => rfl)

end

/-! ## Consequences for a single time map -/

theorem motion_of_time_map [CompactSpace M] {p : M → Circle200} (hp : Continuous p)
    (Ψ : Flow ℝ M)
    (hΨ : ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓡 n)) (𝓡 n) 1 (fun z : ℝ × M => Ψ z.1 z.2))
    (T : ℝ) (hm : ∀ x, p (Ψ T x) ≠ p x) :
    ∃ B : CircleMotion M, SameClass p B.phase ∧ B.COne n := by
  let Φ : Flow ℝ M := ⟨fun t x => Ψ (T*t) x,
    Ψ.continuous (continuous_const.mul continuous_fst) continuous_snd,
    fun t s x => by rw [mul_add,Ψ.map_add],fun x => by simp [Ψ.map_zero]⟩
  have D : ContDiff ℝ 1 (fun t : ℝ => T*t) := contDiff_const.mul contDiff_id
  have H : ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓡 n)) (𝓡 n) 1 (fun z : ℝ × M => Φ z.1 z.2) :=
    hΨ.comp ((D.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  refine transverse_motion hp Φ H (fun x => ?_)
  change p (Ψ (T*1) x) ≠ _
  simpa using hm x

namespace Involution
variable (J : Involution X) [CompactSpace X] [T2Space X] [SecondCountableTopology X]

theorem forced_phase_return [ChartedSpace (Coord (d+1)) J.Torus]
    [IsManifold (𝓡 (d+1)) ∞ J.Torus]
    (ob : NoCOneReturn d J.flip) (Ψ : Flow ℝ J.Torus)
    (hΨ : ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓡 (d+1))) (𝓡 (d+1)) 1 (fun z : ℝ × J.Torus => Ψ z.1 z.2))
    (T : ℝ) : ∃ x, J.phase (Ψ T x) = J.phase x := by
  let _ := @TopologicalSpace.metrizableSpaceMetric J.Torus _ J.metrizable
  by_contra! H
  obtain ⟨B,⟨V,hV,h0,h1⟩,hB⟩ := motion_of_time_map J.phase_continuous Ψ hΨ T H
  let _ : IsManifold (𝓡 (d+1)) 1 J.Torus := IsManifold.of_le (n := ∞) (by simp)
  have cls : IsClosed {x | B.phase x = 0} := isClosed_eq B.cont continuous_const
  let _ : CompactSpace B.Fiber := isCompact_iff_compactSpace.mp cls.isCompact
  exact ob B.Fiber B.returnHomeomorph hB.return_map (J.monodromy_related B V hV h0 h1)

theorem separation_of_obstruction [ChartedSpace (Coord (d+1)) J.Torus]
    [IsManifold (𝓡 (d+1)) ∞ J.Torus] (ob : NoCOneReturn d J.flip) :
    let _ := @TopologicalSpace.metrizableSpaceMetric J.Torus _ J.metrizable
    ∃ ε : ℝ, 0 < ε ∧ ∀ Ψ : Flow ℝ J.Torus,
      ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓡 (d+1))) (𝓡 (d+1)) 1 (fun p : ℝ × J.Torus => Ψ p.1 p.2) →
        ∀ T : ℝ, ∃ x, ε ≤ dist (J.flow 25 x) (Ψ T x) := by
  let _ := @TopologicalSpace.metrizableSpaceMetric J.Torus _ J.metrizable
  have move (x : J.Torus) : J.phase (J.flow 25 x) ≠ J.phase x := by
    intro h
    rw [phase_translate, show (4:ℝ) * 25 = 100 by norm_num] at h
    exact half_nonzero (add_right_cancel (h.trans (zero_add _).symm))
  have dc : Continuous (fun x : J.Torus => dist (J.phase (J.flow 25 x)) (J.phase x)) :=
    (J.phase_continuous.comp (J.flow.continuous continuous_const continuous_id)).dist J.phase_continuous
  obtain ⟨δ,hδ,H⟩ := isCompact_univ.exists_forall_le' dc.continuousOn
    (a := (0:ℝ)) (fun x _ => dist_pos.mpr (move x))
  obtain ⟨ε,hε,P⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous J.phase_continuous) δ hδ
  refine ⟨ε,hε,fun Ψ hΨ T => ?_⟩
  obtain ⟨x,hx⟩ := J.forced_phase_return ob Ψ hΨ T
  refine ⟨x,le_of_not_gt fun h => ?_⟩
  have E := P h
  rw [hx] at E
  exact (H x (mem_univ x)).not_gt E

theorem refutation_direct [ChartedSpace (Coord (d+1)) J.Torus]
    [IsManifold (𝓡 (d+1)) ∞ J.Torus] (ob : NoCOneReturn d J.flip) :
    ¬ (∀ (n : ℕ) (M : Type u) [MetricSpace M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (Φ : Flow ℝ M) (ε : ℝ), 0 < ε →
    ∃ Ψ : Flow ℝ M,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) 1
        (fun p : ℝ × M => Ψ p.1 p.2) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x : M, dist (Φ t x) (Ψ t x) < ε) := by
  let _ := @TopologicalSpace.metrizableSpaceMetric J.Torus _ J.metrizable
  obtain ⟨ε,hε,E⟩ := J.separation_of_obstruction ob
  let Φ : Flow ℝ J.Torus := ⟨fun t x => J.flow (25*t) x,
    J.flow.continuous ((continuous_const (y := (25:ℝ))).mul continuous_fst) continuous_snd,
    fun t s x => by rw [mul_add,J.flow.map_add],fun x => by simp [J.flow.map_zero]⟩
  intro h
  obtain ⟨Ψ,hΨ,H⟩ := h (d+1) J.Torus Φ ε hε
  obtain ⟨x,hx⟩ := E Ψ hΨ 1
  have w := H 1 (right_mem_Icc.mpr zero_le_one) x
  change dist (J.flow (25*1) x) (Ψ 1 x) < ε at w
  rw [mul_one] at w
  exact hx.not_gt w

end Involution
end PhaseObstruction
end

/-! ## Integer cubical cochains and homotopy invariance -/

open scoped unitInterval
noncomputable section
namespace PhaseObstruction
namespace Cubical
universe u v w
variable {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]
  {Z : Type w} [TopologicalSpace Z]

abbrev Edge (X : Type*) [TopologicalSpace X] := C(I, X)
abbrev Square (X : Type*) [TopologicalSpace X] := C(I × I, X)
abbrev Box3 (X : Type*) [TopologicalSpace X] := C(I × I × I, X)
abbrev Box4 (X : Type*) [TopologicalSpace X] := C(I × I × I × I, X)

def d1 (a : Edge X → ℤ) (s : Square X) : ℤ :=
  a ⟨fun u => s (1,u), by fun_prop⟩ - a ⟨fun u => s (0,u), by fun_prop⟩ -
  a ⟨fun t => s (t,1), by fun_prop⟩ + a ⟨fun t => s (t,0), by fun_prop⟩

def d2 (a : Square X → ℤ) (s : Box3 X) : ℤ :=
  a ⟨fun u => s (1,u.1,u.2), by fun_prop⟩ - a ⟨fun u => s (0,u.1,u.2), by fun_prop⟩ -
  a ⟨fun u => s (u.1,1,u.2), by fun_prop⟩ + a ⟨fun u => s (u.1,0,u.2), by fun_prop⟩ +
  a ⟨fun u => s (u.1,u.2,1), by fun_prop⟩ - a ⟨fun u => s (u.1,u.2,0), by fun_prop⟩

def N1 (X : Type*) [TopologicalSpace X] : Submodule ℤ (Edge X → ℤ) where
  carrier := {a | ∀ x, a (ContinuousMap.const I x) = 0}
  zero_mem' _ := rfl
  add_mem' := fun {a b} ha hb x => by simp [ha x,hb x]
  smul_mem' := fun m a ha x => by simp [ha x]

def r1 (e : Edge X) : Square X := ⟨fun u => e u.1, by fun_prop⟩
def r2 (e : Edge X) : Square X := ⟨fun u => e u.2, by fun_prop⟩

theorem d2_add (a b : Square X → ℤ) (s : Box3 X) :
    d2 (a+b) s = d2 a s + d2 b s := by
  simp only [d2,Pi.add_apply]
  abel

theorem d2_smul (n : ℤ) (a : Square X → ℤ) (s : Box3 X) :
    d2 (n • a) s = n * d2 a s := by
  simp only [d2, Pi.smul_apply, smul_eq_mul]
  ring

def Z2 (X : Type*) [TopologicalSpace X] : Submodule ℤ (Square X → ℤ) where
  carrier := {a | (∀ e, a (r1 e) = 0) ∧ (∀ e, a (r2 e) = 0) ∧ (∀ s, d2 a s = 0)}
  zero_mem' := ⟨fun _ => rfl,fun _ => rfl,fun _ => by simp [d2]⟩
  add_mem' := fun {a b} ha hb =>
    ⟨fun e => by simp [ha.1 e,hb.1 e], fun e => by simp [ha.2.1 e,hb.2.1 e],
      fun s => by rw [d2_add,ha.2.2 s,hb.2.2 s,add_zero]⟩
  smul_mem' := fun m a ha =>
    ⟨fun e => by simp [ha.1 e],fun e => by simp [ha.2.1 e],
      fun s => by rw [d2_smul,ha.2.2 s,mul_zero]⟩

theorem d2_d1 (a : Edge X → ℤ) (s : Box3 X) : d2 (d1 a) s = 0 := by
  simp only [d2,d1,ContinuousMap.coe_mk]
  abel

theorem d1_mem (a : N1 X) : d1 a.val ∈ Z2 X := by
  refine ⟨fun e => ?_, fun e => ?_, d2_d1 _⟩
  · change a.val (ContinuousMap.const I (e 1)) - a.val (ContinuousMap.const I (e 0)) -
      a.val e + a.val e = 0
    rw [a.property (e 1),a.property (e 0)]
    abel
  change a.val e - a.val e - a.val (ContinuousMap.const I (e 1)) +
    a.val (ContinuousMap.const I (e 0)) = 0
  rw [a.property (e 1), a.property (e 0)]
  abel

def delta (X : Type*) [TopologicalSpace X] : N1 X →ₗ[ℤ] Z2 X := by
  refine { toFun := fun a => ⟨d1 a.val,d1_mem a⟩, map_add' := ?_, map_smul' := ?_ }
  · intro a b
    apply Subtype.ext
    funext s
    change d1 (a.val + b.val) s = d1 a.val s + d1 b.val s
    simp only [d1,Pi.add_apply]
    abel
  intro m a
  apply Subtype.ext
  funext s
  change d1 (m • a.val) s = m * d1 a.val s
  simp only [d1,Pi.smul_apply,smul_eq_mul]
  ring

abbrev H2 (X : Type*) [TopologicalSpace X] := (Z2 X) ⧸ (delta X).range

def cls (a : Z2 X) : H2 X := Submodule.Quotient.mk a

def pullZ (f : C(X,Y)) : Z2 Y →ₗ[ℤ] Z2 X where
  toFun a := ⟨fun s => a.val (f.comp s),
    fun e => a.property.1 (f.comp e),fun e => a.property.2.1 (f.comp e),
      fun s => a.property.2.2 (f.comp s)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def pullN (f : C(X,Y)) (a : N1 Y) : N1 X :=
  ⟨fun e => a.val (f.comp e),fun x => a.property (f x)⟩

def pull (f : C(X,Y)) : H2 Y →ₗ[ℤ] H2 X := by
  refine (delta Y).range.mapQ (delta X).range (pullZ f) ?_
  rintro _ ⟨a,rfl⟩
  exact ⟨pullN f a,rfl⟩

theorem pull_cls (f : C(X,Y)) (a : Z2 Y) : pull f (cls a) = cls (pullZ f a) := rfl

theorem cls_surjective : Function.Surjective (@cls X _) :=
  Submodule.Quotient.mk_surjective _

theorem pull_comp (g : C(Y,Z)) (f : C(X,Y)) (a : H2 Z) :
    pull (g.comp f) a = pull f (pull g a) :=
  (cls_surjective a).elim fun b h => h ▸ (show pull (g.comp f) (cls b) = pull f (pull g (cls b)) from rfl)

theorem pull_id (a : H2 X) : pull (ContinuousMap.id X) a = a :=
  (cls_surjective a).elim fun b h => h ▸ (show pull (ContinuousMap.id X) (cls b) = cls b from rfl)

def prism (H : C(I × X,Y)) (a : Z2 Y) : N1 X :=
  ⟨fun e => a.val ⟨fun s => H (s.1,e s.2),by fun_prop⟩,
    fun x => a.property.1 ⟨fun t => H (t,x),by fun_prop⟩⟩

def atTime (H : C(I × X,Y)) (t : I) : C(X,Y) :=
  ⟨fun x => H (t,x),by fun_prop⟩

theorem prism_formula (H : C(I × X,Y)) (a : Z2 Y) :
    delta X (prism H a) = pullZ (atTime H 1) a - pullZ (atTime H 0) a := by
  apply Subtype.ext
  funext s
  have h := a.property.2.2 ⟨fun u => H (u.1,s (u.2.1,u.2.2)),by fun_prop⟩
  change d1 (prism H a).val s = a.val ((atTime H 1).comp s) - a.val ((atTime H 0).comp s)
  simp only [prism,d1,atTime,d2,ContinuousMap.coe_mk,ContinuousMap.comp,Function.comp_def] at h ⊢
  linear_combination -h

theorem pull_homotopic {f g : C(X,Y)} (h : f.Homotopic g) (a : H2 Y) :
    pull f a = pull g a := by
  obtain ⟨b,rfl⟩ := cls_surjective a
  obtain ⟨H⟩ := h
  have h0 : atTime H.toContinuousMap 0 = f := ContinuousMap.ext H.map_zero_left
  have h1 : atTime H.toContinuousMap 1 = g := ContinuousMap.ext H.map_one_left
  have P := prism_formula H.toContinuousMap b
  rw [h0,h1] at P
  rw [pull_cls,pull_cls]
  exact ((Submodule.Quotient.eq (delta X).range).mpr ⟨_,P⟩).symm

def pullEquiv (e : ContinuousMap.HomotopyEquiv X Y) : H2 Y ≃ₗ[ℤ] H2 X := by
  refine { pull e.toFun with invFun := pull e.invFun, left_inv := ?_, right_inv := ?_ }
  · intro a
    change pull e.invFun (pull e.toFun a) = a
    rw [← pull_comp, pull_homotopic e.right_inv, pull_id]
  intro a
  change pull e.toFun (pull e.invFun a) = a
  rw [← pull_comp, pull_homotopic e.left_inv, pull_id]

theorem of_path {f g : C(X,Y)} (H : ℝ × X → Y) (hH : Continuous H)
    (h0 : ∀ x, H (0,x) = f x) (h1 : ∀ x, H (1,x) = g x) : f.Homotopic g :=
  ⟨⟨⟨fun x => H (x.1,x.2), hH.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)⟩,
    h0,h1⟩⟩

theorem of_related {r : C(X,X)} {s : C(Y,Y)} (h : CircleMotion.Related r s) :
    ∃ e : ContinuousMap.HomotopyEquiv X Y, ∀ a : H2 Y,
      pullEquiv e (pull s a) = pull r (pullEquiv e a) := by
  obtain ⟨f,g,hf,hg,⟨P,hP,p0,p1⟩,⟨Q,hQ,q0,q1⟩,⟨S,hS,s0,s1⟩⟩ := h
  let F : C(X,Y) := ⟨f,hf⟩
  let G : C(Y,X) := ⟨g,hg⟩
  have A : (ContinuousMap.id X).Homotopic (G.comp F) := of_path P hP p0 p1
  have B : (ContinuousMap.id Y).Homotopic (F.comp G) := of_path Q hQ q0 q1
  have D : (s.comp F).Homotopic (F.comp r) := of_path S hS s0 s1
  refine ⟨⟨F,G,A.symm,B.symm⟩,fun a => ?_⟩
  change pull F (pull s a) = pull r (pull F a)
  rw [← pull_comp,← pull_comp,pull_homotopic D]

/-! ## Pairing two integral classes on a normalized four-cycle -/

def d3 (a : Box3 X → ℤ) (s : Box4 X) : ℤ :=
  a ⟨fun t => s (1,t.1,t.2.1,t.2.2),by fun_prop⟩ - a ⟨fun t => s (0,t.1,t.2.1,t.2.2),by fun_prop⟩ -
  a ⟨fun t => s (t.1,1,t.2.1,t.2.2),by fun_prop⟩ + a ⟨fun t => s (t.1,0,t.2.1,t.2.2),by fun_prop⟩ +
  a ⟨fun t => s (t.1,t.2.1,1,t.2.2),by fun_prop⟩ - a ⟨fun t => s (t.1,t.2.1,0,t.2.2),by fun_prop⟩ -
  a ⟨fun t => s (t.1,t.2.1,t.2.2,1),by fun_prop⟩ + a ⟨fun t => s (t.1,t.2.1,t.2.2,0),by fun_prop⟩

def Normal3 (a : Box3 X → ℤ) : Prop :=
  ∀ s : Square X, a ⟨fun u => s (u.2.1,u.2.2),by fun_prop⟩ = 0 ∧
    a ⟨fun u => s (u.1,u.2.2),by fun_prop⟩ = 0 ∧
    a ⟨fun u => s (u.1,u.2.1),by fun_prop⟩ = 0

structure Cycle (X : Type*) [TopologicalSpace X] where
  len : ℕ
  cells : Fin len → Box4 X
  weight : Fin len → ℤ
  closed : ∀ a : Box3 X → ℤ, Normal3 a → ∑ i, weight i * d3 a (cells i) = 0

def Cycle.eval (c : Cycle X) (a : Box4 X → ℤ) : ℤ :=
  ∑ i, c.weight i * a (c.cells i)

def Cycle.push (c : Cycle X) (f : C(X,Y)) : Cycle Y where
  len := c.len
  cells := fun i => f.comp (c.cells i)
  weight := c.weight
  closed := fun a ha => c.closed (fun t => a (f.comp t)) (fun s => ha (f.comp s))

def cup22 (a : Square X → ℤ) (b : Square X → ℤ) (s : Box4 X) : ℤ :=
  a ⟨fun t => s (t.1,t.2,0,0),by fun_prop⟩ * b ⟨fun t => s (1,1,t.1,t.2),by fun_prop⟩ -
  a ⟨fun t => s (t.1,0,t.2,0),by fun_prop⟩ * b ⟨fun t => s (1,t.1,1,t.2),by fun_prop⟩ +
  a ⟨fun t => s (t.1,0,0,t.2),by fun_prop⟩ * b ⟨fun t => s (1,t.1,t.2,1),by fun_prop⟩ +
  a ⟨fun t => s (0,t.1,t.2,0),by fun_prop⟩ * b ⟨fun t => s (t.1,1,1,t.2),by fun_prop⟩ -
  a ⟨fun t => s (0,t.1,0,t.2),by fun_prop⟩ * b ⟨fun t => s (t.1,1,t.2,1),by fun_prop⟩ +
  a ⟨fun t => s (0,0,t.1,t.2),by fun_prop⟩ * b ⟨fun t => s (t.1,t.2,1,1),by fun_prop⟩

def cup12 (a : Edge X → ℤ) (b : Square X → ℤ) (s : Box3 X) : ℤ :=
  a ⟨fun t => s (t,0,0),by fun_prop⟩ * b ⟨fun t => s (1,t.1,t.2),by fun_prop⟩ -
  a ⟨fun t => s (0,t,0),by fun_prop⟩ * b ⟨fun t => s (t.1,1,t.2),by fun_prop⟩ +
  a ⟨fun t => s (0,0,t),by fun_prop⟩ * b ⟨fun t => s (t.1,t.2,1),by fun_prop⟩

def cup21 (a : Square X → ℤ) (b : Edge X → ℤ) (s : Box3 X) : ℤ :=
  a ⟨fun t => s (t.1,t.2,0),by fun_prop⟩ * b ⟨fun t => s (1,1,t),by fun_prop⟩ -
  a ⟨fun t => s (t.1,0,t.2),by fun_prop⟩ * b ⟨fun t => s (1,t,1),by fun_prop⟩ +
  a ⟨fun t => s (0,t.1,t.2),by fun_prop⟩ * b ⟨fun t => s (t,1,1),by fun_prop⟩

def cup13 (a : Edge X → ℤ) (b : Box3 X → ℤ) (s : Box4 X) : ℤ :=
  a ⟨fun t => s (t,0,0,0),by fun_prop⟩ * b ⟨fun t => s (1,t.1,t.2.1,t.2.2),by fun_prop⟩ -
  a ⟨fun t => s (0,t,0,0),by fun_prop⟩ * b ⟨fun t => s (t.1,1,t.2.1,t.2.2),by fun_prop⟩ +
  a ⟨fun t => s (0,0,t,0),by fun_prop⟩ * b ⟨fun t => s (t.1,t.2.1,1,t.2.2),by fun_prop⟩ -
  a ⟨fun t => s (0,0,0,t),by fun_prop⟩ * b ⟨fun t => s (t.1,t.2.1,t.2.2,1),by fun_prop⟩

def cup31 (a : Box3 X → ℤ) (b : Edge X → ℤ) (s : Box4 X) : ℤ :=
  a ⟨fun t => s (t.1,t.2.1,t.2.2,0),by fun_prop⟩ * b ⟨fun t => s (1,1,1,t),by fun_prop⟩ -
  a ⟨fun t => s (t.1,t.2.1,0,t.2.2),by fun_prop⟩ * b ⟨fun t => s (1,1,t,1),by fun_prop⟩ +
  a ⟨fun t => s (t.1,0,t.2.1,t.2.2),by fun_prop⟩ * b ⟨fun t => s (1,t,1,1),by fun_prop⟩ -
  a ⟨fun t => s (0,t.1,t.2.1,t.2.2),by fun_prop⟩ * b ⟨fun t => s (t,1,1,1),by fun_prop⟩

set_option maxHeartbeats 1600000 in
theorem leibniz12 (a : Edge X → ℤ) (b : Square X → ℤ) (s : Box4 X) :
    d3 (cup12 a b) s = cup22 (d1 a) b s - cup13 a (d2 b) s := by
  simp only [d1,d2,d3,cup12,cup22,cup13,ContinuousMap.coe_mk]
  ring

set_option maxHeartbeats 1600000 in
theorem leibniz21 (a : Square X → ℤ) (b : Edge X → ℤ) (s : Box4 X) :
    d3 (cup21 a b) s = cup31 (d2 a) b s + cup22 a (d1 b) s := by
  simp only [d1,d2,d3,cup21,cup22,cup31,ContinuousMap.coe_mk]
  ring

theorem cup12_normal (a : N1 X) (b : Z2 X) : Normal3 (cup12 a.val b.val) := by
  intro s
  have hc : a.val ⟨fun _ => s (0,0),continuous_const⟩ = 0 := a.property _
  have h11 : b.val ⟨fun t => s (t.1,1),by fun_prop⟩ = 0 :=
    b.property.1 ⟨fun t => s (t,1),by fun_prop⟩
  have h12 : b.val ⟨fun t => s (t.2,1),by fun_prop⟩ = 0 :=
    b.property.2.1 ⟨fun t => s (t,1),by fun_prop⟩
  have h21 : b.val ⟨fun t => s (1,t.1),by fun_prop⟩ = 0 :=
    b.property.1 ⟨fun t => s (1,t),by fun_prop⟩
  have h22 : b.val ⟨fun t => s (1,t.2),by fun_prop⟩ = 0 :=
    b.property.2.1 ⟨fun t => s (1,t),by fun_prop⟩
  simp [cup12,hc,h11,h12,h21,h22]

theorem cup21_normal (b : N1 X) (a : Z2 X) : Normal3 (cup21 a.val b.val) := by
  intro s
  have hc : b.val ⟨fun _ => s (1,1),continuous_const⟩ = 0 := b.property _
  have h11 : a.val ⟨fun t => s (t.1,0),by fun_prop⟩ = 0 :=
    a.property.1 ⟨fun t => s (t,0),by fun_prop⟩
  have h12 : a.val ⟨fun t => s (t.2,0),by fun_prop⟩ = 0 :=
    a.property.2.1 ⟨fun t => s (t,0),by fun_prop⟩
  have h21 : a.val ⟨fun t => s (0,t.1),by fun_prop⟩ = 0 :=
    a.property.1 ⟨fun t => s (0,t),by fun_prop⟩
  have h22 : a.val ⟨fun t => s (0,t.2),by fun_prop⟩ = 0 :=
    a.property.2.1 ⟨fun t => s (0,t),by fun_prop⟩
  simp [cup21,hc,h11,h12,h21,h22]

def pairing (c : Cycle X) (a b : Z2 X) := c.eval (cup22 a.val b.val)

theorem pairing_push (c : Cycle X) (f : C(X,Y)) (a b : Z2 Y) :
    pairing (c.push f) a b = pairing c (pullZ f a) (pullZ f b) := rfl

theorem pairing_bound_left (c : Cycle X) (a : N1 X) (b : Z2 X) :
    pairing c (delta X a) b = 0 := by
  have h : d3 (cup12 a.val b.val) = cup22 (d1 a.val) b.val := by
    funext s
    rw [leibniz12]
    simp [cup13,b.property.2.2]
  change c.eval (cup22 (d1 a.val) b.val) = 0
  rw [← h]
  exact c.closed _ (cup12_normal a b)

theorem pairing_bound_right (c : Cycle X) (a : Z2 X) (b : N1 X) :
    pairing c a (delta X b) = 0 := by
  have h : d3 (cup21 a.val b.val) = cup22 a.val (d1 b.val) := by
    funext s
    rw [leibniz21]
    simp [cup31,a.property.2.2]
  change c.eval (cup22 a.val (d1 b.val)) = 0
  rw [← h]
  exact c.closed _ (cup21_normal b a)

theorem pairing_sub_left (c : Cycle X) (a a' b : Z2 X) :
    pairing c (a - a') b = pairing c a b - pairing c a' b := by
  unfold pairing Cycle.eval
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [cup22,Submodule.coe_sub,Pi.sub_apply]
  ring

theorem pairing_sub_right (c : Cycle X) (a b b' : Z2 X) :
    pairing c a (b - b') = pairing c a b - pairing c a b' := by
  unfold pairing Cycle.eval
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [cup22,Submodule.coe_sub,Pi.sub_apply]
  ring

theorem pairing_congr (c : Cycle X) {a a' b b' : Z2 X}
    (ha : cls a = cls a') (hb : cls b = cls b') : pairing c a b = pairing c a' b' := by
  obtain ⟨u,hu⟩ := (Submodule.Quotient.eq (delta X).range).mp ha
  obtain ⟨v,hv⟩ := (Submodule.Quotient.eq (delta X).range).mp hb
  have A := pairing_bound_left c u b
  have B := pairing_bound_right c a' v
  rw [hu,pairing_sub_left,sub_eq_zero] at A
  rw [hv,pairing_sub_right,sub_eq_zero] at B
  exact A.trans B

def intersect (c : Cycle X) (a b : H2 X) : ℤ :=
  pairing c (cls_surjective a).choose (cls_surjective b).choose

theorem intersect_cls (c : Cycle X) (a b : Z2 X) :
    intersect c (cls a) (cls b) = pairing c a b :=
  pairing_congr c (cls_surjective (cls a)).choose_spec (cls_surjective (cls b)).choose_spec

theorem intersect_push (c : Cycle X) (f : C(X,Y)) (a b : H2 Y) :
    intersect (c.push f) a b = intersect c (pull f a) (pull f b) := by
  obtain ⟨a,rfl⟩ := cls_surjective a
  obtain ⟨b,rfl⟩ := cls_surjective b
  rw [pull_cls,pull_cls,intersect_cls,intersect_cls,pairing_push]

/-! ## Transporting an integral marking together with the return action -/

def Carries {V : Type w} [AddCommGroup V] [Module ℤ V]
    (r : C(X,X)) (Q : V → V → ℤ) (τ : V → V) : Prop :=
  ∃ c : Cycle X, ∃ m : H2 X ≃ₗ[ℤ] V, (∀ a b, intersect c a b = Q (m a) (m b)) ∧
    (∀ a, m (pull r a) = τ (m a))

theorem Carries.transfer {V : Type w} [AddCommGroup V] [Module ℤ V]
    {r : C(X,X)} {s : C(Y,Y)} {Q : V → V → ℤ} {τ : V → V}
    (u : Carries r Q τ) (h : CircleMotion.Related r s) :
    Carries s Q τ := by
  obtain ⟨c,m,P,D⟩ := u
  obtain ⟨e,E⟩ := of_related h
  refine ⟨c.push e.toFun,(pullEquiv e).trans m,fun a b => ?_,fun a => ?_⟩
  · rw [intersect_push]
    exact P _ _
  change m (pullEquiv e (pull s a)) = τ (m (pullEquiv e a))
  rw [E,D]

/-! ## Hyperbolic planes and two negative E₈ blocks -/

abbrev Root := Fin 8 → ℤ
abbrev Lat (p : ℕ) := (Fin p → ℤ) × (Fin p → ℤ) × Root × Root

/-- Bourbaki numbering, shifted down by one. -/
def oriented (x y : Root) : ℤ :=
  x 0*y 0 + x 1*y 1 + x 2*y 2 + x 3*y 3 + x 4*y 4 + x 5*y 5 + x 6*y 6 + x 7*y 7 -
  x 0*y 2 - x 1*y 3 - x 2*y 3 - x 3*y 4 - x 4*y 5 - x 5*y 6 - x 6*y 7

def rootForm (x y : Root) : ℤ := oriented x y + oriented y x

def sq8 (a b c d e f g h : ℤ) : ℤ :=
  a^2 + b^2 + c^2 + d^2 + e^2 + f^2 + g^2 + h^2

theorem root_identity (x : Root) :
    4 * rootForm x x = sq8
      (x 0 + 2*x 1 - 2*x 2) (-x 0 + 2*x 1 + 2*x 2 - 2*x 3) (-x 0 + 2*x 3 - 2*x 4)
      (-x 0 + 2*x 4 - 2*x 5) (-x 0 + 2*x 5 - 2*x 6) (-x 0 + 2*x 6 - 2*x 7)
      (-x 0 + 2*x 7) (x 0) := by
  unfold rootForm oriented sq8
  ring

theorem sq8_nonpos {a b c d e f g h : ℤ} (x : sq8 a b c d e f g h ≤ 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0 ∧ g = 0 ∧ h = 0 := by
  unfold sq8 at x
  have F : a^2 = 0 ∧ b^2 = 0 ∧ c^2 = 0 ∧ d^2 = 0 ∧ e^2 = 0 ∧ f^2 = 0 ∧
      g^2 = 0 ∧ h^2 = 0 := by
    have A := sq_nonneg a
    have B := sq_nonneg b
    have C := sq_nonneg c
    have D := sq_nonneg d
    have E := sq_nonneg e
    have F := sq_nonneg f
    have G := sq_nonneg g
    have H := sq_nonneg h
    omega
  simpa using F

theorem root_pos {x : Root} (hx : x ≠ 0) : 0 < rootForm x x := by
  by_contra! h
  have H := mul_nonpos_of_nonneg_of_nonpos (show (0:ℤ) ≤ 4 by norm_num) h
  rw [root_identity] at H
  obtain ⟨a,b,c,d,e,f,g,i⟩ := sq8_nonpos H
  apply hx
  funext j
  change x j = 0
  fin_cases j <;> linarith! only [a,b,c,d,e,f,g,i]

variable {p : ℕ}

theorem root_nonneg (x : Root) : 0 ≤ rootForm x x := by
  by_cases hx : x = 0
  · simp [hx,rootForm,oriented]
  exact (root_pos hx).le

def dot (x y : Fin p → ℤ) : ℤ := ∑ i, x i * y i

def lattice (x y : Lat p) : ℤ :=
  dot x.1 y.2.1 + dot x.2.1 y.1 - rootForm x.2.2.1 y.2.2.1 - rootForm x.2.2.2 y.2.2.2

def switch (x : Lat p) : Lat p := (-x.1,-x.2.1,x.2.2.2,x.2.2.1)

def plus (x : Fin p → ℤ) : Lat p := (x,x,0,0)

def minus (x : Fin p → ℤ) (a b : Root) : Lat p := (x,-x,a,b)

theorem switch_involutive : Function.Involutive (@switch p) :=
  fun x => by simp [switch]

theorem switch_plus (x : Fin p → ℤ) : switch (plus x) = -(plus x) := by
  simp [switch,plus]

theorem dot_self_pos {x : Fin p → ℤ} (h : x ≠ 0) : 0 < dot x x := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  exact Finset.sum_pos' (fun j _ => mul_self_nonneg (x j))
    ⟨i,Finset.mem_univ _,mul_self_pos.mpr hi⟩

theorem lattice_even (x : Lat p) : Even (lattice x x) := by
  have h : dot x.2.1 x.1 = dot x.1 x.2.1 := by simp [dot,mul_comm]
  refine ⟨dot x.1 x.2.1 - oriented x.2.2.1 x.2.2.1 - oriented x.2.2.2 x.2.2.2,?_⟩
  unfold lattice rootForm
  rw [h]
  ring

theorem lattice_primitive (hp : 0 < p) : ∃ x y : Lat p, lattice x y = 1 := by
  let i : Fin p := ⟨0,hp⟩
  refine ⟨(fun j => if j = i then 1 else 0,0,0,0),(0,fun _ => 1,0,0),?_⟩
  simp [lattice,dot,rootForm,oriented]

theorem lattice_positive {x : Fin p → ℤ} (hx : x ≠ 0) : 0 < lattice (plus x) (plus x) := by
  simpa [lattice,plus,rootForm,oriented] using add_pos (dot_self_pos hx) (dot_self_pos hx)

theorem lattice_negative (x : Fin p → ℤ) (a b : Root) (h : minus x a b ≠ 0) :
    lattice (minus x a b) (minus x a b) < 0 := by
  have A := root_nonneg a
  have B := root_nonneg b
  have E : lattice (minus x a b) (minus x a b) =
      -dot x x + -dot x x - rootForm a a - rootForm b b := by
    simp [lattice,minus,dot]
  rw [E]
  by_cases hx : x = 0
  · subst x
    have z : dot (0 : Fin p → ℤ) 0 = 0 := by simp [dot]
    by_cases ha : a = 0
    · have hb : b ≠ 0 := fun e => h (by simp [minus,ha,e])
      linarith only [A,root_pos hb,z]
    linarith only [root_pos ha,B,z]
  linarith only [A,B,dot_self_pos hx]

theorem lattice_isometry (x y : Lat p) : lattice (switch x) (switch y) = lattice x y := by
  simp [lattice,switch,dot]
  ring

structure OddAction {p : ℕ} (Q : Lat p → Lat p → ℤ) (τ : Lat p → Lat p) : Prop where
  odd : Odd p
  even : ∀ x, Even (Q x x)
  primitive : ∃ x y, Q x y = 1
  positive : ∀ {x : Fin p → ℤ}, x ≠ 0 → 0 < Q (plus x) (plus x)
  negative : ∀ x a b, minus x a b ≠ 0 → Q (minus x a b) (minus x a b) < 0
  isometry : ∀ x y, Q (τ x) (τ y) = Q x y
  action : ∀ x, τ (plus x) = -(plus x)

theorem lattice_odd_action (hp : Odd p) : OddAction (@lattice p) switch :=
  ⟨hp,lattice_even,lattice_primitive (by obtain ⟨n,hn⟩ := hp; omega),lattice_positive,
    lattice_negative,lattice_isometry,switch_plus⟩

/-! ## Two remaining external inputs -/

/-- A special case of the families bound, formulated as an external hypothesis.
The marking uses the integral cubical pairing. This file does not assume it globally. -/
def FamiliesBound : Prop :=
  ∀ (F : Type u) [TopologicalSpace F] [T2Space F] [CompactSpace F]
    [SecondCountableTopology F] [SimplyConnectedSpace F]
    (s : F ≃ₜ F), COneReturn 4 s → ∀ {p : ℕ} {Q : Lat p → Lat p → ℤ} {τ : Lat p → Lat p},
      Carries (s : C(F,F)) Q τ → OddAction Q τ → 4 ≤ p

theorem bound_of_related [SimplyConnectedSpace X] [T2Space Y] [CompactSpace Y]
    [SecondCountableTopology Y] (bound : FamiliesBound.{v})
    {r : C(X,X)} {s : Y ≃ₜ Y} {Q : Lat p → Lat p → ℤ} {τ : Lat p → Lat p}
    (mark : Carries r Q τ) (odd : OddAction Q τ) (reg : COneReturn 4 s)
    (related : CircleMotion.Related r s) : 4 ≤ p := by
  obtain ⟨e,_⟩ := of_related (s := (s : C(Y,Y))) related
  let _ : SimplyConnectedSpace Y := e.symm.simplyConnectedSpace
  exact bound Y s reg (mark.transfer related) odd

theorem no_return [SimplyConnectedSpace X] (bound : FamiliesBound.{u})
    (J : Involution X) (mark : Carries ⟨J.flip,J.cont⟩ (@lattice 3) switch) :
    NoCOneReturn 4 J.flip := by
  intro Y tY hY cY iY s reg h
  have E := bound_of_related bound mark (lattice_odd_action (by decide)) reg h
  exact (by decide : ¬4 ≤ (3:ℕ)) E

open scoped Manifold ContDiff

/-- The remaining geometric construction. Only the total space needs a smooth atlas. -/
def Realization : Prop :=
  ∃ (X : Type u) (_ : TopologicalSpace X) (_ : CompactSpace X) (_ : T2Space X)
    (_ : SecondCountableTopology X) (_ : SimplyConnectedSpace X) (J : Involution X),
    Carries ⟨J.flip,J.cont⟩ (@lattice 3) switch ∧
    ∃ (_ : ChartedSpace (Coord 5) J.Torus), IsManifold (𝓡 5) ∞ J.Torus

theorem refutation (construct : Realization.{u}) (estimate : FamiliesBound.{u}) :
    ¬ (∀ (n : ℕ) (M : Type u) [MetricSpace M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (Φ : Flow ℝ M) (ε : ℝ), 0 < ε →
    ∃ Ψ : Flow ℝ M,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) 1
        (fun p : ℝ × M => Ψ p.1 p.2) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x : M, dist (Φ t x) (Ψ t x) < ε) := by
  obtain ⟨X,T,K,H,B,S,J,mark,A,M⟩ := construct
  exact J.refutation_direct (d := 4) (no_return estimate J mark)

end Cubical
end PhaseObstruction
end
