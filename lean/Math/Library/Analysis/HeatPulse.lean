module

public import Math.Library.Analysis.KernelBox
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.GCongr

@[expose] public section

/-!
# Derivative bounds for finite local heat expansions

Each term has the form t^(r-s) exp(-σ/t) a. In d input dimensions,
r ≥ s + d suffices when σ is nonnegative on the compact support of a.
If σ is strictly positive there, every fixed pair of powers is allowed.
Both assertions are uniform on the whole interval 0 < t ≤ 1.

Together with the coordinate integral this gives the resolution inputs
to a spectral test from finite local expansions. KernelAtlas.construct
still requires the initial limit and the evolution equation.

Chen Yanxi (@yxchen-leo) and OpenAI Codex (gpt-6.3-astra).
-/

open Set Filter Topology MeasureTheory
open scoped ContDiff
noncomputable section
namespace TraceBalance

/-! ## A pointwise derivative estimate -/

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def bell (σ : E → ℝ) (t : ℝ) (x : E) := Real.exp (-t⁻¹ * σ x)

theorem bell_contDiff {σ : E → ℝ} {d : ℕ} (h : ContDiff ℝ d σ)
    (t : ℝ) : ContDiff ℝ d (bell σ t) :=
  (h.const_smul (-t⁻¹)).exp

theorem bell_bound {σ : E → ℝ} {d n : ℕ} (h : ContDiff ℝ d σ)
    {M t : ℝ} (m : 1 ≤ M) (ht : t ∈ Ioc 0 1) (x : E)
    (b : ∀ i ≤ d, ‖iteratedFDeriv ℝ i σ x‖ ≤ M) (nd : n ≤ d) :
    ‖iteratedFDeriv ℝ n (bell σ t) x‖ ≤
      n.factorial * bell σ t x * (t⁻¹ * M) ^ n := by
  have u : 1 ≤ t⁻¹ := (one_le_inv₀ ht.1).mpr ht.2
  have v : 1 ≤ t⁻¹ * M := one_le_mul_of_one_le_of_one_le u m
  refine norm_iteratedFDeriv_comp_le Real.contDiff_exp (h.const_smul (-t⁻¹))
    (Nat.cast_le.mpr nd) x ?_ ?_
  · intro i _
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,iteratedDeriv_eq_iterate,Real.iter_deriv_exp,
      Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact le_rfl
  · intro i hi j
    have l := h.of_le (Nat.cast_le.mpr (j.trans nd) : (i : ℕ∞ω) ≤ d)
    rw [iteratedFDeriv_const_smul_apply' l.contDiffAt,norm_smul,norm_neg,
      Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht.1)]
    exact (mul_le_mul_of_nonneg_left (b i (j.trans nd)) (inv_pos.mpr ht.1).le).trans
      (by simpa only [pow_one] using pow_le_pow_right₀ v hi)

def major (M : ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) * i.factorial * M ^ i * M

theorem major_nonneg {M : ℝ} (m : 1 ≤ M) (n : ℕ) : 0 ≤ major M n := by
  have : 0 ≤ M := zero_le_one.trans m
  exact Finset.sum_nonneg fun i _ => by positivity

theorem bell_mul_bound {σ a : E → ℝ} {d : ℕ}
    (h : ContDiff ℝ d σ) (r : ContDiff ℝ d a)
    {M t : ℝ} (m : 1 ≤ M) (ht : t ∈ Ioc 0 1) (x : E)
    (b : ∀ i ≤ d, ‖iteratedFDeriv ℝ i σ x‖ ≤ M)
    (c : ∀ i ≤ d, ‖iteratedFDeriv ℝ i a x‖ ≤ M) :
    ‖iteratedFDeriv ℝ d (fun y => bell σ t y * a y) x‖ ≤
      major M d * t⁻¹ ^ d * bell σ t x := by
  have u : 1 ≤ t⁻¹ := (one_le_inv₀ ht.1).mpr ht.2
  have t0 := ht.1
  have v : 0 ≤ M := zero_le_one.trans m
  have e : 0 ≤ bell σ t x := (Real.exp_pos _).le
  refine (norm_iteratedFDeriv_mul_le (bell_contDiff h t) r x le_rfl).trans ?_
  simp only [major, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  have id : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have w := bell_bound h m ht x b id
  calc
    _ ≤ (d.choose i : ℝ) * (i.factorial * bell σ t x * (t⁻¹ * M)^i) * M :=
      mul_le_mul (mul_le_mul_of_nonneg_left w (by positivity))
        (c _ (Nat.sub_le _ _)) (norm_nonneg _) (by positivity)
    _ = (d.choose i : ℝ) * i.factorial * M ^ i * M * t⁻¹ ^ i * bell σ t x := by
      rw [mul_pow]
      ring
    _ ≤ _ := by gcongr

end

/-! ## Uniform bounds near and away from the diagonal -/

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem exp_near {u t : ℝ} (p : 0 ≤ u) (h : t ∈ Ioc 0 1) {r s : ℕ} (sr : s ≤ r) :
    t^r * t⁻¹ ^ s * Real.exp (-t⁻¹ * u) ≤ 1 := by
  have a : t^r * t⁻¹ ^ s ≤ 1 := by
    rw [inv_pow,← div_eq_mul_inv,div_le_iff₀ (pow_pos h.1 _),one_mul]
    exact pow_le_pow_of_le_one h.1.le h.2 sr
  have w : Real.exp (-t⁻¹ * u) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (inv_pos.mpr h.1).le) p)
  exact (mul_le_of_le_one_left (Real.exp_pos _).le a).trans w

theorem exp_far {u t δ : ℝ} (d : 0 < δ) (p : δ ≤ u) (h : t ∈ Ioc 0 1) (r s : ℕ) :
    t^r * t⁻¹ ^ s * Real.exp (-t⁻¹ * u) ≤ (s.factorial : ℝ) / δ^s := by
  have a := inv_pos.mpr h.1
  have e := Real.pow_div_factorial_le_exp (t⁻¹ * δ) (mul_pos a d).le s
  have q := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left p a.le)
  have k := (div_le_iff₀ (by positivity : (0:ℝ) < s.factorial)).mp (e.trans q)
  have l : t^r * t⁻¹ ^ s ≤ t⁻¹ ^ s := mul_le_of_le_one_left
    (pow_nonneg a.le s) (pow_le_one₀ h.1.le h.2)
  refine (mul_le_mul_of_nonneg_right l (Real.exp_pos _).le).trans ?_
  rw [neg_mul,Real.exp_neg,← div_eq_mul_inv,div_le_div_iff₀ (Real.exp_pos _) (pow_pos d _),
    ← mul_pow,mul_comm (s.factorial : ℝ)]
  exact k

theorem uniform_jets {K : Set E} (h : IsCompact K) {f : E → ℝ} {d : ℕ}
    (r : ContDiff ℝ d f) : ∃ M : ℝ, 1 ≤ M ∧
      ∀ x ∈ K, ∀ i ≤ d, ‖iteratedFDeriv ℝ i f x‖ ≤ M := by
  have H (i : Fin (d+1)) : ∃ C : ℝ, ∀ x ∈ K, ‖iteratedFDeriv ℝ i.val f x‖ ≤ C :=
    h.exists_bound_of_continuousOn
      (r.continuous_iteratedFDeriv (Nat.cast_le.mpr (Nat.le_of_lt_succ i.isLt))).continuousOn
  choose C c using H
  obtain ⟨B,b⟩ := Finite.exists_le C
  refine ⟨max 1 B,le_max_left _ _,fun x hx i hi => ?_⟩
  let j : Fin (d+1) := ⟨i,Nat.lt_succ_of_le hi⟩
  exact (c j x hx).trans ((b j).trans (le_max_right _ _))

end

/-! ## One term of the local expansion -/

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Pulse (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (d : ℕ) where
  σ : E → ℝ
  a : E → ℝ
  r : ℕ
  s : ℕ
  phase : ContDiff ℝ d σ
  amplitude : ContDiff ℝ d a
  compact : HasCompactSupport a

def Pulse.term {d : ℕ} (P : Pulse E d) (t : ℝ) :=
  fun x => (t ^ P.r * t⁻¹ ^ P.s) • (bell P.σ t x * P.a x)

def Pulse.Small {d : ℕ} (P : Pulse E d) : Prop :=
  (P.s + d ≤ P.r ∧ ∀ x ∈ tsupport P.a, 0 ≤ P.σ x) ∨ (∀ x ∈ tsupport P.a, 0 < P.σ x)

theorem Pulse.regular {d : ℕ} (P : Pulse E d) (t : ℝ) : ContDiff ℝ d (P.term t) :=
  ((bell_contDiff P.phase t).mul P.amplitude).const_smul _

theorem Pulse.support {d : ℕ} (P : Pulse E d) (t : ℝ) :
    tsupport (P.term t) ⊆ tsupport P.a :=
  tsupport_mul_subset_right.trans tsupport_mul_subset_right

theorem Pulse.compact_term {d : ℕ} (P : Pulse E d) (t : ℝ) : HasCompactSupport (P.term t) :=
  IsCompact.of_isClosed_subset P.compact (isClosed_tsupport _) (P.support t)

theorem Pulse.scalar {d : ℕ} {P : Pulse E d} (h : P.Small) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ tsupport P.a, ∀ t ∈ Ioc (0:ℝ) 1,
      t^P.r * t⁻¹ ^ (P.s + d) * bell P.σ t x ≤ C := by
  rcases h with ⟨r,h⟩|h
  · exact ⟨1,zero_le_one,fun x hx t ht => exp_near (h x hx) ht r⟩
  by_cases ne : (tsupport P.a).Nonempty
  · obtain ⟨z,hz,v⟩ := IsCompact.exists_isMinOn P.compact ne P.phase.continuous.continuousOn
    have a := h z hz
    exact ⟨_,div_nonneg (Nat.cast_nonneg (α := ℝ) (P.s+d).factorial) (pow_pos a _).le,
      fun x hx t ht => exp_far a (v hx) ht P.r (P.s+d)⟩
  exact ⟨0,le_rfl,fun x hx => (ne ⟨x,hx⟩).elim⟩

theorem Pulse.uniform {d : ℕ} {P : Pulse E d} (h : P.Small) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Ioc (0:ℝ) 1, ∀ x, ‖iteratedFDeriv ℝ d (P.term t) x‖ ≤ B := by
  obtain ⟨A,a,f⟩ := uniform_jets P.compact P.phase
  obtain ⟨D,_,g⟩ := uniform_jets P.compact P.amplitude
  obtain ⟨C,c,u⟩ := Pulse.scalar h
  let M := max A D
  have m : 1 ≤ M := a.trans (le_max_left _ _)
  have b := major_nonneg m d
  refine ⟨major M d * C,mul_nonneg b c,fun t ht x => ?_⟩
  by_cases hx : x ∈ tsupport P.a
  · have w := bell_mul_bound P.phase P.amplitude m ht x
      (fun i hi => (f x hx i hi).trans (le_max_left _ _))
      (fun i hi => (g x hx i hi).trans (le_max_right _ _))
    have p : 0 ≤ t ^ P.r * t⁻¹ ^ P.s := mul_nonneg (pow_nonneg ht.1.le _) (pow_nonneg (inv_pos.mpr ht.1).le _)
    unfold Pulse.term
    rw [iteratedFDeriv_const_smul_apply' ((bell_contDiff P.phase t).mul
      P.amplitude).contDiffAt,norm_smul,Real.norm_eq_abs,abs_of_nonneg p]
    refine (mul_le_mul_of_nonneg_left w p).trans ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (u x hx t ht) b)
    rw [pow_add]
    ring
  · have n : x ∉ tsupport (iteratedFDeriv ℝ d (P.term t)) :=
      fun h' => hx (P.support t (tsupport_iteratedFDeriv_subset _ h'))
    rw [(notMem_tsupport_iff_eventuallyEq.mp n).eq_of_nhds,Pi.zero_apply,norm_zero]
    exact mul_nonneg b c

end

/-! ## Finite sums -/

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {I : Type} [Fintype I] {d : ℕ}

def Packet (P : I → Pulse E d) (t : ℝ) (x : E) := ∑ i, (P i).term t x

theorem packet_regular (P : I → Pulse E d) (t : ℝ) :
    ContDiff ℝ d (Packet P t) :=
  ContDiff.sum (f := fun i => (P i).term t) (fun i _ => (P i).regular t)

theorem packet_compact (P : I → Pulse E d) (t : ℝ) :
    HasCompactSupport (Packet P t) := by
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_iUnion (f := fun i => tsupport (P i).a) fun i => (P i).compact)
  intro x hx
  by_contra e
  apply hx
  refine Finset.sum_eq_zero fun i _ => ?_
  have b : x ∉ tsupport ((P i).term t) :=
    fun u => e (mem_iUnion.mpr ⟨i,(P i).support t u⟩)
  exact (notMem_tsupport_iff_eventuallyEq.mp b).eq_of_nhds

theorem packet_uniform {P : I → Pulse E d} (h : ∀ i, (P i).Small) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Ioc (0:ℝ) 1, ∀ x, ‖iteratedFDeriv ℝ d (Packet P t) x‖ ≤ B := by
  choose C p b using fun i => Pulse.uniform (h i)
  refine ⟨∑ i, C i,Finset.sum_nonneg fun i _ => p i,fun t ht x => ?_⟩
  unfold Packet
  rw [iteratedFDeriv_fun_sum_apply (f := fun i => (P i).term t)
    (fun i _ => ((P i).regular t).contDiffAt)]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => b i t ht x)

theorem packet_zero (P : I → Pulse E d) (t : ℝ) (x : E) (h : ∀ i, (P i).a x = 0) :
    Packet P t x = 0 := by
  simp [Packet,Pulse.term,h]

end

/-! ## From local expressions to kernel resolutions -/

section
variable {X Z : Type} [MeasurableSpace X] [MeasurableSpace Z]
  {μ : Measure X} [IsFiniteMeasure μ] {ν : Measure Z} [IsFiniteMeasure ν]
variable {E J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  [MeasurableSpace J] [MeasurableSingletonClass J] [Fintype J] {d : ℕ}
variable {I H : Type} [Fintype I] [Fintype H]

def KernelAtlas.Localized (A : KernelAtlas J E X d) (P : J → I → Pulse E d) : Prop :=
  ∀ i a x, A.L i x = 0 → ∀ j, (P a j).a x = 0

omit [BorelSpace E] [SecondCountableTopology E] [MeasurableSingletonClass J] [Fintype J] in
theorem KernelAtlas.localized_regular {A : KernelAtlas J E X d} {P : J → I → Pulse E d}
    (h : A.Localized P) (t : ℝ) : A.Regular (fun a => Packet (P a) t) ∧
      ∀ a, HasCompactSupport (Packet (P a) t) :=
  ⟨⟨fun a => packet_regular (P a) t,fun i a x hx => packet_zero _ _ _ (h i a x hx)⟩,
    fun a => packet_compact (P a) t⟩

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [MeasurableSpace J] [MeasurableSingletonClass J] in
theorem packet_family {P : J → I → Pulse E d} (h : ∀ a i, (P a i).Small) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Ioc (0:ℝ) 1, ∀ a x, ‖iteratedFDeriv ℝ d (Packet (P a) t) x‖ ≤ B := by
  choose C _ b using fun a => packet_uniform (h a)
  obtain ⟨D,e⟩ := Finite.exists_le C
  exact ⟨max 0 D,le_max_left _ _,fun t ht a x =>
    (b a t ht x).trans ((e a).trans (le_max_right _ _))⟩

def KernelAtlas.packets (A : KernelAtlas J E X d) (P : J → I → Pulse E d) (t : ℝ) :=
  A.kernel (fun a => Packet (P a) t)

theorem KernelAtlas.construct (A : KernelAtlas J E X d) {κ : Type} [Countable κ]
    {k : ℕ} (L : κ → ℝ) (b : HilbertBasis (Fin k ⊕ κ) ℝ (Lp ℝ 2 μ))
    {P : J → I → Pulse E d} {R : J → H → Pulse E d}
    (p : A.Localized P) (r : A.Localized R) (s : ∀ a i, (R a i).Small)
    (init : ∀ i, Tendsto (fun t => entry (A.packets P t) (b i)) (𝓝[>] 0) (𝓝 1))
    (ode : ∀ t ∈ Ioc (0:ℝ) 1, ∀ i, HasDerivAt (fun u => entry (A.packets P u) (b i))
      (entry (A.packets R t) (b i) - spectrum k L i * entry (A.packets P t) (b i)) t) :
    ∃ Q : Parametrix μ k L, Q.K = A.packets P ∧ Q.R = A.packets R ∧ Q.b = b := by
  obtain ⟨B,h,u⟩ := packet_family s
  refine ⟨A.parametrix L b (fun t a => Packet (P a) t) (fun t a => Packet (R a) t)
    h (fun t _ => A.localized_regular p t) ?_ init ode,rfl,rfl,rfl⟩
  exact fun t ht => ⟨(A.localized_regular r t).1,u t ⟨ht.1,ht.2.le⟩⟩

end

end TraceBalance
end
