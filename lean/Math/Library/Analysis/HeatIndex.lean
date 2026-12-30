module

public import Math.Library.Analysis.ChiralHeat
public import Math.Library.Analysis.TraceBalance
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

/-!
# Heat comparison, periods and positivity of a Fredholm index

Two approximate heat calculations are compared in real dimensions.
The calculation is conditional on explicit transport, spectral, kernel
and period data. It does not invoke an index theorem. In particular,
Hodge contains no equality between a Fredholm index and a signature.

See the companion paper for geometric motivation and scope.
Chen Yanxi (@yxchen-leo) and OpenAI Codex (gpt-6.3-astra).
-/

open Set Filter Topology MeasureTheory Module
noncomputable section
namespace ChiralHeat
open Matrix TraceBalance

/-! ## Signed diagonal expansion -/

/-- The first three terms on the diagonal after the universal
four-dimensional volume factor is removed. -/
def expansion {m : Type} [Fintype m] [DecidableEq m] (t : ℝ)
    (E U : Matrix m m ℂ) : Matrix m m ℂ :=
  ((t : ℂ)^2)⁻¹ • (1 : Matrix m m ℂ) + (t : ℂ)⁻¹ • E + U

theorem trace_expansion {m : Type} [Fintype m] [DecidableEq m] {Q E : Matrix m m ℂ}
    (q : trace Q = 0) (e : trace (Q * E) = 0) (t : ℝ) (U : Matrix m m ℂ) :
    trace (Q * expansion t E U) = trace (Q * U) := by
  simp only [expansion,mul_add,mul_smul_comm,mul_one,trace_add,trace_smul,q,e,smul_zero,zero_add]

/-! ## From a parametrix to an integral -/

section
variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {m : Type} [Fintype m] [DecidableEq m] {k l : ℕ}

/-- Approximate kernels with the prescribed diagonal expansion. Each
side has real multiplicity equal to the total complex fiber dimension,
as the grading is balanced. The real-part factor and normalization are
absorbed into a common weight. -/
def HeatData (μ : Measure X) [IsFiniteMeasure μ] (w : X → ℝ) (k l : ℕ)
    (Q : Matrix m m ℂ) (E U : X → Matrix m m ℂ) : Prop :=
  Integrable (fun x => w x * (trace (Q * U x)).re) μ ∧
    ∃ (ι : Type) (_ : Countable ι) (L : ι → ℝ)
      (P : Parametrix (copies μ (Fintype.card m)) k L)
      (N : Parametrix (copies μ (Fintype.card m)) l L) (D : X → ℝ),
      (∀ i, 0 ≤ L i) ∧ Integrable D μ ∧
        ∀ t ∈ Ioc (0:ℝ) 1, ∀ᵐ x ∂μ, |(fiber P t x - fiber N t x) -
          w x * (trace (Q * expansion t (E x) (U x))).re| ≤ D x * t

theorem HeatData.index {Q : Matrix m m ℂ} {E U : X → Matrix m m ℂ} {w : X → ℝ}
    (h : HeatData μ w k l Q E U) (q : trace Q = 0) (e : ∀ x, trace (Q * E x) = 0) :
    (k : ℝ) - l = ∫ x, w x * (trace (Q * U x)).re ∂μ := by
  obtain ⟨i,ι,c,L,P,N,D,pos,d,r⟩ := h
  refine diagonal_formula P N pos _ D i d ?_
  intro t ht
  filter_upwards [r t ht] with x hx
  rw [trace_expansion q (e x)] at hx
  exact hx

end

/-! ## The factor eight -/

section
variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {k l p n : ℕ}

/-- Real dimensions on both sides. The twist is the full complex spinor
bundle. Its grading is on the first tensor factor only. -/
structure Comparison (μ : Measure X) [IsFiniteMeasure μ] (k l p n : ℕ) where
  f : Frame
  a : X → Geometry
  w : X → ℝ
  u : ∀ x, Untwisted f (a x)
  v : ∀ x, Twisted f (a x)
  spinor : HeatData μ w k l f.Q (fun x => shifted (a x).s 0) (fun x => (u x).U)
  forms : HeatData μ w p n (ch f) (fun x => shifted (a x).s (twist f (a x).R)) (fun x => (v x).U)

theorem Comparison.index (c : Comparison μ k l p n) :
    (p : ℝ) - n = -8 * ((k : ℝ) - l) := by
  have b : trace (c.f.Q * 0) = 0 := by simp
  rw [c.forms.index (ch_trace _) (fun x =>
    shift_trace _ _ _ (ch_trace _) (twist_trace _ _)),
    c.spinor.index c.f.balance (fun x => shift_trace _ _ _ c.f.balance b),
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [transport_ratio (c.u x) (c.v x)]
  norm_num [Complex.mul_re]
  ring

theorem Comparison.balance (c : Comparison μ k l p n) :
    p + 8*k = n + 8*l := by
  have h := c.index
  have e : (p:ℝ) + 8*k = n + 8*l := by linarith only [h]
  exact_mod_cast e

theorem Comparison.positive (c : Comparison μ k l p n) (h : p < n) : l < k := by
  have e := c.balance
  omega

end

/-! ## Density from a spanning period group -/

section
variable {B : Type*} [AddCommGroup B] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Saturate an additive period group by nonzero integers. -/
def sat (g : B →+ E) : Set E := {x | ∃ (a : B) (n : ℤ), n ≠ 0 ∧ (n : ℝ) • x = g a}

theorem sat_add {g : B →+ E} {x y : E} (h : x ∈ sat g) (k : y ∈ sat g) : x+y ∈ sat g := by
  obtain ⟨a,n,h,e⟩ := h
  obtain ⟨b,m,k,v⟩ := k
  refine ⟨m • a + n • b,n*m,mul_ne_zero h k,?_⟩
  rw [Int.cast_mul,smul_add,map_add,map_zsmul,map_zsmul,← e,← v,
    ← Int.cast_smul_eq_zsmul ℝ,← Int.cast_smul_eq_zsmul ℝ,smul_smul,smul_smul,mul_comm]

theorem sat_rat {g : B →+ E} {x : E} (h : x ∈ sat g) (q : ℚ) : (q : ℝ) • x ∈ sat g := by
  obtain ⟨a,n,h,e⟩ := h
  have d : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  refine ⟨q.num • a,n*q.den,mul_ne_zero h (by exact_mod_cast q.den_ne_zero),?_⟩
  rw [map_zsmul,← Int.cast_smul_eq_zsmul ℝ,← e,smul_smul,smul_smul,Int.cast_mul,
    Int.cast_natCast,Rat.cast_def]
  congr 1
  field_simp

theorem sat_dense {g : B →+ E} (span : Submodule.span ℝ (range g) = ⊤) : Dense (sat g) := by
  have gen (a : B) : g a ∈ closure (sat g) :=
    subset_closure (show g a ∈ sat g from ⟨a,1,one_ne_zero,by simp⟩)
  intro x
  have X : x ∈ Submodule.span ℝ (range g) := by rw [span]; trivial
  change x ∈ closure (sat g)
  induction X using Submodule.span_induction with
  | mem v h => obtain ⟨a,rfl⟩ := h; exact gen a
  | zero => simpa using gen 0
  | add x y _ _ hx hy =>
    have h : (x,y) ∈ closure (sat g ×ˢ sat g) := by rw [closure_prod_eq]; exact ⟨hx,hy⟩
    exact map_mem_closure (f := fun p : E × E => p.1 + p.2) (x := (x,y))
      (continuous_fst.add continuous_snd) h (fun _ z => sat_add z.1 z.2)
  | smul r x _ hx =>
    apply (Rat.denseRange_cast (𝕜 := ℝ)).induction_on
      (p := fun s => s • x ∈ closure (sat g)) r
    · exact isClosed_closure.preimage (continuous_id.smul continuous_const)
    intro q
    exact map_mem_closure (continuous_const.smul continuous_id) hx (fun _ z => sat_rat z q)

end

/-! ## Definite periods in reversed orientation -/

section
variable {B P N : Type*} [AddCommGroup B] [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup N] [NormedSpace ℝ N]

/-- A period marking in the reversed orientation. The harmonic
self-dual part is denoted by P, the anti-self-dual part by N. -/
structure Periods (Q : B → B → ℤ) (P N : Type*) [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup N] [NormedSpace ℝ N] where
  g : B →+ P × N
  span : Submodule.span ℝ (range g) = ⊤
  square : ∀ x, (Q x x : ℝ) = ‖(g x).2‖^2 - ‖(g x).1‖^2

theorem Periods.vanish {Q : B → B → ℤ} (H : Periods Q P N) (p : ∀ x, x ≠ 0 → 0 < Q x x) :
    Subsingleton P := by
  let C := {y : P × N | ‖y.1‖ ≤ ‖y.2‖}
  have h : IsClosed C := isClosed_le continuous_fst.norm continuous_snd.norm
  have s (x : B) : H.g x ∈ C := by
    by_cases a : x = 0
    · subst x; simp [C]
    have e : (0:ℝ) < (Q x x : ℝ) := by exact_mod_cast p x a
    rw [H.square] at e
    change ‖(H.g x).1‖ ≤ ‖(H.g x).2‖
    nlinarith [norm_nonneg (H.g x).1,norm_nonneg (H.g x).2]
  have k : sat H.g ⊆ C := by
    rintro y ⟨x,n,u,b⟩
    have a := s x
    rw [← b] at a
    change ‖(n : ℝ) • y.1‖ ≤ ‖(n : ℝ) • y.2‖ at a
    rw [norm_smul,norm_smul] at a
    exact le_of_mul_le_mul_left a (norm_pos_iff.mpr (by exact_mod_cast u))
  have z (x : P) : x = 0 := by
    have v : (x,(0:N)) ∈ C := closure_minimal k h (sat_dense H.span _)
    simpa [C] using v
  exact ⟨fun x y => (z x).trans (z y).symm⟩

theorem Periods.nonzero {Q : B → B → ℤ} [Nontrivial B]
    (H : Periods Q P N) (p : ∀ x, x ≠ 0 → 0 < Q x x) : Nontrivial N := by
  obtain ⟨x,hx⟩ := exists_ne (0:B)
  have e : (0:ℝ) < (Q x x : ℝ) := by exact_mod_cast p x hx
  rw [H.square] at e
  refine ⟨(H.g x).2,0,?_⟩
  intro h
  rw [h,norm_zero] at e
  nlinarith [sq_nonneg ‖(H.g x).1‖]

end

/-! ## Passage to Fredholm spaces -/

section
variable {V Z : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Only one direction of each comparison with the Sobolev spaces
is needed. The finite kernel and cokernel use real dimensions. -/
def Harmonic (D : V →L[ℝ] Z) (k l : ℕ) : Prop :=
  ∃ (i : (Fin k → ℝ) →ₗ[ℝ] V) (j : (Fin l → ℝ) →ₗ[ℝ] Z),
    Function.Injective i ∧ (∀ a, D (i a) = 0) ∧
      ∀ z, ∃ v b, z = D v + j b

theorem Harmonic.index {D : V →L[ℝ] Z} {k l : ℕ}
    (data : Harmonic D k l) (fin : D.IsFredholm) (p : l < k) :
    finrank ℝ (Z ⧸ D.range) < finrank ℝ D.ker := by
  obtain ⟨i,j,u,v,h⟩ := data
  let a := i.codRestrict D.ker (fun x => v x)
  let b := D.range.mkQ.comp j
  have A : Function.Injective a := fun x y e => u (congrArg Subtype.val e)
  have B : Function.Surjective b := by
    intro z
    obtain ⟨w,rfl⟩ := D.range.mkQ_surjective z
    obtain ⟨r,t,e⟩ := h w
    refine ⟨t,?_⟩
    rw [e,map_add]
    have q : D.range.mkQ (D r) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr ⟨r,rfl⟩
    rw [q,zero_add]; rfl
  have : Module.Finite ℝ D.ker := fin.finite_ker
  have r := LinearMap.finrank_le_finrank_of_injective A
  have s := LinearMap.finrank_le_finrank_of_surjective B
  simp only [Module.finrank_pi, Fintype.card_fin] at r s
  exact s.trans_lt (p.trans_le r)

end

/-! ## Positivity -/

section
variable {V Z : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable {B : Type*} [AddCommGroup B]
  {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

/-- The common summand d counts harmonic terms that occur on both
sides of the signature operator. A harmonic real 2-form occurs twice
in real dimensions after complexification. -/
def Hodge (Q : B → B → ℤ) (μ : Measure X) [IsFiniteMeasure μ] (D : V →L[ℝ] Z) : Prop :=
  ∃ (P N : Type) (_ : NormedAddCommGroup P) (_ : NormedSpace ℝ P)
    (_ : NormedAddCommGroup N) (_ : NormedSpace ℝ N)
    (_ : FiniteDimensional ℝ P) (_ : FiniteDimensional ℝ N) (k l d : ℕ),
    Nonempty (Periods Q P N) ∧ Harmonic D k l ∧
    Nonempty (Comparison μ k l (d + 2 * finrank ℝ P) (d + 2 * finrank ℝ N))

theorem Hodge.index [Nontrivial B] {Q : B → B → ℤ} {D : V →L[ℝ] Z}
    (h : Hodge Q μ D) (pos : ∀ x, x ≠ 0 → 0 < Q x x) (fin : D.IsFredholm) :
    finrank ℝ (Z ⧸ D.range) < finrank ℝ D.ker := by
  obtain ⟨P,N,p,p',n,n',a,b,k,l,d,⟨m⟩,data,⟨c⟩⟩ := h
  have : Subsingleton P := m.vanish pos
  have : Nontrivial N := m.nonzero pos
  apply data.index fin
  apply c.positive
  have r : finrank ℝ P = 0 := Module.finrank_zero_of_subsingleton
  have s : 0 < finrank ℝ N := Module.finrank_pos
  omega

end

end ChiralHeat
end
