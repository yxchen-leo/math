module

public import Math.Library.Analysis.InitialHeat
public import Math.Library.Analysis.HeatIndex
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Identifying the signed trace from three local coefficients

Derive the diagonal expansion and its integrable error from finitely
many coordinate expressions whose phase vanishes on the part of the
diagonal in their support. The signed trace only needs identification
of the coefficients in degrees zero, one and two. Integrability of all
terms and an O(t) bound for the tail are proved.

InCharts includes geometric, spectral and transport hypotheses. The
rank identity is conditional on those data and on the three local
coefficient identifications.

Chen Yanxi (@yxchen-leo) and OpenAI Codex (gpt-6.3-astra).
-/

open Set Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
noncomputable section
namespace TraceBalance

/-! ## Finite diagonal expansions -/

section
variable {X Z : Type} [MeasurableSpace X] [MeasurableSpace Z]
  {μ : Measure X} [IsFiniteMeasure μ] {ν : Measure Z} [IsFiniteMeasure ν]
variable {κ : Type} {c : κ → ℝ} {k l N n : ℕ}

structure UpTo (μ : Measure X) [IsFiniteMeasure μ] (k N : ℕ) (c : κ → ℝ) (a : ℕ → X → ℝ) : Prop where
  coefficients : ∀ j, Integrable (a j) μ
  realize : ∃ Q : Parametrix μ k c, ∀ t, 0 < t → ∀ᵐ x ∂μ,
    Q.K t x x = ∑ j ∈ Finset.range (N+1), weight j 2 t * a j x

def block (a : ℕ → X × Fin n → ℝ) (j : ℕ) (x : X) := ∑ i, a j (x,i)

theorem UpTo.integrable {a : ℕ → X × Fin n → ℝ} (h : UpTo (copies μ n) k N c a)
    (j : ℕ) : Integrable (block a j) μ := by
  have g := (h.coefficients j).integral_prod_left
  exact g.congr (ae_of_all _ fun x => integral_count _)

theorem UpTo.expansion {a : ℕ → X × Fin n → ℝ} (h : UpTo (copies μ n) k N c a) :
    ∃ Q : Parametrix (copies μ n) k c, ∀ t, 0 < t → ∀ᵐ x ∂μ,
      fiber Q t x = ∑ j ∈ Finset.range (N+1), weight j 2 t * block a j x := by
  obtain ⟨Q,d⟩ := h.realize
  refine ⟨Q,fun t ht => ?_⟩
  filter_upwards [Measure.ae_ae_of_ae_prod (d t ht)] with x hx
  unfold fiber block
  simp only [Measure.ae_count_iff.mp hx,Finset.mul_sum]
  rw [Finset.sum_comm]

theorem tail_weight {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) (j : ℕ) :
    |weight (3+j) 2 t| ≤ t := by
  have p := ht.1
  have a : weight (3+j) 2 t = t ^ j * t := by
    unfold weight
    rw [pow_add]
    field_simp
  rw [a,abs_of_nonneg (by positivity)]
  exact mul_le_of_le_one_left p.le (pow_le_one₀ p.le ht.2)

theorem tail_control {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) (cut : 2 ≤ N)
    (a : ℕ → ℝ) (u : a 0 = 0) (v : a 1 = 0) :
    |(∑ j ∈ Finset.range (N+1), weight j 2 t * a j) - a 2| ≤
      (∑ j ∈ Finset.range (N-2), |a (3+j)|) * t := by
  have p := ht.1
  have r : weight 2 2 t = 1 := by unfold weight; field_simp
  have e : (∑ j ∈ Finset.range 3, weight j 2 t * a j) = a 2 := by
    norm_num [Finset.sum_range_succ,u,v,r]
  rw [show N+1 = 3+(N-2) by omega,Finset.sum_range_add,e,add_sub_cancel_left,
    Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (tail_weight ht j) (abs_nonneg _)

end

/-! ## Low coefficients determine the signed trace -/

section
variable {X Z : Type} [MeasurableSpace X] [MeasurableSpace Z]
  {μ : Measure X} [IsFiniteMeasure μ] {ν : Measure Z} [IsFiniteMeasure ν]
variable {κ : Type} {c : κ → ℝ} {k l N n : ℕ}

def balanceCoeff (a b : ℕ → X × Fin n → ℝ) (j : ℕ) (x : X) := block a j x - block b j x

theorem UpTo.bounds {a b : ℕ → X × Fin n → ℝ}
    (h : UpTo (copies μ n) k N c a) (r : UpTo (copies μ n) l N c b)
    (cut : 2 ≤ N) (u : ∀ᵐ x ∂μ, balanceCoeff a b 0 x = 0)
    (v : ∀ᵐ x ∂μ, balanceCoeff a b 1 x = 0) :
    Integrable (balanceCoeff a b 2) μ ∧
      ∃ (P : Parametrix (copies μ n) k c) (M : Parametrix (copies μ n) l c) (D : X → ℝ),
        Integrable D μ ∧ ∀ t ∈ Ioc (0:ℝ) 1, ∀ᵐ x ∂μ,
          |fiber P t x - fiber M t x - balanceCoeff a b 2 x| ≤ D x * t := by
  obtain ⟨P,p⟩ := h.expansion
  obtain ⟨M,m⟩ := r.expansion
  have e (j : ℕ) : Integrable (balanceCoeff a b j) μ := (h.integrable j).sub (r.integrable j)
  refine ⟨e 2,P,M,fun x => ∑ j ∈ Finset.range (N-2), |balanceCoeff a b (3+j) x|,?_,?_⟩
  · exact integrable_finsetSum _ (fun j _ => (e (3+j)).abs)
  intro t ht
  filter_upwards [p t ht.1,m t ht.1,u,v] with x px mx ux vx
  rw [px,mx,← Finset.sum_sub_distrib]
  simp only [← mul_sub]
  exact tail_control ht cut (fun j => balanceCoeff a b j x) ux vx

theorem UpTo.heat {m : Type} [Fintype m] [DecidableEq m] [Countable κ]
    {a b : ℕ → X × Fin (Fintype.card m) → ℝ}
    (h : UpTo (copies μ _) k N c a) (r : UpTo (copies μ _) l N c b)
    (cut : 2 ≤ N) (pos : ∀ i, 0 ≤ c i)
    (u : ∀ᵐ x ∂μ, balanceCoeff a b 0 x = 0)
    (v : ∀ᵐ x ∂μ, balanceCoeff a b 1 x = 0)
    {Q : Matrix m m ℂ} {E U : X → Matrix m m ℂ} {w : X → ℝ}
    (q : Matrix.trace Q = 0) (e : ∀ x, Matrix.trace (Q * E x) = 0)
    (l2 : ∀ᵐ x ∂μ, balanceCoeff a b 2 x = w x * (Matrix.trace (Q * U x)).re) :
    ChiralHeat.HeatData μ w k l Q E U := by
  obtain ⟨g,P,M,D,i,d⟩ := h.bounds r cut u v
  refine ⟨g.congr l2,κ,inferInstance,c,P,M,D,pos,i,?_⟩
  intro t ht
  filter_upwards [d t ht,l2] with x hx ax
  rw [ChiralHeat.trace_expansion q (e x),← ax]
  exact hx

end

/-! ## The expansion on a coordinate cover -/

section
variable {X Z : Type} [MeasurableSpace X] [MeasurableSpace Z]
  {μ : Measure X} [IsFiniteMeasure μ] {ν : Measure Z} [IsFiniteMeasure ν]
variable {E J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  [MeasurableSpace J] [MeasurableSingletonClass J] [Fintype J] {d : ℕ}
variable {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {N : ℕ}
  (A : KernelAtlas J E X d) (D : J → PairOp E F G)
  (H : ∀ j, LocalHeat (D j) N 2) (L : J → F →L[ℝ] ℝ)

def KernelAtlas.center (j : J) (x : X) := A.y j x + ∑ i, A.p i j x • A.v i

def KernelAtlas.coeff (i : ℕ) (x : X) := ∑ j, L j ((H j).a i (A.center j x))

def KernelAtlas.Centered : Prop :=
  ∀ x, ∀ j, A.center j x ∈ (H j).S → (H j).σ (A.center j x) = 0

theorem KernelAtlas.integrable_coeff {κ : Type} [Countable κ] (b : HilbertBasis κ ℝ (Lp ℝ 2 μ))
    (face : ∀ j i x, A.L i x = 0 → x ∉ (H j).S) (i : ℕ) :
    Integrable (A.coeff D H L i) μ := by
  let f := fun j => (L j) ∘ (H j).a i
  have sub (j : J) : tsupport (f j) ⊆ (H j).S :=
    (tsupport_comp_subset (map_zero (L j)) _).trans ((H j).box i)
  have r : A.Regular f := by
    refine ⟨fun j => contDiff_infty.mp ((L j).contDiff.comp ((H j).regular i)) d,?_⟩
    intro k j x hx
    have h : x ∉ tsupport (f j) := fun w => face j k x hx (sub j w)
    exact (notMem_tsupport_iff_eventuallyEq.mp h).eq_of_nhds
  obtain ⟨_,a⟩ := A.compact b r fun j =>
    (H j).compact.of_isClosed_subset (isClosed_tsupport _) (sub j)
  exact a.integrable

omit [BorelSpace E] [SecondCountableTopology E] [MeasurableSingletonClass J] in
theorem KernelAtlas.diagonal (z : A.Centered D H) (t : ℝ) (x : X) :
    A.packets (fun j => (H j).main (L j) d) t x x =
      ∑ i ∈ Finset.range (N+1), weight i 2 t * A.coeff D H L i x := by
  have h (j : J) : Packet ((H j).main (L j) d) t (A.center j x) =
      ∑ i ∈ Finset.range (N+1), weight i 2 t * L j ((H j).a i (A.center j x)) := by
    rw [(H j).main_eq,series,map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases p : A.center j x ∈ (H j).S
    · simp [layer,bell,z x j p]
    · have w : A.center j x ∉ tsupport ((H j).a i) := fun g => p ((H j).box i g)
      simp [layer,(notMem_tsupport_iff_eventuallyEq.mp w).eq_of_nhds]
  change (∑ j, Packet ((H j).main (L j) d) t (A.center j x)) = _
  simp only [h,coeff,Finset.mul_sum]
  rw [Finset.sum_comm]

end

/-! ## Passage from the weak operator to all diagonal coefficients -/

section
variable {X Z : Type} [MeasurableSpace X] [MeasurableSpace Z]
  {μ : Measure X} [IsFiniteMeasure μ] {ν : Measure Z} [IsFiniteMeasure ν]
variable {E J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  [MeasurableSpace J] [MeasurableSingletonClass J] [Fintype J] {d : ℕ}
variable {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {N : ℕ}
  (A : KernelAtlas J E X d) (D : J → PairOp E F G)
  (H : ∀ j, LocalHeat (D j) N 2) (L : J → F →L[ℝ] ℝ)
variable [TopologicalSpace X] [BorelSpace X] [CompactSpace X] [T2Space X] [μ.WeaklyRegular]

theorem KernelAtlas.all_orders {κ : Type} [Countable κ] {k : ℕ} (c : κ → ℝ)
    (b : HilbertBasis (Fin k ⊕ κ) ℝ (Lp ℝ 2 μ))
    (cut : 2 + d ≤ N) (face : ∀ j i x, A.L i x = 0 → x ∉ (H j).S) (z : A.Centered D H)
    {C : ℝ} (start : Concentrates μ (A.packets (fun j => (H j).main (L j) d)) C)
    (weak : ∀ t ∈ Ioc (0:ℝ) 1, ∀ i, WeakColumn
      (A.packets (fun j => (H j).main (L j) d) t) (A.applied D H L t) (b i) (spectrum k c i)) :
    UpTo μ k N c (A.coeff D H L) := by
  obtain ⟨Q,g,_⟩ := A.from_columns D H L c b cut face start weak
  refine ⟨A.integrable_coeff D H L b face,Q,fun t _ => ?_⟩
  rw [g]
  exact ae_of_all _ (A.diagonal D H L z t)

end

/-! ## A fixed four-dimensional formulation -/

section
variable {X Z : Type} [MeasurableSpace X] [MeasurableSpace Z]
  {μ : Measure X} [IsFiniteMeasure μ] {ν : Measure Z} [IsFiniteMeasure ν]
variable {κ : Type} {c : κ → ℝ} {k l N n : ℕ}

def InCharts (μ : Measure X) [IsFiniteMeasure μ] (k N : ℕ) (c : κ → ℝ)
    (a : ℕ → X → ℝ) : Prop :=
  ∃ (_ : TopologicalSpace X) (_ : BorelSpace X) (_ : CompactSpace X) (_ : T2Space X)
    (_ : μ.WeaklyRegular)
    (J : Type) (_ : MeasurableSpace J) (_ : MeasurableSingletonClass J) (_ : Fintype J)
    (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E)
    (_ : MeasurableSpace E) (_ : BorelSpace E) (_ : SecondCountableTopology E)
    (F : Type) (_ : NormedAddCommGroup F) (_ : NormedSpace ℝ F)
    (G : Type) (_ : NormedAddCommGroup G) (_ : NormedSpace ℝ G)
    (A : KernelAtlas J E X 4) (D : J → PairOp E F G)
    (H : ∀ j, LocalHeat (D j) N 2) (L : J → F →L[ℝ] ℝ)
    (b : HilbertBasis (Fin k ⊕ κ) ℝ (Lp ℝ 2 μ)) (C : ℝ),
    (∀ j i x, A.L i x = 0 → x ∉ (H j).S) ∧ A.Centered D H ∧
    Concentrates μ (A.packets (fun j => (H j).main (L j) 4)) C ∧
    (∀ t ∈ Ioc (0:ℝ) 1, ∀ i, WeakColumn
      (A.packets (fun j => (H j).main (L j) 4) t) (A.applied D H L t) (b i) (spectrum k c i)) ∧
    a = A.coeff D H L

theorem InCharts.promote [Countable κ] {a : ℕ → X → ℝ} (h : InCharts μ k N c a)
    (cut : 6 ≤ N) : UpTo μ k N c a := by
  obtain ⟨t,b,g,i,reg,J,mJ,q,fJ,E,nE,sE,mE,bE,C2,F,nF,sF,G,nG,sG,A,D,H,L,v,C,r,z,u,w,rfl⟩ := h
  exact A.all_orders D H L c v cut r z u w

def LocalData (μ : Measure X) [IsFiniteMeasure μ] (w : X → ℝ) (k l : ℕ)
    {m : Type} [Fintype m] [DecidableEq m] (Q : Matrix m m ℂ) (U : X → Matrix m m ℂ) : Prop :=
  ∃ (ι : Type) (_ : Countable ι) (L : ι → ℝ) (N : ℕ)
    (a b : ℕ → X × Fin (Fintype.card m) → ℝ),
    6 ≤ N ∧ (∀ i, 0 ≤ L i) ∧
    InCharts (copies μ _) k N L a ∧ InCharts (copies μ _) l N L b ∧
    (∀ᵐ x ∂μ, balanceCoeff a b 0 x = 0) ∧
    (∀ᵐ x ∂μ, balanceCoeff a b 1 x = 0) ∧
    (∀ᵐ x ∂μ, balanceCoeff a b 2 x = w x * (Matrix.trace (Q * U x)).re)

theorem LocalData.heat {m : Type} [Fintype m] [DecidableEq m]
    {Q : Matrix m m ℂ} {E U : X → Matrix m m ℂ} {w : X → ℝ}
    (h : LocalData μ w k l Q U) (q : Matrix.trace Q = 0) (e : ∀ x, Matrix.trace (Q * E x) = 0) :
    ChiralHeat.HeatData μ w k l Q E U := by
  obtain ⟨ι,i,L,r,a,b,cut,p,t,s,u,v,z⟩ := h
  exact (t.promote cut).heat (s.promote cut) (by omega) p u v q e z

end

/-! ## The two spin comparisons -/

section
variable {X Z : Type} [MeasurableSpace X] [MeasurableSpace Z]
  {μ : Measure X} [IsFiniteMeasure μ] {ν : Measure Z} [IsFiniteMeasure ν]
variable {κ : Type} {c : κ → ℝ} {k l N n : ℕ}
open ChiralHeat Matrix

structure LocalComparison (μ : Measure X) [IsFiniteMeasure μ] (k l p n : ℕ) where
  f : Frame
  a : X → Geometry
  w : X → ℝ
  u : ∀ x, Untwisted f (a x)
  v : ∀ x, Twisted f (a x)
  spinor : LocalData μ w k l f.Q (fun x => (u x).U)
  forms : LocalData μ w p n (ch f) (fun x => (v x).U)

def LocalComparison.toComparison {p : ℕ} (A : LocalComparison μ k l p n) :
    Comparison μ k l p n where
  f := A.f
  a := A.a
  w := A.w
  u := A.u
  v := A.v
  spinor := A.spinor.heat A.f.balance (fun x =>
    shift_trace _ _ _ A.f.balance (by simp))
  forms := A.forms.heat (ch_trace _) (fun x =>
    shift_trace _ _ _ (ch_trace _) (twist_trace _ _))

theorem LocalComparison.balance {p : ℕ} (A : LocalComparison μ k l p n) :
    p + 8*k = n + 8*l :=
  A.toComparison.balance

end

/-! ## Harmonic data and a map to the earlier criterion -/

section
variable {X : Type} [MeasurableSpace X]
  {μ : Measure X} [IsFiniteMeasure μ]
open ChiralHeat Module
variable {V Z : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] {B : Type*} [AddCommGroup B]

def LocalHodge (Q : B → B → ℤ) (μ : Measure X) [IsFiniteMeasure μ] (D : V →L[ℝ] Z) : Prop :=
  ∃ (P N : Type) (_ : NormedAddCommGroup P) (_ : NormedSpace ℝ P)
    (_ : NormedAddCommGroup N) (_ : NormedSpace ℝ N)
    (_ : FiniteDimensional ℝ P) (_ : FiniteDimensional ℝ N) (k l d : ℕ),
    Nonempty (Periods Q P N) ∧ Harmonic D k l ∧
    Nonempty (LocalComparison μ k l (d + 2 * finrank ℝ P) (d + 2 * finrank ℝ N))

theorem LocalHodge.promote {Q : B → B → ℤ} {D : V →L[ℝ] Z}
    (h : LocalHodge Q μ D) : Hodge Q μ D := by
  obtain ⟨P,N,p,p',n,n',a,b,k,l,d,m,data,⟨c⟩⟩ := h
  exact ⟨P,N,p,p',n,n',a,b,k,l,d,m,data,⟨c.toComparison⟩⟩

end

end TraceBalance
end
