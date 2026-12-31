module

public import Math.Library.Analysis.MovingFrames
public import Math.Library.Analysis.NormalMeasure
public import Math.Library.Analysis.GreenDomain
public import Math.Library.Analysis.HeatDiagonal

@[expose] public section

/-!
# A direct comparison on a single Hilbert domain

Pass from the paired Green operators and moving normal coordinates to the
two heat traces. The two nullities now come from the same operator
used in the index inequality. Positive chirality is its domain, so
the graph called Minus in GreenPair is the square on that domain.
The hypotheses include the geometry of the charts and the first
three local coefficient identifications.

Chen Yanxi (@yxchen-leo) and OpenAI Codex (gpt-6.3-astra).
-/

open Set Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
noncomputable section
namespace TraceBalance

/-! ## Testing a column in the operator graph -/

section
variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

def ColumnIn (μ : Measure X) (Q : Lp ℝ 2 μ → Lp ℝ 2 μ → Prop)
    (K T : X → X → ℝ) : Prop :=
  ∀ᵐ y ∂μ, ∃ f g, Q f g ∧ (∀ᵐ x ∂μ, f x = K x y) ∧ (∀ᵐ x ∂μ, g x = T x y)

omit [IsFiniteMeasure μ] in
theorem ColumnIn.test {K T : X → X → ℝ} {Q : Lp ℝ 2 μ → Lp ℝ 2 μ → Prop}
    (p : ColumnIn μ Q K T) {ι : Type} {c : ι → ℝ} {k : ℕ}
    {b : HilbertBasis (Fin k ⊕ ι) ℝ (Lp ℝ 2 μ)}
    (h : GreenPair.Diagonalizes Q k c b) (i : Fin k ⊕ ι) :
    WeakColumn K T (b i) (spectrum k c i) := by
  filter_upwards [p] with y hy
  obtain ⟨f,g,e,u,v⟩ := hy
  have eq (a : Lp ℝ 2 μ) (B : X → X → ℝ) (w : ∀ᵐ x ∂μ, a x = B x y) :
      (∫ x, B x y * b i x ∂μ) = ⟪b i, a⟫ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [w] with x hx
    rw [Real.inner_apply,hx,mul_comm]
  rw [eq g T v,eq f K u]
  exact h f g e i

end

/-! ## A shared phase on the coordinate supports -/

section
variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
variable {E J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  [MeasurableSpace J] [MeasurableSingletonClass J] [Fintype J] {d : ℕ}
variable {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {N : ℕ}
  (A : KernelAtlas J E X d) (D : J → PairOp E F G)
  (H : ∀ j, LocalHeat (D j) N 2) (L : J → F →L[ℝ] ℝ)

def KernelAtlas.z (j : J) (x y : X) := A.y j y + ∑ i, A.p i j x • A.v i

def KernelAtlas.biCoeff (i : ℕ) (x y : X) := ∑ j, L j ((H j).a i (A.z j x y))

def KernelAtlas.Shared (σ : X → X → ℝ) : Prop :=
  (∀ x, σ x x = 0) ∧ ∀ j x y, A.z j x y ∈ (H j).S → (H j).σ (A.z j x y) = σ x y

omit [BorelSpace E] [SecondCountableTopology E] [MeasurableSingletonClass J] in
omit [Fintype J] in
theorem KernelAtlas.shared_center {σ : X → X → ℝ} (h : A.Shared D H σ) :
    A.Centered D H := by
  intro x j p
  exact (h.2 j x x p).trans (h.1 x)

omit [BorelSpace E] [SecondCountableTopology E] [MeasurableSingletonClass J] in
theorem KernelAtlas.off_diagonal {σ : X → X → ℝ} (h : A.Shared D H σ) (t : ℝ) (x y : X) :
    A.packets (fun j => (H j).main (L j) d) t x y =
      shortTime 2 (σ x) (fun i : Fin (N+1) => A.biCoeff D H L i.val x) t y := by
  have g (j : J) : Packet ((H j).main (L j) d) t (A.z j x y) =
      ∑ i : Fin (N+1), t⁻¹^2 * Real.exp (-t⁻¹ * σ x y) *
        (t^i.val * L j ((H j).a i.val (A.z j x y))) := by
    rw [(H j).main_eq,series,map_sum,← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases p : A.z j x y ∈ (H j).S
    · simp only [layer,bell,weight,Pi.smul_apply,Pi.smul_apply',h.2 j x y p,map_smul,smul_eq_mul]
      ring
    · have w : A.z j x y ∉ tsupport ((H j).a i.val) := fun r => p ((H j).box _ r)
      simp [layer,(notMem_tsupport_iff_eventuallyEq.mp w).eq_of_nhds]
  change (∑ j, Packet ((H j).main (L j) d) t (A.z j x y)) = _
  simp only [g,shortTime,biCoeff,Finset.mul_sum]
  rw [Finset.sum_comm]

end

/-! ## The initial limit in radial coordinates -/

section
variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
variable {E J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  [MeasurableSpace J] [MeasurableSingletonClass J] [Fintype J] {d : ℕ}
variable {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {N : ℕ}
  (A : KernelAtlas J E X d) (D : J → PairOp E F G)
  (H : ∀ j, LocalHeat (D j) N 2) (L : J → F →L[ℝ] ℝ)
variable [TopologicalSpace X]

structure KernelAtlas.Geometry (μ : Measure X) (σ : X → X → ℝ) (l : ℕ) (B : ℝ) : Prop where
  positive : 0 ≤ B
  shared : A.Shared D H σ
  row : ∀ᵐ x ∂μ, ∃ r : RadiusLaw μ 2 l (σ x)
    (fun i : Fin (N+1) => A.biCoeff D H L i.val x) B, r.Centred x
  col : ∀ᵐ y ∂μ, Nonempty (RadiusLaw μ 2 l (fun x => σ x y)
    (fun (i : Fin (N+1)) x => A.biCoeff D H L i.val x y) B)

def KernelAtlas.geometryMeasure {σ : X → X → ℝ} {l : ℕ} {B : ℝ}
    (h : A.Geometry D H L μ σ l B) :
    NormalMeasure μ (A.packets (fun j => (H j).main (L j) d)) 2 N l B where
  positive := h.positive
  σ := σ
  a := fun i => A.biCoeff D H L i.val
  formula := A.off_diagonal D H L h.shared
  row := h.row
  col := h.col

omit [MeasurableSingletonClass J] in
theorem KernelAtlas.concentration {σ : X → X → ℝ} {l : ℕ} {B : ℝ}
    (h : A.Geometry D H L μ σ l B) :
    Concentrates μ (A.packets (fun j => (H j).main (L j) d)) (l * ((N+1 : ℝ)*B)) := by
  exact (A.geometryMeasure D H L h).concentrates (A.packets_controlled _)

end

/-! ## Compactly supported smooth sections -/

section
variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
variable {E J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  [MeasurableSpace J] [MeasurableSingletonClass J] [Fintype J] {d : ℕ}
variable {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {N : ℕ}
  (A : KernelAtlas J E X d) (D : J → PairOp E F G)
  (H : ∀ j, LocalHeat (D j) N 2) (L : J → F →L[ℝ] ℝ)

def KernelAtlas.Tests (μ : Measure X) (Q : Lp ℝ 2 μ → Lp ℝ 2 μ → Prop) : Prop :=
  ∀ f : J → E → F, (∀ j, ContDiff ℝ ∞ (f j)) →
    (∀ j, tsupport (f j) ⊆ (H j).S) →
    (∀ i j, (H i).σ = (H j).σ → (H i).a = (H j).a → f i = f j) →
    ColumnIn μ Q (A.kernel (fun j x => L j (f j x)))
      (A.kernel (fun j x => L j ((D j).lap (f j) x)))

omit [BorelSpace E] [SecondCountableTopology E] [MeasurableSingletonClass J] [Fintype J]
    [MeasurableSpace E] [MeasurableSpace J] in
theorem LocalHeat.series_support (j : J) (t : ℝ) :
    tsupport (series N 2 (H j).σ (H j).a t) ⊆ (H j).S := by
  apply closure_minimal _ (H j).compact.isClosed
  intro x hx
  by_contra h
  have b (i : ℕ) : (H j).a i x = 0 :=
    (notMem_tsupport_iff_eventuallyEq.mp (fun q => h ((H j).box i q))).eq_of_nhds
  exact hx (by simp [series,layer,b])

omit [IsFiniteMeasure μ] [BorelSpace E] [SecondCountableTopology E] [MeasurableSingletonClass J] in
theorem KernelAtlas.columns {Q : Lp ℝ 2 μ → Lp ℝ 2 μ → Prop}
    (h : A.Tests D H L μ Q) (t : ℝ) :
    ColumnIn μ Q (A.packets (fun j => (H j).main (L j) d) t) (A.applied D H L t) := by
  let f := fun j => series N 2 (H j).σ (H j).a t
  have b : A.packets (fun j => (H j).main (L j) d) t =
      A.kernel (fun j x => L j (f j x)) := by
    apply congrArg A.kernel
    exact funext fun j => funext fun x => (H j).main_eq (L j) d t x
  rw [b]
  apply h f
  · intro j
    exact ContDiff.sum (f := fun i => layer i 2 (H j).σ ((H j).a i) t)
      fun i _ => layer_smooth (H j).phase ((H j).regular i) _ _ _
  · exact fun j => LocalHeat.series_support D H j t
  · intro i j s a
    unfold f
    rw [s,a]

end

/-! ## Normal coordinates and the weak heat problem -/

section
variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
variable {κ : Type} {k l N : ℕ}

def NormalCoordinates (μ : Measure X) [IsFiniteMeasure μ] (N : ℕ)
    (Q : Lp ℝ 2 μ → Lp ℝ 2 μ → Prop)
    (a : ℕ → X → ℝ) : Prop :=
  ∃ (_ : TopologicalSpace X) (_ : BorelSpace X) (_ : CompactSpace X) (_ : T2Space X)
    (_ : μ.WeaklyRegular)
    (J : Type) (_ : MeasurableSpace J) (_ : MeasurableSingletonClass J) (_ : Fintype J)
    (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E)
    (_ : MeasurableSpace E) (_ : BorelSpace E) (_ : SecondCountableTopology E)
    (F : Type) (_ : NormedAddCommGroup F) (_ : NormedSpace ℝ F)
    (G : Type) (_ : NormedAddCommGroup G) (_ : NormedSpace ℝ G)
    (_ : FiniteDimensional ℝ E) (_ : CompleteSpace F)
    (A : KernelAtlas J E X 4) (D : J → PairOp E F G)
    (C : ∀ j, MovingChart (D j) 2) (u : J → E → F)
    (r : ∀ j, ContDiff ℝ ∞ (u j)) (L : J → F →L[ℝ] ℝ) (σ : X → X → ℝ) (l : ℕ) (B : ℝ),
    let H := fun j => (C j).build N (r j)
    (∀ j i x, A.L i x = 0 → x ∉ (C j).frame.K) ∧ A.Geometry D H L μ σ l B ∧
    A.Tests D H L μ Q ∧ a = A.coeff D H L

theorem NormalCoordinates.toCharts {Q : Lp ℝ 2 μ → Lp ℝ 2 μ → Prop}
    {a : ℕ → X → ℝ} (p : NormalCoordinates μ N Q a) {c : κ → ℝ}
    {b : HilbertBasis (Fin k ⊕ κ) ℝ (Lp ℝ 2 μ)}
    (e : GreenPair.Diagonalizes Q k c b) : InCharts μ k N c a := by
  obtain ⟨t,bx,g,i,reg,J,mJ,q,fJ,E,nE,sE,mE,bE,C2,F,nF,sF,G,nG,sG,fd,cm,A,D,C,u,r,L,σ,l,B,h⟩ := p
  let H := fun j => (C j).build N (r j)
  obtain ⟨face,geo,col,eq⟩ := h
  refine ⟨t,bx,g,i,reg,J,mJ,q,fJ,E,nE,sE,mE,bE,C2,F,nF,sF,G,nG,sG,A,D,H,L,b,_,
    face,A.shared_center D H geo.shared,A.concentration D H L geo,?_,eq⟩
  exact fun t _ => (A.columns D H L col t).test e

end

/-! ## The positive chirality domain -/

section
variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
variable {κ : Type} {k l N : ℕ}
open Module GreenPair

abbrev HilbertFields (μ : Measure X) (r : ℕ) := Lp ℝ 2 (copies μ r)

def DirectData (μ : Measure X) [IsFiniteMeasure μ] (w : X → ℝ) (k l : ℕ)
    {m : Type} [Fintype m] [DecidableEq m] (Q : Matrix m m ℂ) (U : X → Matrix m m ℂ)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (J T : V →L[ℝ] HilbertFields μ (Fintype.card m)) : Prop :=
  ∃ (W : Type) (_ : NormedAddCommGroup W) (_ : NormedSpace ℝ W) (_ : CompleteSpace W)
    (K D : W →L[ℝ] HilbertFields μ (Fintype.card m))
    (N : ℕ) (a b : ℕ → X × Fin (Fintype.card m) → ℝ),
    6 ≤ N ∧ EllipticData J T K D ∧ finrank ℝ T.ker = k ∧ finrank ℝ D.ker = l ∧
    NormalCoordinates (copies μ _) N (Minus J T) a ∧
    NormalCoordinates (copies μ _) N (Plus J T) b ∧
    (∀ᵐ x ∂μ, balanceCoeff a b 0 x = 0) ∧
    (∀ᵐ x ∂μ, balanceCoeff a b 1 x = 0) ∧
    (∀ᵐ x ∂μ, balanceCoeff a b 2 x = w x * (Matrix.trace (Q * U x)).re)

end

/-! ## Exact nullities -/

section
variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
variable {κ : Type} {k l N : ℕ}
open Module GreenPair
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  {w : X → ℝ} {m : Type} [Fintype m] [DecidableEq m]
  {Q : Matrix m m ℂ} {U : X → Matrix m m ℂ}
  {J T : V →L[ℝ] HilbertFields μ (Fintype.card m)}

theorem DirectData.promote (h : DirectData μ w k l Q U J T) :
    LocalData μ w k l Q U := by
  obtain ⟨W,s,s',cs,K,D,N,a,b,cut,e,r,t,p,q,z,o,g⟩ := h
  obtain ⟨ι,i,c,M,P,pos,f,j⟩ := e.spectrum t r
  exact ⟨ι,i,c,N,a,b,cut,fun x => (pos x).le,p.toCharts j,q.toCharts f,z,o,g⟩

theorem DirectData.index (h : DirectData μ w k l Q U J T) :
    T.IsFredholm ∧ finrank ℝ T.ker = k ∧
      finrank ℝ (HilbertFields μ (Fintype.card m) ⧸ T.range) = l := by
  obtain ⟨W,s,s',cs,K,D,N,a,b,cut,e,r,t,_⟩ := h
  have g := e.domain
  have : CompleteSpace T.range := g.closed.completeSpace_coe
  refine ⟨e.estimate.hilbert e.compact g.left,r,?_⟩
  exact (T.range.quotientEquivOfIsCompl _ T.range.isCompl_orthogonal).finrank_eq.trans
    ((e.core.rank e.coestimate e.coinjective).trans t)

omit [CompleteSpace V] in
theorem DirectData.inclusion (h : DirectData μ w k l Q U J T) :
    Function.Injective J ∧ IsCompactOperator J := by
  obtain ⟨W,s,s',cs,K,D,N,a,b,cut,e,_⟩ := h
  exact ⟨e.injective,e.compact⟩

end

/-! ## The second operator -/

section
variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
variable {κ : Type} {k l N : ℕ}
open Module GreenPair

def GreenData (μ : Measure X) [IsFiniteMeasure μ] (w : X → ℝ) (k l : ℕ)
    {m : Type} [Fintype m] [DecidableEq m] (Q : Matrix m m ℂ) (U : X → Matrix m m ℂ) : Prop :=
  ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : NormedSpace ℝ V) (_ : CompleteSpace V)
    (J T : V →L[ℝ] HilbertFields μ (Fintype.card m)),
    DirectData μ w k l Q U J T

theorem GreenData.promote {w : X → ℝ} {m : Type} [Fintype m] [DecidableEq m]
    {Q : Matrix m m ℂ} {U : X → Matrix m m ℂ} (h : GreenData μ w k l Q U) :
    LocalData μ w k l Q U := by
  obtain ⟨V,v,v',cv,J,T,d⟩ := h
  exact d.promote

end

/-! ## Comparing real dimensions -/

section
variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
open ChiralHeat Module
variable {k l p n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  {J T : V →L[ℝ] HilbertFields μ (Fintype.card S)}

structure DirectComparison (μ : Measure X) [IsFiniteMeasure μ] (k l p n : ℕ)
    (J T : V →L[ℝ] HilbertFields μ (Fintype.card S)) where
  f : Frame
  a : X → ChiralHeat.Geometry
  w : X → ℝ
  u : ∀ x, Untwisted f (a x)
  v : ∀ x, Twisted f (a x)
  spinor : DirectData μ w k l f.Q (fun x => (u x).U) J T
  forms : GreenData μ w p n (ch f) (fun x => (v x).U)

def DirectComparison.toLocal (A : DirectComparison μ k l p n J T) :
    LocalComparison μ k l p n where
  f := A.f
  a := A.a
  w := A.w
  u := A.u
  v := A.v
  spinor := A.spinor.promote
  forms := A.forms.promote

theorem DirectComparison.balance (A : DirectComparison μ k l p n J T) :
    p + 8*k = n + 8*l := by
  exact A.toLocal.balance

end

/-! ## The positive index criterion -/

section
variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
open ChiralHeat Module
variable {k l p n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  {J T : V →L[ℝ] HilbertFields μ (Fintype.card S)}
variable {B : Type*} [AddCommGroup B]

def DirectHodge (Q : B → B → ℤ) (μ : Measure X) [IsFiniteMeasure μ]
    (J T : V →L[ℝ] HilbertFields μ (Fintype.card S)) : Prop :=
  ∃ (P N : Type) (_ : NormedAddCommGroup P) (_ : NormedSpace ℝ P)
    (_ : NormedAddCommGroup N) (_ : NormedSpace ℝ N)
    (_ : FiniteDimensional ℝ P) (_ : FiniteDimensional ℝ N) (k l d : ℕ),
    Nonempty (Periods Q P N) ∧
    Nonempty (DirectComparison μ k l (d + 2 * finrank ℝ P) (d + 2 * finrank ℝ N) J T)

theorem DirectHodge.index [Nontrivial B] {Q : B → B → ℤ}
    (h : DirectHodge Q μ J T) (pos : ∀ x, x ≠ 0 → 0 < Q x x) :
    T.IsFredholm ∧ Function.Injective J ∧ IsCompactOperator J ∧
    finrank ℝ (HilbertFields μ (Fintype.card S) ⧸ T.range) < finrank ℝ T.ker := by
  obtain ⟨P,N,p,p',n,n',a,b,k,l,d,⟨m⟩,⟨c⟩⟩ := h
  have : Subsingleton P := m.vanish pos
  have : Nontrivial N := m.nonzero pos
  obtain ⟨g,u,w⟩ := c.spinor.index
  obtain ⟨inj,compact⟩ := c.spinor.inclusion
  refine ⟨g,inj,compact,?_⟩
  have r : finrank ℝ P = 0 := Module.finrank_zero_of_subsingleton
  have s : 0 < finrank ℝ N := Module.finrank_pos
  have z := c.balance
  omega

end

end TraceBalance
end
