module

public import Math.Library.Analysis.HeatOperator
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section

/-!
# Local heat transport gives a uniformly controlled residual

For a composition of two first-order operators, compute the time
derivative of a finite vector-valued expansion. Its residual consists
of the last coefficient acted on by the operator and the transport
errors at lower orders. Solving the transport recurrence only in a
neighborhood of the zero set of the phase suffices for the estimates.
If the prefactor is t^(-m), truncation at any N ≥ m + d gives a uniform
bound for derivatives of order d of each scalar component.

The phase, smooth coefficients, eikonal identity and local transport
equations are specified by LocalHeat. The result does not presume a
global fundamental solution.

Chen Yanxi (@yxchen-leo) and OpenAI Codex (gpt-6.3-astra).
-/

open Set Filter Topology MeasureTheory
open scoped ContDiff
noncomputable section
namespace TraceBalance

/-! ## Time derivative and one layer -/

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

def weight (j m : ℕ) (t : ℝ) := t^j * t⁻¹ ^ m

theorem positive_power {t : ℝ} (ht : 0 < t) (j : ℕ) :
    HasDerivAt (fun u : ℝ => u ^ j) (t ^ j * (j * t⁻¹)) t := by
  refine (hasDerivAt_pow j t).congr_deriv ?_
  cases j with
  | zero => simp
  | succ j =>
    rw [Nat.succ_sub_one,pow_succ]
    field_simp

theorem negative_power {t : ℝ} (ht : 0 < t) (m : ℕ) :
    HasDerivAt (fun u : ℝ => u⁻¹ ^ m) (t⁻¹ ^ m * (-(m : ℝ) * t⁻¹)) t := by
  simp only [inv_pow]
  refine ((positive_power ht m).inv (pow_pos ht m).ne').congr_deriv ?_
  field_simp

theorem weight_time {t : ℝ} (ht : 0 < t) (j m : ℕ) :
    HasDerivAt (weight j m) (weight j m t * (((j : ℝ)-m) * t⁻¹)) t := by
  refine ((positive_power ht j).mul (negative_power ht m)).congr_deriv ?_
  unfold weight
  ring

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem bell_time {t : ℝ} (ht : 0 < t) (σ : E → ℝ) (x : E) :
    HasDerivAt (fun u => bell σ u x) (bell σ t x * (t⁻¹ ^ 2 * σ x)) t := by
  refine (((hasDerivAt_inv ht.ne').neg.mul_const (σ x)).exp).congr_deriv ?_
  simp [bell,inv_pow]

def layer (j m : ℕ) (σ : E → ℝ) (f : E → F) (t : ℝ) : E → F :=
  weight j m t • (bell σ t • f)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem layer_time {t : ℝ} (ht : 0 < t) (j m : ℕ) (σ : E → ℝ) (f : E → F) (x : E) :
    HasDerivAt (fun u => layer j m σ f u x)
      ((weight j m t * bell σ t x * (((j : ℝ)-m) * t⁻¹ + t⁻¹ ^ 2 * σ x)) • f x) t := by
  have h := ((weight_time ht j m).mul (bell_time ht σ x)).smul_const (f x)
  simp only [layer,Pi.smul_apply,Pi.smul_apply',smul_smul]
  refine h.congr_deriv ?_
  congr 1
  ring

theorem layer_smooth {σ : E → ℝ} {f : E → F}
    (h : ContDiff ℝ ∞ σ) (hf : ContDiff ℝ ∞ f) (j m : ℕ) (t : ℝ) :
    ContDiff ℝ ∞ (layer j m σ f t) :=
  ((bell_smooth h t).smul hf).const_smul _

theorem weight_next {t : ℝ} (ht : 0 < t) (j m : ℕ) : weight (j+1) (m+1) t = weight j m t := by
  unfold weight
  rw [pow_succ,pow_succ]
  field_simp

theorem PairOp.heat_layer {D : PairOp E F G} {σ : E → ℝ} {f : E → F}
    (h : ContDiff ℝ ∞ σ) (hf : ContDiff ℝ ∞ f) {S : Set E} (e : D.Eikonal σ S)
    (b : tsupport f ⊆ S) (j m : ℕ) {t : ℝ} (ht : 0 < t) (x : E) :
    HasDerivAt (fun u => layer j m σ f u x)
      (layer j m σ (D.lap f) t x + layer j (m+1) σ (D.transport σ f j m) t x -
        D.lap (layer j m σ f t) x) t := by
  refine (layer_time ht j m σ f x).congr_deriv ?_
  have a : ContDiff ℝ ∞ (bell σ t • f) := (bell_smooth h t).smul hf
  unfold layer
  rw [D.const a,D.exponential h hf]
  simp only [weight,pow_succ,Pi.smul_apply,Pi.smul_apply',Pi.add_apply,Pi.sub_apply,
    transport,e.square_eq b]
  module

end

/-! ## Telescoping and the remaining terms -/

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

def PairOp.error (D : PairOp E F G) (σ : E → ℝ) (a : ℕ → E → F) (m : ℕ) :
    ℕ → E → F
  | 0 => D.transport σ (a 0) 0 m
  | j+1 => D.lap (a j) + D.transport σ (a (j+1)) (j+1) m

def series (N m : ℕ) (σ : E → ℝ) (a : ℕ → E → F) (t : ℝ) (x : E) :=
  ∑ j ∈ Finset.range (N+1), layer j m σ (a j) t x

def PairOp.remainder (D : PairOp E F G) (N m : ℕ) (σ : E → ℝ)
    (a : ℕ → E → F) (t : ℝ) (x : E) :=
  layer N m σ (D.lap (a N)) t x + series N (m+1) σ (D.error σ a m) t x

theorem PairOp.spatial_sum (D : PairOp E F G) {σ : E → ℝ} {a : ℕ → E → F}
    (h : ContDiff ℝ ∞ σ) (r : ∀ j, ContDiff ℝ ∞ (a j))
    (N m : ℕ) (t : ℝ) (x : E) :
    D.lap (series N m σ a t) x =
      ∑ j ∈ Finset.range (N+1), D.lap (layer j m σ (a j) t) x := by
  unfold series
  rw [D.sum (f := fun j => layer j m σ (a j) t) (s := Finset.range (N+1))
    (fun j _ => layer_smooth h (r j) j m t)]

theorem PairOp.telescope (D : PairOp E F G) (σ : E → ℝ) (a : ℕ → E → F)
    (N m : ℕ) {t : ℝ} (ht : 0 < t) (x : E) :
    (∑ j ∈ Finset.range (N+1), (layer j m σ (D.lap (a j)) t x +
      layer j (m+1) σ (D.transport σ (a j) j m) t x)) =
      D.remainder N m σ a t x := by
  unfold remainder series
  induction N with
  | zero => simp [error]
  | succ n ih =>
    rw [Finset.sum_range_succ,Finset.sum_range_succ
      (f := fun j => layer j (m+1) σ (D.error σ a m j) t x) (n := n+1),ih]
    simp only [error,layer,Pi.smul_apply,Pi.smul_apply',Pi.add_apply,weight_next ht,smul_add]
    abel

theorem PairOp.heat_series {D : PairOp E F G} {σ : E → ℝ} {a : ℕ → E → F}
    (h : ContDiff ℝ ∞ σ) (r : ∀ j, ContDiff ℝ ∞ (a j))
    {S : Set E} (e : D.Eikonal σ S) (b : ∀ j, tsupport (a j) ⊆ S)
    (N m : ℕ) {t : ℝ} (ht : 0 < t) (x : E) :
    HasDerivAt (fun u => series N m σ a u x)
      (D.remainder N m σ a t x - D.lap (series N m σ a t) x) t := by
  have w := HasDerivAt.fun_sum (u := Finset.range (N+1))
    (A := fun j u => layer j m σ (a j) u x)
    (fun j _ => PairOp.heat_layer h (r j) e (b j) j m ht x)
  rw [Finset.sum_sub_distrib,D.telescope σ a N m ht x,← D.spatial_sum h r N m t x] at w
  exact w

theorem PairOp.error_smooth (D : PairOp E F G) {σ : E → ℝ} {a : ℕ → E → F}
    (h : ContDiff ℝ ∞ σ) (r : ∀ j, ContDiff ℝ ∞ (a j)) (m j : ℕ) :
    ContDiff ℝ ∞ (D.error σ a m j) := by
  cases j with
  | zero => exact D.transport_smooth h (r _) _ _
  | succ i => exact (D.regular (r _)).add (D.transport_smooth h (r _) _ _)

theorem PairOp.error_support (D : PairOp E F G) (σ : E → ℝ) {a : ℕ → E → F}
    {S : Set E} (b : ∀ j, tsupport (a j) ⊆ S) (m j : ℕ) :
    tsupport (D.error σ a m j) ⊆ S := by
  cases j with
  | zero => exact (D.support_transport σ _ _ _).trans (b _)
  | succ i =>
    exact (tsupport_add _ _).trans
      (union_subset ((D.support _).trans (b i)) ((D.support_transport σ _ _ _).trans (b (i+1))))

end

/-! ## Local geometric data -/

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

structure LocalHeat (D : PairOp E F G) (N m : ℕ) where
  S : Set E
  compact : IsCompact S
  σ : E → ℝ
  phase : ContDiff ℝ ∞ σ
  sign : ∀ x ∈ S, 0 ≤ σ x
  eikonal : D.Eikonal σ S
  a : ℕ → E → F
  regular : ∀ j, ContDiff ℝ ∞ (a j)
  box : ∀ j, tsupport (a j) ⊆ S
  transport : ∀ x ∈ S, σ x = 0 → ∀ j ≤ N, ∀ᶠ y in 𝓝 x, D.error σ a m j y = 0

theorem LocalHeat.off {D : PairOp E F G} {N m : ℕ} (H : LocalHeat D N m)
    {j : ℕ} (hj : j ≤ N) (x : E) (hx : x ∈ tsupport (D.error H.σ H.a m j)) :
    0 < H.σ x := by
  have a := D.error_support H.σ H.box m j hx
  refine lt_of_le_of_ne (H.sign x a) ?_
  intro e
  exact (notMem_tsupport_iff_eventuallyEq.mpr (show D.error H.σ H.a m j =ᶠ[𝓝 x] 0 from
    H.transport x a e.symm j hj)) hx

end

/-! ## Scalar components and uniform bounds -/

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {D : PairOp E F G} {N m : ℕ} (H : LocalHeat D N m) (L : F →L[ℝ] ℝ)

def LocalHeat.pulse (d r s : ℕ) (f : E → F) (h : ContDiff ℝ ∞ f)
    (b : tsupport f ⊆ H.S) : Pulse E d where
  σ := H.σ
  a := L ∘ f
  r := r
  s := s
  phase := contDiff_infty.mp H.phase d
  amplitude := contDiff_infty.mp (L.contDiff.comp h) d
  compact := H.compact.of_isClosed_subset (isClosed_tsupport _)
    ((tsupport_comp_subset (map_zero L) _).trans b)

def LocalHeat.main (d : ℕ) (i : Fin (N+1)) : Pulse E d :=
  H.pulse L d i.val m (H.a i) (H.regular _) (H.box _)

def LocalHeat.residual (d : ℕ) : Option (Fin (N+1)) → Pulse E d
  | none => H.pulse L d N m (D.lap (H.a N)) (D.regular (H.regular N))
      ((D.support _).trans (H.box N))
  | some i => H.pulse L d i.val (m+1) (D.error H.σ H.a m i)
      (D.error_smooth H.phase H.regular _ _) (D.error_support H.σ H.box _ _)

theorem LocalHeat.residual_small {d : ℕ} (cut : m + d ≤ N)
    (i : Option (Fin (N+1))) : (H.residual L d i).Small := by
  cases i with
  | none =>
    left
    refine ⟨cut,fun x hx => H.sign x ?_⟩
    exact H.box N (D.support _ (tsupport_comp_subset (map_zero L) _ hx))
  | some i =>
    right
    intro x hx
    exact H.off (Nat.le_of_lt_succ i.isLt) x (tsupport_comp_subset (map_zero L) _ hx)

theorem LocalHeat.main_eq (d : ℕ) (t : ℝ) (x : E) :
    Packet (H.main L d) t x = L (series N m H.σ H.a t x) := by
  unfold series
  rw [← Fin.sum_univ_eq_sum_range,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp [LocalHeat.main,pulse,Pulse.term,layer,weight]

theorem LocalHeat.residual_eq (d : ℕ) (t : ℝ) (x : E) :
    Packet (H.residual L d) t x = L (D.remainder N m H.σ H.a t x) := by
  unfold Packet PairOp.remainder series
  rw [Fintype.sum_option,← Fin.sum_univ_eq_sum_range,map_add,map_sum]
  congr 1
  · simp [residual,pulse,Pulse.term,layer,weight]
  apply Finset.sum_congr rfl
  intro j _
  simp [residual,pulse,Pulse.term,layer,weight]

theorem LocalHeat.evolution (d : ℕ) {t : ℝ} (ht : 0 < t) (x : E) :
    HasDerivAt (fun u => Packet (H.main L d) u x)
      (Packet (H.residual L d) t x - L (D.lap (series N m H.σ H.a t) x)) t := by
  have a := PairOp.heat_series H.phase H.regular H.eikonal H.box N m ht x
  simp only [H.main_eq,H.residual_eq,← map_sub]
  exact L.hasFDerivAt.comp_hasDerivAt t a

theorem LocalHeat.localize (d : ℕ) (x : E) (b : x ∉ H.S) :
    (∀ i, (H.main L d i).a x = 0) ∧ (∀ i, (H.residual L d i).a x = 0) := by
  have w (f : E → F) (g : tsupport f ⊆ H.S) : L (f x) = 0 := by
    have n : x ∉ tsupport f := fun h => b (g h)
    rw [(notMem_tsupport_iff_eventuallyEq.mp n).eq_of_nhds,Pi.zero_apply,map_zero]
  refine ⟨fun i => w (H.a i) (H.box i),?_⟩
  intro i
  cases i with
  | none => exact w (D.lap (H.a N)) ((D.support _).trans (H.box N))
  | some i => exact w (D.error H.σ H.a m i) (D.error_support H.σ H.box _ _)

theorem LocalHeat.remainder_bound {d : ℕ} (cut : m + d ≤ N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioc (0:ℝ) 1, ∀ x,
      ‖iteratedFDeriv ℝ d (L ∘ D.remainder N m H.σ H.a t) x‖ ≤ C := by
  have a := packet_uniform (H.residual_small L cut)
  have e (t : ℝ) : Packet (H.residual L d) t = L ∘ D.remainder N m H.σ H.a t :=
    funext (H.residual_eq L d t)
  simpa only [e] using a

end

end TraceBalance
end
