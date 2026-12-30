module

public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# A local heat ratio in four dimensions

Pair symmetry exchanges two Clifford factors in the potential. Trace
orthogonality then reduces the signed square of the potential to the
same curvature contraction as the square of the connection. The ratio
is −8. The two relevant coefficients can also be computed from the first
two radial transport equations, with genuine derivatives along rays.

The formulas use unordered curvature indices, as in the expansion of
the ordered sum in Vassilevich, arXiv:hep-th/0306138, (4.28).
This module treats the local calculation only.
The input giving the transport equations themselves is explicit.

Chen Yanxi (@yxchen-leo) and OpenAI Codex (gpt-6.3-astra).
-/

open Set Filter Topology
open scoped BigOperators
noncomputable section
namespace ChiralHeat
open scoped Kronecker
open Matrix

/-! ## A Clifford frame and its six pair products -/

abbrev Idx := Bool × Fin 3
abbrev S := Fin 2 × Fin 2
abbrev A := Matrix S S ℂ
abbrev AA := Matrix (S × S) (S × S) ℂ
abbrev Curv := Idx → Idx → ℂ
abbrev Two := Matrix (Fin 2) (Fin 2) ℂ

/-- The only traces of the Clifford representation needed below. -/
structure Frame where
  Q : A
  g : Idx → A
  balance : trace Q = 0
  plain : ∀ i, trace (g i) = 0
  chiral : ∀ i, trace (Q * g i) = 0
  gram : ∀ i j, trace (g i * g j) = if i = j then -4 else 0

def pauli : Fin 3 → Two :=
  ![!![Complex.I,0;0,-Complex.I],!![0,-1;1,0],!![0,Complex.I;Complex.I,0]]

def chir : Two := !![1,0;0,-1]

def gen (i : Idx) : A := (if i.1 then -(1 : Two) else -chir) ⊗ₖ pauli i.2

theorem pauli_tr (i : Fin 3) : trace (pauli i) = 0 := by
  fin_cases i
  all_goals simp [pauli,Matrix.trace,Fin.sum_univ_two]

theorem pauli_gram (i j : Fin 3) :
    trace (pauli i * pauli j) = if i = j then -2 else 0 := by
  fin_cases i <;> fin_cases j
  all_goals norm_num [pauli,Matrix.trace,Fin.sum_univ_two,Matrix.mul_apply,Complex.I_mul_I]

theorem gen_gram (i j : Idx) : trace (gen i * gen j) = if i = j then -4 else 0 := by
  rw [gen,gen,← mul_kronecker_mul,trace_kronecker,pauli_gram]
  rcases i with ⟨a,i⟩
  rcases j with ⟨b,j⟩
  cases a <;> cases b <;> by_cases h : i = j
  all_goals norm_num [h,chir,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply]

/-- In the basis of pairs 01, 02, 03 and 23, 31, 12. The second
row of pairs consists of the Hodge duals of the first. -/
def spinFrame : Frame := by
  refine ⟨chir ⊗ₖ (1 : Two),gen,?_,?_,?_,gen_gram⟩
  · rw [trace_kronecker]; simp [chir,Matrix.trace,Fin.sum_univ_two]
  · intro i; rw [gen,trace_kronecker,pauli_tr,mul_zero]
  intro i
  rw [gen,← mul_kronecker_mul,one_mul,trace_kronecker,pauli_tr,mul_zero]

def c0 : A := (!![0,-1;1,0] : Two) ⊗ₖ (1 : Two)
def c (i : Fin 3) : A := (!![0,1;1,0] : Two) ⊗ₖ pauli i

def gamma : Fin 4 → A := Fin.cons c0 c

def leftIndex (i : Idx) : Fin 4 := if i.1 then (i.2 + 1).succ else 0
def rightIndex (i : Idx) : Fin 4 := if i.1 then (i.2 + 2).succ else i.2.succ

theorem pairs (i : Idx) :
    gamma (leftIndex i) * gamma (rightIndex i) = gen i := by
  rcases i with ⟨a,i⟩
  cases a
  · simp only [gamma,leftIndex,rightIndex,gen,Bool.false_eq_true,ite_false,Fin.cons_zero,
      Fin.cons_succ,c0,c,← mul_kronecker_mul,one_mul]
    congr 1
    ext a b
    fin_cases a <;> fin_cases b <;> norm_num [chir,Matrix.mul_apply,Fin.sum_univ_two]
  simp only [gamma,leftIndex,rightIndex,gen,ite_true,Fin.cons_succ,c,← mul_kronecker_mul]
  have hp : pauli (i + 1) * pauli (i + 2) = -pauli i := by
    fin_cases i
    · change (!![0,-1;1,0] : Two) * !![0,Complex.I;Complex.I,0] = -!![Complex.I,0;0,-Complex.I]
      ext a b
      fin_cases a <;> fin_cases b <;> norm_num [Matrix.mul_apply,Fin.sum_univ_two]
    · change (!![0,Complex.I;Complex.I,0] : Two) * !![Complex.I,0;0,-Complex.I] = -!![0,-1;1,0]
      ext a b
      fin_cases a <;> fin_cases b <;> norm_num [Matrix.mul_apply,Fin.sum_univ_two,Complex.I_mul_I]
    change (!![Complex.I,0;0,-Complex.I] : Two) * !![0,-1;1,0] = -!![0,Complex.I;Complex.I,0]
    ext a b
    fin_cases a <;> fin_cases b <;> norm_num [Matrix.mul_apply,Fin.sum_univ_two]
  have b : (!![0,1;1,0] : Two) * !![0,1;1,0] = 1 := by
    ext a b
    fin_cases a <;> fin_cases b <;> norm_num [Matrix.one_apply,Matrix.mul_apply,Fin.sum_univ_two]
  rw [b,hp]
  ext x y
  simp [kroneckerMap_apply]

/-! ## Exchange of tensor factors -/

theorem kr_sum {ι : Type*} [Fintype ι] (a : A) (b : ι → A) :
    a ⊗ₖ (∑ i, b i) = ∑ i, a ⊗ₖ b i := by
  ext u v
  simp only [kroneckerMap_apply,Matrix.sum_apply,Finset.mul_sum]

theorem sum_kr {ι : Type*} [Fintype ι] (a : ι → A) (b : A) :
    (∑ i, a i) ⊗ₖ b = ∑ i, a i ⊗ₖ b := by
  ext u v
  simp only [kroneckerMap_apply,Matrix.sum_apply,Finset.sum_mul]

def spin (f : Frame) (R : Curv) (i : Idx) : A :=
  ∑ j, (R i j / 2) • f.g j

def twist (f : Frame) (R : Curv) : AA := ∑ i, f.g i ⊗ₖ spin f R i

def ch (f : Frame) : AA := f.Q ⊗ₖ (1 : A)

def tens (a : A) : AA := (a ⊗ₖ (1 : A)) + ((1 : A) ⊗ₖ a)

/-- Pair symmetry is used only here. -/
theorem exchange (f : Frame) {R : Curv} (h : ∀ i j, R i j = R j i) :
    twist f R = ∑ i, spin f R i ⊗ₖ f.g i := by
  simp only [twist,spin,kr_sum,sum_kr,kronecker_smul,smul_kronecker]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [h j i]

theorem twist_square (f : Frame) {R : Curv} (h : ∀ i j, R i j = R j i) :
    trace (ch f * (twist f R * twist f R)) =
      -4 * ∑ i, trace (f.Q * (spin f R i * spin f R i)) := by
  rw [exchange f h,Finset.mul_sum]
  simp only [ch,Finset.sum_mul,Finset.mul_sum,trace_sum,← mul_kronecker_mul,one_mul,
    trace_kronecker,f.gram]
  simp only [mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [← Finset.sum_mul,mul_comm,Finset.mul_sum]

theorem twist_trace (f : Frame) (R : Curv) : trace (ch f * twist f R) = 0 := by
  simp only [ch,twist,Finset.mul_sum,trace_sum,← mul_kronecker_mul,trace_kronecker,f.chiral,
    zero_mul,Finset.sum_const_zero]

theorem spin_trace (f : Frame) (R : Curv) (i : Idx) : trace (spin f R i) = 0 := by
  simp only [spin,trace_sum,trace_smul,f.plain,smul_zero,Finset.sum_const_zero]

theorem curvature_square (f : Frame) (a : A) (h : trace a = 0) :
    trace (ch f * (tens a * tens a)) = 4 * trace (f.Q * (a*a)) := by
  simp only [ch,tens,mul_add,add_mul,trace_add,← mul_kronecker_mul,one_mul,mul_one,
    trace_kronecker,trace_one,h,f.balance,zero_mul,mul_zero,add_zero]
  norm_num [S,mul_comm]

/-! ## Signed trace of the local coefficient -/

theorem ch_trace (f : Frame) : trace (ch f) = 0 := by
  rw [ch,trace_kronecker,f.balance,zero_mul]

def shifted {ι : Type*} [Fintype ι] [DecidableEq ι] (s : ℂ) (K : Matrix ι ι ℂ) :
    Matrix ι ι ℂ := s • (1 : Matrix ι ι ℂ) + K

theorem shift_trace {ι : Type*} [Fintype ι] [DecidableEq ι] (s : ℂ)
    (Q K : Matrix ι ι ℂ) (a : trace Q = 0) (b : trace (Q * K) = 0) :
    trace (Q * shifted s K) = 0 := by
  rw [shifted,mul_add,mul_smul_comm,mul_one,trace_add,trace_smul,a,b,smul_zero,zero_add]

theorem shift_square {ι : Type*} [Fintype ι] [DecidableEq ι] (s : ℂ)
    (Q K : Matrix ι ι ℂ) (a : trace Q = 0) (b : trace (Q * K) = 0) :
    trace (Q * (shifted s K * shifted s K)) = trace (Q * (K*K)) := by
  simp only [shifted,mul_add,add_mul,mul_smul_comm,smul_mul_assoc,one_mul,mul_one,
    trace_add,trace_smul,a,b,smul_zero,zero_add,add_zero]

/-- Pointwise terms of a Laplace-type heat coefficient. The scalar,
linear and differentiated endomorphism terms have zero signed trace
in the cases below. Curvature is indexed by unordered pairs. -/
def coefficient {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u v : ℂ) (E H : Matrix ι ι ℂ) (F : Idx → Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  u • (1 : Matrix ι ι ℂ) + v • E + H +
    (1/2 : ℂ) • (E*E) + (1/6 : ℂ) • ∑ i, F i * F i

theorem coefficient_trace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u v : ℂ) (Q E H : Matrix ι ι ℂ) (F : Idx → Matrix ι ι ℂ)
    (q : trace Q = 0) (e : trace (Q * E) = 0) (h : trace (Q * H) = 0) :
    trace (Q * coefficient u v E H F) =
      trace (Q * (E * E)) / 2 + (∑ i, trace (Q * (F i * F i))) / 6 := by
  simp only [coefficient,mul_add,mul_smul_comm,mul_one,trace_add,trace_smul,
    q,e,h,smul_eq_mul,mul_zero,zero_add]
  rw [Finset.mul_sum,trace_sum]
  ring

/-- The same data enter both coefficients. -/
structure Geometry where
  R : Curv
  symm : ∀ i j, R i j = R j i
  T : Curv
  s : ℂ
  h : ℂ
  u : ℂ
  v : ℂ

def simple (f : Frame) (a : Geometry) : ℂ :=
  trace (f.Q * coefficient a.u a.v (shifted a.s 0) (shifted a.h 0) (spin f a.R))

def doubled (f : Frame) (a : Geometry) : ℂ :=
  trace (ch f * coefficient a.u a.v (shifted a.s (twist f a.R)) (shifted a.h (twist f a.T))
    (fun i => tens (spin f a.R i)))

theorem simple_eq (f : Frame) (a : Geometry) :
    simple f a = (∑ i, trace (f.Q * (spin f a.R i * spin f a.R i))) / 6 := by
  have b : trace (f.Q * 0) = 0 := by simp
  rw [simple,coefficient_trace _ _ _ _ _ _ f.balance (shift_trace _ _ _ f.balance b)
    (shift_trace _ _ _ f.balance b),shift_square _ _ _ f.balance b]
  simp

theorem local_ratio (f : Frame) (a : Geometry) :
    doubled f a = -8 * simple f a := by
  rw [doubled,coefficient_trace _ _ _ _ _ _ (ch_trace f)
    (shift_trace _ _ _ (ch_trace f) (twist_trace f a.R))
    (shift_trace _ _ _ (ch_trace f) (twist_trace f a.T)),
    shift_square _ _ _ (ch_trace f) (twist_trace f a.R),twist_square f a.symm,simple_eq]
  simp_rw [fun i => curvature_square f (spin f a.R i) (spin_trace f a.R i)]
  rw [← Finset.mul_sum]
  ring

/-! ## Second derivatives along rays -/

/-- A genuine second derivative along a coordinate line, with the
intermediate derivative defined on a neighborhood. -/
def Jet (f : ℝ → ℂ) (a b c : ℂ) : Prop :=
  ∃ d : ℝ → ℂ, f 0 = a ∧ d 0 = b ∧
    (∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt f (d t) t) ∧ HasDerivAt d c 0

/-! ## Scalar operations -/

section
variable {f g : ℝ → ℂ} {a b c u v w : ℂ}

theorem Jet.compare (h : Jet f a b c) (l : Jet g u v w)
    (r : f =ᶠ[𝓝 (0:ℝ)] g) : c = w := by
  obtain ⟨d,_,_,hf,h⟩ := h
  obtain ⟨e,_,_,hg,l⟩ := l
  apply h.unique
  apply l.congr_of_eventuallyEq
  filter_upwards [hf,hg,r.eventuallyEq_nhds] with t tf tg eq
  exact tf.unique (tg.congr_of_eventuallyEq eq)

theorem Jet.add (h : Jet f a b c) (l : Jet g u v w) :
    Jet (fun t => f t + g t) (a+u) (b+v) (c+w) := by
  obtain ⟨d,rfl,rfl,hf,h⟩ := h
  obtain ⟨e,rfl,rfl,hg,l⟩ := l
  exact ⟨fun t => d t + e t,rfl,rfl,(hf.and hg).mono fun _ i => i.1.add i.2,h.add l⟩

theorem Jet.mul (h : Jet f a b c) (l : Jet g u v w) :
    Jet (fun t => f t * g t) (a*u) (b*u+a*v) (c*u+2*b*v+a*w) := by
  obtain ⟨d,rfl,rfl,hf,h⟩ := h
  obtain ⟨e,rfl,rfl,hg,l⟩ := l
  refine ⟨fun t => d t * g t + f t * e t,rfl,rfl,(hf.and hg).mono fun _ i => i.1.fun_mul i.2,?_⟩
  convert! (h.fun_mul hg.self_of_nhds).add (hf.self_of_nhds.fun_mul l) using 1
  ring

theorem Jet.const (a : ℂ) : Jet (fun _ => a) a 0 0 := by
  exact ⟨fun _ => 0,rfl,rfl,Eventually.of_forall fun _ => hasDerivAt_const ..,hasDerivAt_const ..⟩

theorem Jet.coord : Jet (fun t : ℝ => (t : ℂ)) 0 1 0 := by
  refine ⟨fun _ => 1,by simp,rfl,Eventually.of_forall (fun t => ?_),hasDerivAt_const ..⟩
  simpa only [Complex.ofReal_one] using (hasDerivAt_id' t).ofReal_comp

theorem Jet.sum {ι : Type*} [Fintype ι] {F : ι → ℝ → ℂ} {a b c : ι → ℂ}
    (h : ∀ i, Jet (F i) (a i) (b i) (c i)) :
    Jet (fun t => ∑ i, F i t) (∑ i, a i) (∑ i, b i) (∑ i, c i) := by
  choose d z p u v using h
  refine ⟨fun t => ∑ i, d i t,by simp only [z],by simp only [p],?_,?_⟩
  · filter_upwards [eventually_all.mpr u] with t ht
    exact HasDerivAt.fun_sum fun i _ => ht i
  exact HasDerivAt.fun_sum fun i _ => v i

theorem Jet.quadratic (h : Jet f 0 b c) (l : Jet g 0 v w) :
    Jet (fun t => f t * g t) 0 0 (2*b*v) := by
  simpa using h.mul l

theorem Jet.weight (h : Jet f a b c) (l : Jet g 0 0 w) :
    Jet (fun t => f t * g t) 0 0 (a*w) := by
  simpa using h.mul l

theorem Jet.radial (h : Jet f a b c) (l : Jet g b c w) :
    Jet (fun t => f t + t * g t) a (2*b) (3*c) := by
  have k := h.add (Jet.coord.mul l)
  simpa only [zero_mul,one_mul,mul_zero,add_zero,zero_add,two_mul,
    show c + (1+1)*c = 3*c by ring] using k

end

/-! ## Connection and metric contributions -/

section
variable {m : Type} [Fintype m]

theorem jet_sum {ι : Type*} [Fintype ι] {F : ι → ℝ → ℂ} {c : ι → ℂ}
    (h : ∀ i, Jet (F i) 0 0 (c i)) :
    Jet (fun t => ∑ i, F i t) 0 0 (∑ i, c i) := by
  simpa using Jet.sum h

/-- Matrix derivatives, stated in entries to be independent of matrix norms. -/
def HasSlope (A : ℝ → Matrix m m ℂ) (B : Matrix m m ℂ) : Prop :=
  ∀ i j, ∃ c, Jet (fun t => A t i j) 0 (B i j) c

theorem HasSlope.prod {A B : ℝ → Matrix m m ℂ} {C D : Matrix m m ℂ}
    (a : HasSlope A C) (b : HasSlope B D) (i j : m) :
    Jet (fun t => (A t * B t) i j) 0 0 (2 * (C * D) i j) := by
  simp only [Matrix.mul_apply,Finset.mul_sum,← mul_assoc]
  apply jet_sum
  intro k
  obtain ⟨_,c⟩ := a i k
  obtain ⟨_,d⟩ := b k j
  exact c.quadratic d

theorem HasSlope.trace {A B : ℝ → Matrix m m ℂ} {C D : Matrix m m ℂ}
    (a : HasSlope A C) (b : HasSlope B D) (Q : Matrix m m ℂ) :
    Jet (fun t => Matrix.trace (Q * (A t * B t))) 0 0 (2 * Matrix.trace (Q * (C * D))) := by
  simp only [Matrix.trace,diag_apply,Finset.mul_sum]
  apply jet_sum
  intro i
  rw [Matrix.mul_apply,Finset.mul_sum]
  simp only [Matrix.mul_apply (M := Q)]
  apply jet_sum
  intro j
  rw [mul_left_comm]
  exact (Jet.const (Q i j)).weight (a.prod b j i)

/-- Connection coefficients and inverse metric along one coordinate ray. -/
def lineTrace (Q : Matrix m m ℂ) (G : Fin 4 → Fin 4 → ℝ → ℂ)
    (A : Fin 4 → ℝ → Matrix m m ℂ) (t : ℝ) : ℂ :=
  ∑ i, ∑ j, G i j t * trace (Q * (A i t * A j t))

theorem line_trace (Q : Matrix m m ℂ) {G : Fin 4 → Fin 4 → ℝ → ℂ}
    {A : Fin 4 → ℝ → Matrix m m ℂ} {L : Fin 4 → Matrix m m ℂ}
    (g : ∀ i j, ∃ b c, Jet (G i j) (if i = j then 1 else 0) b c)
    (h : ∀ i, HasSlope (A i) (L i)) :
    Jet (lineTrace Q G A) 0 0 (∑ i, 2 * trace (Q * (L i * L i))) := by
  have k (i j : Fin 4) :
      Jet (fun t => G i j t * trace (Q * (A i t * A j t))) 0 0
        ((if i = j then 1 else 0) * (2 * trace (Q * (L i * L j)))) := by
    obtain ⟨_,_,l⟩ := g i j
    exact l.weight ((h i).trace (h j) Q)
  have b := jet_sum (fun i => jet_sum (k i))
  simp only [ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true] at b
  exact b

/-- Row i is the derivative of the connection in direction i in
normal coordinates and radial gauge. -/
def connection (F : Idx → Matrix m m ℂ) (i j : Fin 4) : Matrix m m ℂ :=
  (1/2 : ℂ) • (!![0,F (false,0),F (false,1),F (false,2);
    -F (false,0),0,F (true,2),-F (true,1);
    -F (false,1),-F (true,2),0,F (true,0);
    -F (false,2),F (true,1),-F (true,0),0] i j)

theorem connection_square (Q : Matrix m m ℂ) (F : Idx → Matrix m m ℂ) :
    (∑ i, ∑ j, 2 * trace (Q * (connection F i j * connection F i j))) =
      ∑ i, trace (Q * (F i * F i)) := by
  unfold Idx at *
  rw [Fintype.sum_prod_type]
  simp [connection,Fin.sum_univ_succ,smul_mul_assoc,mul_smul_comm,trace_smul]
  ring

end

/-! ## The first two transport equations -/

section
variable {m : Type} [Fintype m]

/-- Ray data for the first two heat transport equations, after division
by the scalar volume factor. Only the signed trace of the first transport
equation is used. The linear terms in connection and potential have zero
signed trace. The second transport equation is needed only at the center. -/
structure Transport (Q E : Matrix m m ℂ) (F : Idx → Matrix m m ℂ) where
  G : Fin 4 → Fin 4 → Fin 4 → ℝ → ℂ
  A : Fin 4 → Fin 4 → ℝ → Matrix m m ℂ
  u : Fin 4 → ℝ → ℂ
  H : Fin 4 → ℂ
  U : Matrix m m ℂ
  metric : ∀ i j k, ∃ b c, Jet (G i j k) (if j = k then 1 else 0) b c
  radial : ∀ i j, HasSlope (A i j) (connection F i j)
  twice : ∀ i, ∃ b w, Jet (u i) (trace (Q * E)) b (H i) ∧ Jet (deriv (u i)) b (H i) w
  first : ∀ i, ∀ᶠ t in 𝓝 (0:ℝ),
    u i t + t * deriv (u i) t = lineTrace Q (G i) (A i) t
  second : 2 * trace (Q * U) = (∑ i, H i) + trace (Q * (E * E))

theorem Transport.laplacian {Q E : Matrix m m ℂ} {F : Idx → Matrix m m ℂ}
    (L : Transport Q E F) :
    3 * ∑ i, L.H i = ∑ i, trace (Q * (F i * F i)) := by
  rw [← connection_square,Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  obtain ⟨b,w,h,g⟩ := L.twice i
  exact (h.radial g).compare (line_trace Q (L.metric i) (L.radial i)) (L.first i)

theorem Transport.value {Q E : Matrix m m ℂ} {F : Idx → Matrix m m ℂ}
    (L : Transport Q E F) :
    trace (Q * L.U) =
      trace (Q * (E*E)) / 2 + (∑ i, trace (Q * (F i * F i))) / 6 := by
  rw [← L.laplacian]
  linear_combination (norm := ring) (1/2 : ℂ) * L.second

end

/-! ## The ratio from transport -/

abbrev Untwisted (f : Frame) (a : Geometry) :=
  Transport f.Q (shifted a.s 0) (spin f a.R)

abbrev Twisted (f : Frame) (a : Geometry) :=
  Transport (ch f) (shifted a.s (twist f a.R)) (fun i => tens (spin f a.R i))

theorem untwisted_value {f : Frame} {a : Geometry} (h : Untwisted f a) :
    trace (f.Q * h.U) = simple f a := by
  have b : trace (f.Q * 0) = 0 := by simp
  exact h.value.trans (coefficient_trace _ _ _ _ _ _ f.balance
    (shift_trace _ _ _ f.balance b) (shift_trace _ _ _ f.balance b)).symm

theorem twisted_value {f : Frame} {a : Geometry} (h : Twisted f a) :
    trace (ch f * h.U) = doubled f a := by
  exact h.value.trans (coefficient_trace _ _ _ _ _ _ (ch_trace f)
    (shift_trace _ _ _ (ch_trace f) (twist_trace f a.R))
    (shift_trace _ _ _ (ch_trace f) (twist_trace f a.T))).symm

theorem transport_ratio {f : Frame} {a : Geometry} (h : Untwisted f a) (g : Twisted f a) :
    trace (ch f * g.U) = -8 * trace (f.Q * h.U) := by
  rw [untwisted_value h,twisted_value g,local_ratio]

end ChiralHeat
end
