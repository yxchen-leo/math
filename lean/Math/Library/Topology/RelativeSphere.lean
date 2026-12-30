module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Data.List.Nodup
public import Mathlib.Data.Fintype.Card
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# A relative Borsuk-Ulam theorem by binary cochains

Suppose an involution negates V and fixes W in V × W, and negates P
and fixes Q in P × Q. If dim V > dim P and dim W = dim Q, a continuous
equivariant map of the radius R sphere to P × Q that is odd on the
fixed sphere has a zero. The norms are arbitrary, with the product norm
on the source. See RelativeSphere.finite_zero.

The proof constructs a fine cross-polytope cycle by sweeping straight
segments. On signed labels, a coboundary splits into two translates as
soon as admissible nondegenerate faces are free. A first induction on
the fixed directions feeds a second one on the moving directions.
The two inductions use different involutions.

This file uses no manifold, gauge or four-dimensional assumptions.
Chen Yanxi (@yxchen-leo) and OpenAI Codex (gpt-6.3-astra).
-/

open Set Filter Topology Module
noncomputable section
namespace RelativeSphere

/-! ## Binary cochains and a discrete prism -/

section
variable {X Y : Type*}

abbrev Bit := ZMod 2
abbrev Co (X : Type*) := List X → Bit

def pre (x : X) (c : Co X) : Co X := fun s => c (x :: s)

def pull (g : X → Y) (c : Co Y) : Co X := fun s => c (s.map g)

def boundary : List X → Co X → Bit
  | [], _ => 0
  | x :: s, c => c s + boundary s (pre x c)

def δ (c : Co X) : Co X := fun s => boundary s c

@[simp] theorem pre_apply (x : X) (c : Co X) (s : List X) : pre x c s = c (x :: s) := rfl

@[simp] theorem δ_nil (c : Co X) : δ c [] = 0 := rfl

theorem δ_cons (c : Co X) (x : X) (s : List X) :
    δ c (x :: s) = c s + δ (pre x c) s := rfl

theorem pre_δ (c : Co X) (x : X) : pre x (δ c) = c + δ (pre x c) := rfl

@[simp] theorem twice (b : Bit) : b + b = 0 := by
  rw [← two_mul,show (2:Bit) = 0 by decide,zero_mul]

theorem cancel (a b c d : Bit) : (a + b) + (a + c) = d ↔ b + c = d := by
  rw [add_add_add_comm,twice,zero_add]

theorem δ_add (c d : Co X) : δ (c+d) = δ c + δ d := by
  funext s
  induction s generalizing c d
  · simp
  case cons x s ih =>
    rw [Pi.add_apply]
    rw [δ_cons,δ_cons,δ_cons]
    change (c s + d s) + δ (pre x c + pre x d) s = _
    rw [ih,Pi.add_apply,add_add_add_comm]

theorem δδ (c : Co X) : δ (δ c) = 0 := by
  funext s
  induction s generalizing c
  · rfl
  case cons x s ih =>
    rw [δ_cons,pre_δ,δ_add,Pi.add_apply,ih]
    simp

theorem δ_pull (g : X → Y) (c : Co Y) : δ (pull g c) = pull g (δ c) := by
  funext s
  induction s generalizing c
  · rfl
  rename_i x s ih
  change pull g c s + δ (pull g (pre (g x) c)) s = _
  rw [ih]
  rfl

theorem δ_zero : δ (0 : Co X) = 0 := by
  have h := δ_add (0 : Co X) 0
  rw [add_zero] at h
  exact funext fun s => (congrFun h s).trans (twice _)

def prism (f g : X → Y) (c : Co Y) (s : List X) : Bit :=
  match s with
  | [] => 0
  | x :: t => c (f x :: g x :: t.map g) + prism f g (pre (f x) c) t

theorem prism_cons (f g : X → Y) (c : Co Y) (x : X) (s : List X) :
    prism f g c (x :: s) =
      c (f x :: g x :: s.map g) + prism f g (pre (f x) c) s := rfl

theorem prism_add (f g : X → Y) (c d : Co Y) : prism f g (c+d) = prism f g c + prism f g d := by
  funext s
  induction s generalizing c d
  · exact (add_zero 0).symm
  rename_i x s ih
  rw [Pi.add_apply,prism_cons,prism_cons,prism_cons]
  rw [show pre (f x) (c+d) = pre (f x) c + pre (f x) d from rfl,ih,Pi.add_apply,Pi.add_apply,add_add_add_comm]

theorem pre_prism (f g : X → Y) (c : Co Y) (x : X) :
    pre x (prism f g c) =
      pull g (pre (g x) (pre (f x) c)) + prism f g (pre (f x) c) := rfl

theorem prism_identity (f g : X → Y) (c : Co Y) (s : List X) :
    δ (prism f g c) s + prism f g (δ c) s = c (s.map g) + c (s.map f) := by
  induction s generalizing c
  · exact (zero_add _).trans (twice _).symm
  rename_i x s ih
  rw [δ_cons,pre_prism,δ_add,Pi.add_apply,δ_pull,prism_cons,pre_δ,prism_add,Pi.add_apply]
  rw [δ_cons,δ_cons,List.map_cons,List.map_cons,pre_apply]
  unfold pull
  have u := ih (pre (f x) c)
  simp only [pre_apply] at u
  rw [show ∀ a b d p q r : Bit, a + (b + d) + (p + (q + b) + (a + r)) = p + q + (d + r) from
    fun a b d p q r => by
      rw [show a + (b + d) + (p + (q + b) + (a + r)) = p + q + (d + r) + (a+a) + (b+b) by abel]
      simp]
  rw [u]
  rw [← add_assoc,add_assoc _ (c (f x :: s.map g)) (c (f x :: s.map g)),twice,add_zero]

def sweep (P : ℕ → X → Y) : ℕ → Co Y → Co X
  | 0, _ => 0
  | n+1, c => sweep P n c + prism (P n) (P (n+1)) c

def cap (P : ℕ → X → Y) (N : ℕ) (v : Y) (c : Co Y) : Co X :=
  sweep P N c + pull (P N) (pre v c)

theorem sweep_add (P : ℕ → X → Y) (N : ℕ) (c d : Co Y) :
    sweep P N (c+d) = sweep P N c + sweep P N d := by
  induction N
  · simp [sweep]
  rename_i n ih
  rw [sweep,ih,prism_add,sweep,sweep,add_add_add_comm]

theorem cap_add (P : ℕ → X → Y) (N : ℕ) (v : Y) (c d : Co Y) :
    cap P N v (c+d) = cap P N v c + cap P N v d := by
  unfold cap
  rw [sweep_add,show pull (P N) (pre v (c+d)) = pull (P N) (pre v c) + pull (P N) (pre v d) from rfl,add_add_add_comm]

theorem sweep_identity (P : ℕ → X → Y) (N : ℕ) (c : Co Y) :
    δ (sweep P N c) + sweep P N (δ c) = pull (P 0) c + pull (P N) c := by
  induction N
  · funext s
    simp [sweep,δ_zero]
  rename_i n ih
  rw [sweep,sweep,δ_add,add_add_add_comm,ih]
  funext s
  simp only [Pi.add_apply,prism_identity,pull]
  rw [add_add_add_comm,twice,add_zero]

theorem cap_identity (P : ℕ → X → Y) (N : ℕ) (v : Y) (c : Co Y) :
    δ (cap P N v c) + cap P N v (δ c) = pull (P 0) c := by
  unfold cap
  rw [δ_add,δ_pull,pre_δ,add_add_add_comm,sweep_identity]
  funext s
  simp only [pull,Pi.add_apply]
  rw [← add_assoc (δ _ _) (c (List.map (P N) s)),add_comm (δ _ _) (c _),
    add_assoc (c (List.map (P N) s)),twice,add_zero,add_assoc,twice,add_zero]

theorem prism_natural (r : X → X) (t : Y → Y) {f g F G : X → Y}
    (hf : f ∘ r = t ∘ F) (hg : g ∘ r = t ∘ G) (c : Co Y) :
    pull r (prism f g c) = prism F G (pull t c) := by
  funext s
  induction s generalizing c
  · rfl
  rename_i x s ih
  unfold pull
  rw [List.map_cons,prism_cons,prism_cons,List.map_map,hg]
  rw [show f (r x) = t (F x) from congrFun hf x,show g (r x) = t (G x) from congrFun hg x]
  have e := ih (pre (t (F x)) c)
  unfold pull at e
  rw [e,List.map_cons,List.map_cons,List.map_map]
  rfl

theorem sweep_natural (r : X → X) (t : Y → Y) {P Q : ℕ → X → Y}
    (h : ∀ i, P i ∘ r = t ∘ Q i) (N : ℕ) (c : Co Y) :
    pull r (sweep P N c) = sweep Q N (pull t c) := by
  induction N
  · rfl
  rename_i n ih
  rw [sweep,sweep]
  exact congrArg₂ (· + ·) ih (prism_natural r t (h n) (h (n+1)) c)

theorem cap_natural (r : X → X) (t : Y → Y) {P Q : ℕ → X → Y}
    (h : ∀ i, P i ∘ r = t ∘ Q i) (N : ℕ) (v : Y) (c : Co Y) :
    pull r (cap P N (t v) c) = cap Q N v (pull t c) := by
  refine congrArg₂ (· + ·) (sweep_natural r t h N c) ?_
  change pull r (pull (P N) (pre (t v) c)) = pull (Q N) (pre v (pull t c))
  funext s
  simp only [pull,pre_apply,List.map_cons,List.map_map,h]

theorem prism_support (f g : X → Y) {c : Co Y} {s : List X}
    (h : prism f g c s ≠ 0) :
    ∃ l, c l ≠ 0 ∧ l.length = s.length + 1 ∧
      ∀ y ∈ l, ∃ x ∈ s, y = f x ∨ y = g x := by
  induction s generalizing c
  · exact (h rfl).elim
  rename_i x s ih
  rw [prism_cons] at h
  by_cases b : c (f x :: g x :: s.map g) = 0
  · rw [b,zero_add] at h
    obtain ⟨l,d,e,p⟩ := ih h
    refine ⟨f x :: l,d,by simp [e],?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | z
    · exact ⟨x,by simp,Or.inl rfl⟩
    obtain ⟨u,hu,eu⟩ := p _ z
    exact ⟨u,List.mem_cons_of_mem _ hu,eu⟩
  refine ⟨_,b,by simp,?_⟩
  intro y hy
  simp only [List.mem_cons,List.mem_map] at hy
  rcases hy with rfl | rfl | ⟨u,hu,rfl⟩
  · exact ⟨x,by simp,Or.inl rfl⟩
  · exact ⟨x,by simp,Or.inr rfl⟩
  exact ⟨u,List.mem_cons_of_mem _ hu,Or.inr rfl⟩

theorem sweep_support (P : ℕ → X → Y) {N : ℕ} {c : Co Y} {s : List X}
    (h : sweep P N c s ≠ 0) :
    ∃ i < N, ∃ l, c l ≠ 0 ∧ l.length = s.length + 1 ∧
      ∀ y ∈ l, ∃ x ∈ s, y = P i x ∨ y = P (i+1) x := by
  induction N
  · exact (h rfl).elim
  rename_i n ih
  rw [sweep,Pi.add_apply] at h
  by_cases b : sweep P n c s = 0
  · rw [b,zero_add] at h
    exact ⟨n,by omega,prism_support _ _ h⟩
  obtain ⟨i,hi,e⟩ := ih b
  exact ⟨i,by omega,e⟩

end

/-! ## Cones with a mesh bound -/

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def step (N i : ℕ) (v x : E) : E :=
  (1 - i / (N:ℝ)) • x + (i / (N:ℝ)) • v

def cone (N : ℕ) (v : E) (c : Co E) : Co E :=
  cap (fun i => step N i v) N v c

def joinSet (v : E) (S : Set E) : Set E :=
  {z | z = v ∨ ∃ x ∈ S, ∃ t ∈ Icc (0:ℝ) 1, z = (1-t) • x + t • v}

inductive Face : List E → Set E → Prop
| base : Face [] ∅
| pos {l S} (v : E) : Face l S → Face (v :: l) (joinSet v S)
| neg {l S} (v : E) : Face l S → Face (v :: l) (joinSet (-v) S)

def Small (r : ℝ) (s : List E) : Prop := ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ r

def UnitBall (l : List E) : Prop := ∀ x ∈ l, ‖x‖ ≤ 1

theorem cone_add (N : ℕ) (v : E) (c d : Co E) :
    cone N v (c+d) = cone N v c + cone N v d := by
  exact cap_add _ _ _ _ _

theorem cone_identity (N : ℕ) (v : E) (c : Co E) :
    δ (cone N v c) + cone N v (δ c) = c := by
  unfold cone
  rw [cap_identity]
  funext s
  simp [pull,show step N 0 v = id by funext x; simp [step]]

theorem cone_natural (N : ℕ) (A : E →ₗ[ℝ] E) (v : E) (c : Co E) :
    pull A (cone N (A v) c) = cone N v (pull A c) := by
  apply cap_natural
  intro i
  funext x
  simp [step]

theorem join_bound {S : Set E} {v : E} (hv : ‖v‖ ≤ 1) (h : ∀ x ∈ S, ‖x‖ ≤ 1)
    (y : E) (hy : y ∈ joinSet v S) : ‖y‖ ≤ 1 := by
  rcases hy with rfl | ⟨x,hx,t,ht,rfl⟩
  · exact hv
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr ht.2),Real.norm_of_nonneg ht.1]
  nlinarith only [h _ hx,hv,ht.1,ht.2]

theorem Face.bound {l : List E} {S : Set E} (f : Face l S) (h : UnitBall l) :
    ∀ x ∈ S, ‖x‖ ≤ 1 := by
  induction f
  · simp
  · rename_i l S v f ih
    exact join_bound (h _ (List.mem_cons_self ..)) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))
  rename_i l S v f ih
  apply join_bound
  · rw [norm_neg]
    exact h _ (List.mem_cons_self ..)
  exact ih fun x hx => h x (List.mem_cons_of_mem _ hx)

theorem fraction {i N : ℕ} (h : i ≤ N) (p : 0 < N) :
    i / (N:ℝ) ∈ Icc (0:ℝ) 1 := by
  refine ⟨by positivity, (div_le_one (by positivity : 0 < (N:ℝ))).mpr ?_⟩
  exact_mod_cast h

theorem step_dist {i N : ℕ} (h : i ≤ N) (p : 0 < N) (v x y : E) :
    dist (step N i v x) (step N i v y) ≤ dist x y := by
  have b := fraction h p
  rw [step,step,dist_add_right,dist_eq_norm,← smul_sub,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr b.2),dist_eq_norm]
  exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ b.1)

theorem step_succ (i N : ℕ) {v x : E} (hv : ‖v‖ ≤ 1) (hx : ‖x‖ ≤ 1) :
    dist (step N i v x) (step N (i+1) v x) ≤ 2 / (N:ℝ) := by
  have e : step N (i+1) v x - step N i v x = (1 / (N:ℝ)) • (v-x) := by
    unfold step
    rw [Nat.cast_succ,add_div,← sub_sub]
    simp only [sub_smul,add_smul,smul_sub]
    abel
  rw [dist_comm,dist_eq_norm,e,norm_smul,Real.norm_of_nonneg (by positivity)]
  have a := (norm_sub_le v x).trans (add_le_add hv hx)
  calc
    _ ≤ (1 / (N:ℝ)) * (1+1) := mul_le_mul_of_nonneg_left a (by positivity)
    _ = _ := by ring

theorem step_close {i N : ℕ} (h : i < N) {v x y a b : E}
    (hv : ‖v‖ ≤ 1) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (ha : a = step N i v x ∨ a = step N (i+1) v x)
    (hb : b = step N i v y ∨ b = step N (i+1) v y) :
    dist a b ≤ dist x y + 2 / (N:ℝ) := by
  have m := step_dist h.le (by omega) v x y
  have e := step_dist (Nat.succ_le_of_lt h) (by omega) v x y
  have r := step_succ i N hv hx
  have s := step_succ i N hv hy
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact m.trans (le_add_of_nonneg_right (by positivity))
  · exact (dist_triangle _ _ _).trans (add_le_add m s)
  · rw [dist_comm] at r
    rw [add_comm (dist x y)]
    exact (dist_triangle _ _ _).trans (add_le_add r m)
  exact e.trans (le_add_of_nonneg_right (by positivity))

theorem cone_support {N : ℕ} (p : 0 < N) {v : E} (hv : ‖v‖ ≤ 1) {c : Co E}
    {s : List E} {S : Set E} (hS : ∀ x ∈ S, ‖x‖ ≤ 1) (hs : ∀ x ∈ s, x ∈ S)
    {r : ℝ} (hr : 0 ≤ r) (m : Small r s) (z : cone N v c s ≠ 0) :
    ∃ l, c l ≠ 0 ∧ l.length = s.length + 1 ∧
      (∀ x ∈ l, x ∈ joinSet v S) ∧ Small (r + 2 / (N:ℝ)) l := by
  unfold cone cap at z
  rw [Pi.add_apply] at z
  by_cases b : sweep (fun i => step N i v) N c s = 0
  · rw [b,zero_add] at z
    have e : step N N v = fun _ => v := by
      funext x
      simp [step,div_self (by positivity : (N:ℝ) ≠ 0)]
    simp only [e] at z
    refine ⟨v :: s.map (fun _ => v),z,by simp,?_,?_⟩
    · intro x hx
      have he : x = v := by
        simp only [List.mem_cons,List.mem_map] at hx
        exact hx.elim id fun ⟨_,_,h⟩ => h.symm
      exact Or.inl he
    intro x hx y hy
    simp only [List.mem_cons,List.mem_map] at hx hy
    have ex : x = v := hx.elim id fun ⟨_,_,h⟩ => h.symm
    have ey : y = v := hy.elim id fun ⟨_,_,h⟩ => h.symm
    rw [ex,ey,dist_self]
    positivity
  obtain ⟨i,hi,l,h,e,w⟩ := sweep_support _ b
  refine ⟨l,h,e,?_,?_⟩
  · intro y hy
    obtain ⟨x,hx,h1|h2⟩ := w y hy
    · exact Or.inr ⟨x,hs _ hx,_,fraction hi.le p,h1⟩
    exact Or.inr ⟨x,hs _ hx,_,fraction hi p,h2⟩
  intro a ha b hb
  obtain ⟨x,hx,za⟩ := w a ha
  obtain ⟨y,hy,zb⟩ := w b hb
  exact (step_close hi hv (hS _ (hs _ hx)) (hS _ (hs _ hy)) za zb).trans (add_le_add_left (m _ hx _ hy) _)

end

/-! ## Evaluation, naturality and propagation -/

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Evaluate on the recursively swept boundary of a cross-polytope. -/
def eval (N : ℕ) : List E → Co E → Bit
  | [], c => c []
  | v :: l, c => eval N l (cone N v c) + eval N l (cone N (-v) c)

theorem eval_add (N : ℕ) (l : List E) (c d : Co E) :
    eval N l (c+d) = eval N l c + eval N l d := by
  induction l generalizing c d
  · rfl
  rename_i v l ih
  rw [eval,cone_add,cone_add,ih,ih,eval,eval,add_add_add_comm]

theorem eval_cycle (N : ℕ) (l : List E) (c : Co E) : eval N l (δ c) = 0 := by
  induction l generalizing c
  · rfl
  rename_i v l ih
  have a (v : E) : eval N l (cone N v (δ c)) = eval N l c := by
    have u := congrArg (eval N l) (cone_identity N v c)
    rwa [eval_add,ih,zero_add] at u
  rw [eval,a,a,twice]

theorem eval_cap (N : ℕ) (v : E) (l : List E) (c : Co E) :
    eval N l (cone N v (δ c)) = eval N l c := by
  have u := congrArg (eval N l) (cone_identity N v c)
  rwa [eval_add,eval_cycle,zero_add] at u

def Stable (A : E →ₗ[ℝ] E) (l : List E) : Prop :=
  ∀ v ∈ l, A v = v ∨ A v = -v

theorem eval_natural {A : E →ₗ[ℝ] E} {l : List E} (h : Stable A l) (N : ℕ) (c : Co E) :
    eval N l (pull A c) = eval N l c := by
  induction l generalizing c
  · rfl
  rename_i v l ih
  have b : Stable A l := fun x hx => h _ (List.mem_cons_of_mem _ hx)
  rw [eval,← cone_natural,← cone_natural,ih b,ih b,eval,map_neg]
  rcases h v (List.mem_cons_self ..) with hv | hv
  · rw [hv]
  rw [hv,neg_neg,add_comm]

theorem eval_pair {A : E →ₗ[ℝ] E} {l : List E} (h : Stable A l)
    {v : E} (hv : A v = -v) (N : ℕ) (c : Co E) :
    eval N (v :: l) c = eval N l (cone N v (c + pull A c)) := by
  rw [eval,cone_add,eval_add,← cone_natural,hv,eval_natural h]

def Mesh (N : ℕ) (l : List E) : ℝ := (l.length:ℝ) * (2/(N:ℝ))

def Piece (N : ℕ) (l s : List E) : Prop :=
  s.length = l.length ∧ Small (Mesh N l) s ∧ ∃ S, Face l S ∧ ∀ x ∈ s, x ∈ S

theorem eval_support {N : ℕ} (p : 0 < N) {l : List E} (b : UnitBall l) {c : Co E}
    (z : eval N l c ≠ 0) : ∃ s, c s ≠ 0 ∧ Piece N l s := by
  induction l generalizing c
  · exact ⟨[],z,rfl,by simp [Small],∅,Face.base,by simp⟩
  rename_i v l ih
  rw [eval] at z
  have ub : UnitBall l := fun x hx => b _ (List.mem_cons_of_mem _ hx)
  have a : ‖v‖ ≤ 1 := b _ (List.mem_cons_self ..)
  have e : Mesh N (v :: l) = Mesh N l + 2 / (N:ℝ) := by simp [Mesh,add_mul]
  have lift (w : E) (hw : ‖w‖ ≤ 1) (t : ∀ S, Face l S → Face (v :: l) (joinSet w S))
      (h : eval N l (cone N w c) ≠ 0) : ∃ s, c s ≠ 0 ∧ Piece N (v :: l) s := by
    obtain ⟨s,hs,d,m,S,f,g⟩ := ih ub h
    obtain ⟨r,hr,dr,hrS,mr⟩ := cone_support p hw (f.bound ub) g (by unfold Mesh; positivity) m hs
    exact ⟨r,hr,by simp [d,dr],by rw [e]; exact mr,_,t S f,hrS⟩
  by_cases h : eval N l (cone N v c) = 0
  · rw [h,zero_add] at z
    exact lift (-v) (by rwa [norm_neg]) (fun _ => Face.neg v) z
  exact lift v a (fun _ => Face.pos v) h

theorem eval_congr {N : ℕ} (p : 0 < N) {l : List E} (b : UnitBall l) {c d : Co E}
    (h : ∀ s, Piece N l s → c s = d s) : eval N l c = eval N l d := by
  have z : eval N l (c+d) = 0 := by
    by_contra q
    obtain ⟨s,hn,f⟩ := eval_support p b q
    exact hn (by rw [Pi.add_apply,h s f,twice])
  rw [eval_add] at z
  exact add_right_cancel (z.trans (twice _).symm)

theorem half_congr {N : ℕ} (p : 0 < N) {l : List E} {v : E} (b : UnitBall (v::l))
    {c d : Co E} (h : ∀ s, Piece N (v :: l) s → c s = d s) :
    eval N l (cone N v c) = eval N l (cone N v d) := by
  have ub : UnitBall l := fun x hx => b _ (List.mem_cons_of_mem _ hx)
  have a : ‖v‖ ≤ 1 := b _ (List.mem_cons_self ..)
  apply eval_congr p ub
  rintro s ⟨len,m,S,f,g⟩
  have z : cone N v (c+d) s = 0 := by
    by_contra q
    obtain ⟨r,hr,dr,hrS,mr⟩ := cone_support p a (f.bound ub) g (by unfold Mesh; positivity) m q
    have piece : Piece N (v::l) r := by
      refine ⟨by simp [dr,len],?_,_,Face.pos v f,hrS⟩
      simpa [Mesh,add_mul] using mr
    exact hr (by rw [Pi.add_apply,h r piece,twice])
  rw [cone_add,Pi.add_apply] at z
  exact add_right_cancel (z.trans (twice _).symm)

theorem propagate {N : ℕ} (p : 0 < N) {l : List E} {v : E} (b : UnitBall (v::l))
    {A : E →ₗ[ℝ] E} (h : Stable A l) (hv : A v = -v) {c d : Co E}
    (z : ∀ s, Piece N (v :: l) s → d s + d (s.map A) = δ c s) :
    eval N (v :: l) d = eval N l c := by
  rw [eval_pair h hv]
  exact (half_congr p b (c := d + pull A d) (d := δ c) z).trans (eval_cap _ _ _ _)

end

/-! ## Alternating cochains, splitting and the seed -/

section
variable {X Y : Type*}

def Symm (c : Co X) : Prop := ∀ {s t}, s.Perm t → c s = c t

def Alternating (c : Co X) : Prop := Symm c ∧ ∀ {s}, ¬s.Nodup → c s = 0

def pts (s : List X) : Set X := {x | x ∈ s}

def chooseHalf (T : X → X) (c : Co X) (s : List X) : Bit := by
  classical
  exact if WellOrderingRel (pts s) (pts (s.map T)) then c s else 0

theorem Symm.prepend {c : Co X} (h : Symm c) (x : X) : Symm (pre x c) := by
  intro s t e
  exact h (e.cons x)

theorem Symm.coboundary {c : Co X} (h : Symm c) : Symm (δ c) := by
  intro s t e
  induction e generalizing c
  · rfl
  · rename_i x s u e ih
    rw [δ_cons,δ_cons,h e,ih (h.prepend x)]
  · rename_i x y s
    have a : pre x (pre y c) = pre y (pre x c) := funext fun t => h (List.Perm.swap _ _ _)
    rw [δ_cons,δ_cons,δ_cons,δ_cons,a]
    simp only [pre_apply]
    abel
  rename_i s u t e f ih jh
  exact (ih h).trans (jh h)

theorem Alternating.prepend {c : Co X} (h : Alternating c) (x : X) :
    Alternating (pre x c) := by
  exact ⟨Symm.prepend h.1 x,fun hn => h.2 fun p => hn (List.nodup_cons.mp p).2⟩

theorem Alternating.coboundary {c : Co X} (h : Alternating c) : Alternating (δ c) := by
  classical
  refine ⟨Symm.coboundary h.1,?_⟩
  intro s hn
  induction s generalizing c
  · exact (hn List.nodup_nil).elim
  rename_i x s ih
  by_cases b : x ∈ s
  · have a : pre x (pre x c) = 0 := by
      funext l
      exact h.2 (by simp)
    rw [Symm.coboundary h.1 ((List.perm_cons_erase b).cons x),δ_cons,δ_cons,a,δ_zero,
      Pi.zero_apply,add_zero,pre_apply,twice]
  have e : ¬s.Nodup := fun g => hn (List.nodup_cons.mpr ⟨b,g⟩)
  rw [δ_cons,h.2 e,ih (h.prepend x) e,zero_add]

theorem Alternating.half {c : Co X} (h : Alternating c) (T : X → X) :
    Alternating (chooseHalf T c) := by
  classical
  constructor
  · intro s t e
    have a : pts s = pts t := Set.ext fun _ => e.mem_iff
    have b : pts (s.map T) = pts (t.map T) := Set.ext fun _ => (e.map T).mem_iff
    simp only [chooseHalf,a,b,h.1 e]
  intro s hs
  simp [chooseHalf,h.2 hs]

theorem δ_congr (s : List X) {c d : Co X}
    (h : ∀ t : List X, t ⊆ s → s.length = t.length + 1 → c t = d t) : δ c s = δ d s := by
  induction s generalizing c d
  · rfl
  rename_i x s ih
  rw [δ_cons,δ_cons,h s (List.subset_cons_of_subset _ (List.Subset.refl _)) rfl]
  congr 1
  apply ih
  intro t ht e
  exact h _ (List.cons_subset_cons _ ht) (by simp [e])

theorem map_twice {T : X → X} (h : Function.Involutive T) (s : List X) :
    (s.map T).map T = s := by
  rw [List.map_map,h.comp_self,List.map_id]

theorem chooseHalf_sum {T : X → X} (h : Function.Involutive T)
    {s : List X} {c : Co X} (eq : c s = c (s.map T))
    (free : c s ≠ 0 → pts s ≠ pts (s.map T)) :
    chooseHalf T c s + chooseHalf T c (s.map T) = c s := by
  classical
  unfold chooseHalf
  rw [map_twice h,← eq]
  by_cases z : c s = 0
  · simp [z]
  rcases trichotomous_of WellOrderingRel (pts s) (pts (s.map T)) with a|a|a
  · simp [a,asymm_of _ a]
  · exact (free z a).elim
  simp [a,asymm_of _ a]

/-- An admissible tuple longer than n with no repetitions cannot be fixed
as a set under the involution. -/
structure Rule (T : X → X) (n : ℕ) (ok : List X → Prop) : Prop where
  inv : Function.Involutive T
  sub : ∀ {s t}, ok s → t ⊆ s → ok t
  free : ∀ {s}, ok s → n < s.length → s.Nodup → pts s ≠ pts (s.map T)

def tower (T : X → X) (c : Co X) : ℕ → Co X
  | 0 => c
  | j+1 => chooseHalf T (δ (tower T c j))

theorem tower_alt (T : X → X) {c : Co X} (h : Alternating c) (j : ℕ) :
    Alternating (tower T c j) := by
  induction j
  · exact h
  rename_i j ih
  exact ih.coboundary.half T

theorem δ_invariant {T : X → X} {c a : Co X} (s : List X)
    (h : ∀ t : List X, t ⊆ s → s.length = t.length + 1 →
      c t + c (t.map T) = δ a t) : δ c s = δ c (s.map T) := by
  have q := δ_congr s (c := c+pull T c) (d := δ a) h
  rw [δ_add,δ_pull,δδ,Pi.add_apply,Pi.zero_apply] at q
  exact add_right_cancel (q.trans (twice _).symm)

theorem Rule.split {T : X → X} {ok : List X → Prop} {n : ℕ} (r : Rule T n ok)
    {c : Co X} (h : Alternating c) (fixed : ∀ s, c (s.map T) = c s)
    (j : ℕ) (s : List X) (hs : ok s) (len : s.length = n + j + 1) :
    tower T c (j+1) s + tower T c (j+1) (s.map T) = δ (tower T c j) s := by
  induction j generalizing s
  · apply chooseHalf_sum r.inv
    · have e : pull T c = c := funext fixed
      exact congrFun ((congrArg δ e.symm).trans (δ_pull T c)) s
    intro z
    apply r.free hs (by omega)
    exact of_not_not fun b => z (h.coboundary.2 b)
  rename_i j ih
  apply chooseHalf_sum r.inv
  · apply δ_invariant s (a := tower T c j)
    intro t ht e
    exact ih t (r.sub hs ht) (by omega)
  intro z
  apply r.free hs (by omega)
  exact of_not_not fun b => z ((tower_alt T h (j+1)).coboundary.2 b)

def seed : Co X
  | [] => 1
  | _::_ => 0

def restrictFixed (T : X → X) (c : Co X) (s : List X) : Bit := by
  classical
  exact if ∀ x ∈ s, T x = x then c s else 0

theorem seed_alt : Alternating (seed : Co X) := by
  constructor
  · intro s t e
    have p := e.length_eq
    cases s <;> cases t <;> simp_all [seed]
  intro s hs
  cases s <;> simp_all [seed]

theorem seed_fixed (T : X → X) (s : List X) : seed (s.map T) = seed s := by
  cases s <;> rfl

theorem restrict_alt {c : Co X} (h : Alternating c) (T : X → X) :
    Alternating (restrictFixed T c) := by
  classical
  constructor
  · intro s t e
    have a : (∀ x ∈ s, T x = x) ↔ ∀ x ∈ t, T x = x := by simp only [e.mem_iff]
    simp only [restrictFixed,a,h.1 e]
  intro s hs
  simp [restrictFixed,h.2 hs]

theorem restrict_fixed {T : X → X} (h : Function.Involutive T) (c : Co X) (s : List X) :
    restrictFixed T c (s.map T) = restrictFixed T c s := by
  classical
  by_cases b : ∀ x ∈ s, T x = x
  · rw [List.map_congr_left (g := id) b,List.map_id]
  have q : ¬∀ x ∈ s.map T, T x = x := by
    intro u
    apply b
    intro x hx
    exact (u (T x) (List.mem_map.mpr ⟨x,hx,rfl⟩)).symm.trans (h x)
  unfold restrictFixed
  simp only [q,b,↓reduceIte]

end

/-! ## The two inductions -/

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {X : Type*}

def Compatible (N : ℕ) (A : E →ₗ[ℝ] E) (l : List E) (ok : List X → Prop) (T : X → X)
    (g : E → X) : Prop :=
  ∀ a, a <:+ l → ∀ s, Piece N a s → ok (s.map g) ∧ ∀ x ∈ s, g (A x) = T (g x)

theorem tower_eval {N : ℕ} (p : 0 < N) {A : E →ₗ[ℝ] E} {l r : List E}
    (b : UnitBall (l ++ r)) (neg : ∀ v ∈ l, A v = -v) (st : Stable A r)
    {ok : List X → Prop} {T : X → X} {g : E → X} (rule : Rule T r.length ok)
    (equiv : Compatible N A (l ++ r) ok T g)
    {c : Co X} (alt : Alternating c) (fixed : ∀ s, c (s.map T) = c s) :
    eval N (l ++ r) (pull g (tower T c l.length)) = eval N r (pull g c) := by
  induction l
  · rfl
  rename_i v l ih
  have tail := List.suffix_cons v (l ++ r)
  have sub : UnitBall (l ++ r) := fun _ hx => b _ (tail.subset hx)
  have smaller : Compatible N A (l ++ r) ok T g :=
    fun a h => equiv a (h.trans tail)
  have h : Stable A (l ++ r) := by
    intro x hx
    rcases List.mem_append.mp hx with k|k
    · exact Or.inr (neg _ (List.mem_cons_of_mem _ k))
    exact st _ k
  refine Eq.trans ?_ (ih sub (fun _ hx => neg _ (List.mem_cons_of_mem _ hx)) smaller)
  apply propagate p b h (neg v (List.mem_cons_self ..))
  intro s hs
  obtain ⟨z,q⟩ := equiv (v :: (l ++ r)) ⟨[],rfl⟩ s hs
  rw [δ_pull]
  unfold pull
  rw [List.map_map,List.map_congr_left (f := g ∘ A) (g := T ∘ g) q,← List.map_map]
  apply rule.split alt fixed _ _ z
  simp [hs.1,add_comm]

theorem seed_eval {N : ℕ} (p : 0 < N) {l : List E} (b : UnitBall l)
    {ok : List X → Prop} {T : X → X} {g : E → X} (rule : Rule T 0 ok)
    (equiv : Compatible N (-LinearMap.id) l ok T g) :
    eval N l (pull g (tower T seed l.length)) = 1 := by
  have a : UnitBall (l ++ []) := by simpa using b
  have u : Compatible N (-LinearMap.id) (l ++ []) ok T g := by simpa using equiv
  have z := tower_eval (l := l) (r := []) p a (fun _ _ => rfl) (fun _ h => (List.not_mem_nil h).elim)
    rule u seed_alt (seed_fixed T)
  rw [List.append_nil] at z
  exact z

theorem relative_obstruction {N : ℕ} (p : 0 < N) {A : E →ₗ[ℝ] E} {l r : List E}
    (b : UnitBall (l ++ r)) (neg : ∀ v ∈ l, A v = -v) (st : Stable A r)
    {ok : List X → Prop} {T U : X → X} {g : E → X} (rule : Rule T r.length ok)
    (init : Rule U 0 ok)
    (equiv : Compatible N A (l ++ r) ok T g)
    (base : Compatible N (-LinearMap.id) r ok U g)
    (fix : ∀ s, Piece N r s → ∀ x ∈ s, T (g x) = g x)
    (dim : ∀ s : List X, ok s → s.Nodup → s.length < (l ++ r).length) : False := by
  have br : UnitBall r := fun _ hx => b _ (List.mem_append.mpr (Or.inr hx))
  let c := tower U seed r.length
  let d := restrictFixed T c
  have a : Alternating d := restrict_alt (tower_alt U seed_alt _) _
  have h : eval N r (pull g d) = 1 := by
    refine Eq.trans (eval_congr p br ?_) (seed_eval p br init base)
    intro s hs
    have q : ∀ z ∈ s.map g, T z = z := by
      intro z hz
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
      exact fix s hs x hx
    simp only [pull,d,restrictFixed,c]
    split
    · rfl
    rename_i hn
    exact (hn q).elim
  have e := (tower_eval p b neg st rule equiv a (restrict_fixed rule.inv c)).trans h
  obtain ⟨s,u,w⟩ := eval_support p b (ne_zero_of_eq_one e)
  have n : (s.map g).Nodup := by
    by_contra z
    exact u ((tower_alt T a l.length).2 z)
  have bad := dim _ (equiv _ ⟨[],rfl⟩ _ w).1 n
  rw [List.length_map,w.1] at bad
  exact (lt_irrefl _ bad)

end

/-! ## Signed labels and coordinate reflections -/

section
variable {I J K : Type*}

abbrev Label (I : Type*) := I × Bool

def Clean (s : List (Label I)) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, a.1 = b.1 → a = b

def turn (σ : I → Bool) (x : Label I) : Label I :=
  (x.1,if σ x.1 then !x.2 else x.2)

theorem turn_involutive (σ : I → Bool) : Function.Involutive (turn σ) := by
  rintro ⟨i,b⟩
  cases e : σ i <;> simp [turn,e]

theorem Clean.unique {s : List (Label I)} (h : Clean s) (n : s.Nodup) :
    (s.map Prod.fst).Nodup := by
  exact n.map_on h

theorem Clean.bound [Fintype I] {s : List (Label I)} (h : Clean s) (n : s.Nodup) :
    s.length ≤ Fintype.card I := by
  simpa using (h.unique n).length_le_card

theorem Clean.rule (σ : I → Bool) (l : List I) (hl : ∀ i, σ i = false → i ∈ l) :
    Rule (turn σ) l.length Clean := by
  refine ⟨turn_involutive σ,?_,?_⟩
  · intro s t h a x hx y hy
    exact h x (a hx) y (a hy)
  intro s h e n q
  have sub : s.map Prod.fst ⊆ l := by
    intro i hi
    obtain ⟨⟨k,b⟩,hk,rfl⟩ := List.mem_map.mp hi
    apply hl
    have kf : turn σ (k,b) ∈ s := by
      change turn σ (k,b) ∈ pts s
      rw [q]
      exact List.mem_map.mpr ⟨_,hk,rfl⟩
    have same := h _ kf _ hk rfl
    cases a : σ k
    · rfl
    simp [turn,a] at same
  have bad := ((h.unique n).subperm sub).length_le
  rw [List.length_map] at bad
  exact e.not_ge bad

def reflect (σ : I → Bool) : (I → ℝ) →ₗ[ℝ] (I → ℝ) := by
  refine { toFun := fun x i => if σ i then -x i else x i, map_add' := ?_, map_smul' := ?_ }
  · intro x y
    funext i
    cases h : σ i <;> simp [h,add_comm]
  intro c x
  funext i
  cases h : σ i <;> simp [h]

theorem reflect_apply (σ : I → Bool) (x : I → ℝ) (i : I) :
    reflect σ x i = if σ i then -x i else x i := by
  rfl

theorem reflect_all (x : I → ℝ) : reflect (fun _ => true) x = -x := by
  rfl

theorem reflect_norm [Fintype I] (σ : I → Bool) (x : I → ℝ) :
    ‖reflect σ x‖ = ‖x‖ := by
  rw [Pi.norm_def,Pi.norm_def]
  congr 2
  funext i
  rw [reflect_apply]
  split <;> simp

end

/-! ## Choosing a maximal coordinate, including ties -/

section
variable {I J K : Type*}
variable [Fintype I] [Nonempty I]

def winner (x : I → ℝ) : I :=
  (Finset.univ.exists_max_image x Finset.univ_nonempty).choose

def index (x : I → ℝ) : I := winner (fun i => |x i|)

def label (x : I → ℝ) : Label I := (index x,decide (0 < x (index x)))

theorem norm_index (x : I → ℝ) : |x (index x)| = ‖x‖ := by
  rw [← Real.norm_eq_abs]
  apply le_antisymm (norm_le_pi_norm _ _)
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  rw [Real.norm_eq_abs,Real.norm_eq_abs]
  exact (Finset.univ.exists_max_image (fun j => |x j|) Finset.univ_nonempty).choose_spec.2 i (Finset.mem_univ _)

theorem label_turn (σ : I → Bool) {x : I → ℝ} (h : x ≠ 0) :
    label (reflect σ x) = turn σ (label x) := by
  have a : index (reflect σ x) = index x := by
    unfold index
    congr 1
    funext i
    rw [reflect_apply]
    split <;> simp
  have b : x (index x) ≠ 0 := abs_pos.mp (by rw [norm_index]; exact norm_pos_iff.mpr h)
  unfold label turn
  rw [a,reflect_apply]
  rcases lt_or_gt_of_ne b with u|u <;> cases e : σ (index x) <;> simp [u,u.not_gt]

theorem label_close {x y : I → ℝ} (h : dist x y < ‖x‖)
    (e : (label x).1 = (label y).1) : label x = label y := by
  rw [dist_eq_norm] at h
  have z := (norm_le_pi_norm (x-y) (index x)).trans_lt h
  rw [Pi.sub_apply,Real.norm_eq_abs,← norm_index] at z
  change index x = index y at e
  unfold label
  rw [← e]
  have q := abs_lt.mp z
  rcases le_or_gt (x (index x)) 0 with b | b
  · rw [abs_of_nonpos b] at q
    have c : y (index x) ≤ 0 := by linarith
    simp [b.not_gt,c.not_gt]
  rw [abs_of_pos b] at q
  have c : 0 < y (index x) := by linarith
  simp [b,c]

end

/-! ## The label rules -/

section
variable {I J K : Type*}

theorem full_rule : Rule (turn (fun _ : I => true)) 0 Clean := by
  exact Clean.rule _ [] (by simp)

theorem mixed_rule [Fintype J] :
    Rule (turn (Sum.isLeft : I ⊕ J → Bool)) (Fintype.card J) Clean := by
  let l := Finset.univ.toList.map (@Sum.inr I J)
  have e : Fintype.card J = l.length := by simp [l]
  rw [e]
  apply Clean.rule
  intro i h
  cases i <;> simp_all [l]

end

/-! ## Compact swept faces -/

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def skin : List E → Set E
  | [] => ∅
  | v::l => joinSet v (skin l) ∪ joinSet (-v) (skin l)

theorem join_mono {v : E} {S B : Set E} (h : S ⊆ B) : joinSet v S ⊆ joinSet v B := by
  rintro y (rfl | ⟨x,hx,t,ht,rfl⟩)
  · exact Or.inl rfl
  exact Or.inr ⟨x,h hx,t,ht,rfl⟩

theorem Face.subset {l : List E} {S : Set E} (h : Face l S) : S ⊆ skin l := by
  induction h
  · exact Set.Subset.rfl
  · rename_i l S v f ih
    exact (join_mono ih).trans subset_union_left
  rename_i l S v f ih
  exact (join_mono ih).trans subset_union_right

theorem skin_suffix {l r : List E} (h : l <:+ r) : skin l ⊆ skin r := by
  obtain ⟨a,rfl⟩ := h
  induction a
  · exact Set.Subset.rfl
  rename_i v a ih
  intro x hx
  change x ∈ joinSet v (skin (a++l)) ∪ _
  exact Or.inl (Or.inr ⟨x,ih hx,0,left_mem_Icc.mpr zero_le_one,by simp⟩)

theorem join_compact {S : Set E} (h : IsCompact S) (v : E) : IsCompact (joinSet v S) := by
  let f : E × ℝ → E := fun p => (1-p.2) • p.1 + p.2 • v
  have a : joinSet v S = insert v (f '' (S ×ˢ Icc (0:ℝ) 1)) := by
    ext z
    simp only [joinSet,mem_insert_iff,mem_image,Prod.exists,mem_prod,f]
    grind
  rw [a]
  exact ((h.prod isCompact_Icc).image (show Continuous f by unfold f; fun_prop)).insert _

theorem skin_compact (l : List E) : IsCompact (skin l) := by
  induction l
  · exact isCompact_empty
  rename_i v l ih
  exact (join_compact ih v).union (join_compact ih (-v))

end

/-! ## Kernels of linear maps -/

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : Type*} [AddCommGroup F] [Module ℝ F]

theorem join_zero {S : Set E} {v : E} {a : E →ₗ[ℝ] F}
    (hv : a v = 0) (h : ∀ x ∈ S, a x = 0) : ∀ y ∈ joinSet v S, a y = 0 := by
  rintro y (rfl | ⟨x,hx,t,ht,rfl⟩)
  · exact hv
  simp [hv,h _ hx]

theorem skin_zero {l : List E} {a : E →ₗ[ℝ] F} (h : ∀ x ∈ l, a x = 0) :
    ∀ y ∈ skin l, a y = 0 := by
  induction l
  · simp [skin]
  rename_i v l ih
  have e := h v (List.mem_cons_self ..)
  have r := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
  intro y hy
  rcases hy with z|z
  · exact join_zero e r y z
  exact join_zero (by simp [e]) r y z

end

/-! ## Avoiding the origin -/

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem skin_fixed {l : List E} {A : E →ₗ[ℝ] E} (h : ∀ x ∈ l, A x = x) :
    ∀ y ∈ skin l, A y = y := by
  intro y hy
  have b : ∀ x ∈ l, (A - LinearMap.id : E →ₗ[ℝ] E) x = 0 := by simpa [sub_eq_zero] using h
  simpa [sub_eq_zero] using (skin_zero b y hy)

def Separated : List E → Prop
  | [] => True
  | v :: l => Separated l ∧ ∃ a : E →ₗ[ℝ] ℝ, a v ≠ 0 ∧ ∀ x ∈ l, a x = 0

theorem join_avoids {v : E} {S : Set E} {a : E →ₗ[ℝ] ℝ} (hv : a v ≠ 0)
    (h : ∀ x ∈ S, a x = 0) (z : (0:E) ∉ S) : (0:E) ∉ joinSet v S := by
  rintro (rfl | ⟨x,hx,t,_,e⟩)
  · exact hv (map_zero _)
  have p := congrArg a e
  simp only [map_zero,map_add,map_smul,h _ hx,mul_zero,zero_add,smul_eq_mul] at p
  have u := (mul_eq_zero.mp p.symm).resolve_right hv
  rw [u] at e
  simp at e
  exact z (e.symm ▸ hx)

theorem skin_avoids {l : List E} (h : Separated l) : (0:E) ∉ skin l := by
  induction l
  · simp [skin]
  rename_i v l ih
  obtain ⟨r,a,hv,b⟩ := h
  rintro (z|z)
  · exact join_avoids hv (skin_zero b) (ih r) z
  exact join_avoids (a := a) (v := -v) (by simp [hv]) (skin_zero b) (ih r) z

end

/-! ## The continuous dimension inequality on the faces -/

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {I : Type*} [Fintype I] [Nonempty I]

theorem Piece.mem {l a : List E} {N : ℕ} {s : List E} (h : Piece N a s)
    (e : a <:+ l) (x : E) (hx : x ∈ s) : x ∈ skin l := by
  obtain ⟨_,_,_,f,b⟩ := h
  exact skin_suffix e (f.subset (b x hx))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem mesh_small (l : List E) {r : ℝ} (hr : 0 < r) : ∃ N > 0, Mesh N l < r := by
  obtain ⟨N,e⟩ := exists_nat_gt ((l.length:ℝ) * 2 / r)
  have h : 0 < (N:ℝ) := lt_of_le_of_lt (by positivity) e
  refine ⟨N,by exact_mod_cast h,?_⟩
  rw [Mesh,← mul_div_assoc,div_lt_iff₀ h,mul_comm r]
  exact (div_lt_iff₀ hr).mp e

theorem pieces_clean {l : List E} {f : E → I → ℝ} (c : ContinuousOn f (skin l))
    (z : ∀ x ∈ skin l, f x ≠ 0) :
    ∃ N > 0, ∀ a, a <:+ l → ∀ s, Piece N a s → Clean (s.map (label ∘ f)) := by
  obtain ⟨ε,p,b⟩ := (skin_compact l).exists_forall_le' c.norm
    (a := (0:ℝ)) (fun x hx => norm_pos_iff.mpr (z x hx))
  obtain ⟨δ,d,u⟩ := Metric.uniformContinuousOn_iff.mp
    ((skin_compact l).uniformContinuousOn_of_continuous c) ε p
  obtain ⟨N,h,m⟩ := mesh_small l d
  refine ⟨N,h,?_⟩
  intro a ha s w v hv q hq e
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hq
  have g := w.mem ha x hx
  apply label_close _ e
  apply lt_of_lt_of_le _ (b x g)
  apply u x g y (w.mem ha y hy)
  have t : Mesh N a ≤ Mesh N l := by
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast ha.length_le) (by positivity)
  exact ((w.2.1 x hx y hy).trans t).trans_lt m

/-- The relative equivariant dimension obstruction on the swept faces. -/
theorem label_dimension {A : E →ₗ[ℝ] E} {l r : List E} (b : UnitBall (l ++ r))
    (neg : ∀ v ∈ l, A v = -v) (pos : ∀ v ∈ r, A v = v)
    {σ : I → Bool} (rule : Rule (turn σ) r.length Clean)
    {f : E → I → ℝ} (c : ContinuousOn f (skin (l ++ r))) (z : ∀ x ∈ skin (l ++ r), f x ≠ 0)
    (eq : ∀ x ∈ skin (l ++ r), f (A x) = reflect σ (f x))
    (odd : ∀ x ∈ skin r, f (-x) = -f x) : (l ++ r).length ≤ Fintype.card I := by
  by_contra! small
  obtain ⟨N,p,u⟩ := pieces_clean c z
  have suf := List.suffix_append l r
  have h : Stable A r := fun v hv => Or.inl (pos v hv)
  refine relative_obstruction p b neg h rule full_rule (g := label ∘ f) ?_ ?_ ?_ ?_
  · intro a ha s w
    refine ⟨u a ha s w,?_⟩
    intro x hx
    have q := w.mem ha x hx
    simp only [Function.comp_apply,eq x q,label_turn σ (z x q)]
  · intro a ha s w
    refine ⟨u a (ha.trans suf) s w,?_⟩
    intro x hx
    have q := w.mem ha x hx
    change label (f (-x)) = _
    rw [odd x q,← reflect_all]
    exact label_turn _ (z _ (skin_suffix suf q))
  · intro s w x hx
    have q := w.mem (l := r) ⟨[],rfl⟩ x hx
    have t := skin_suffix suf q
    have a := eq x t
    rw [skin_fixed pos x q] at a
    change turn σ (label (f x)) = label (f x)
    rw [← label_turn σ (z x t),← a]
  intro s w n
  exact (w.bound n).trans_lt small

end

/-! ## Passing to spheres -/

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {K J : Type*} [Fintype K] [Fintype J]

def radial (R : ℝ) (x : E) := (R / ‖x‖) • x

theorem radial_norm {R : ℝ} (p : 0 < R) {x : E} (h : x ≠ 0) : ‖radial R x‖ = R := by
  unfold radial
  rw [norm_smul,Real.norm_of_nonneg (by positivity),div_mul_cancel₀ _ (norm_ne_zero_iff.mpr h)]

theorem radial_natural (R : ℝ) {A : E →ₗ[ℝ] E} (a : ∀ x, ‖A x‖ = ‖x‖) (x : E) :
    radial R (A x) = A (radial R x) := by
  simp [radial,a]

theorem skin_nonempty {l : List E} (h : 0 < l.length) : (skin l).Nonempty := by
  cases l
  · simp at h
  rename_i v l
  exact ⟨v,Or.inl (Or.inl rfl)⟩

/-- If more moving coordinates are available in the domain than in the
range, an equivariant map odd on the fixed subspace must have a zero on
every sphere. The source may be infinite-dimensional. -/
theorem sphere_zero {A : E →ₗ[ℝ] E} (iso : ∀ x, ‖A x‖ = ‖x‖)
    {l r : List E} (b : UnitBall (l ++ r)) (h : Separated (l ++ r))
    (neg : ∀ v ∈ l, A v = -v) (pos : ∀ v ∈ r, A v = v)
    (lo : Fintype.card K < l.length) (hi : Fintype.card J = r.length)
    {R : ℝ} (p : 0 < R) {f : E → K ⊕ J → ℝ} (c : ContinuousOn f (Metric.sphere 0 R))
    (eq : ∀ x, ‖x‖ = R → f (A x) = reflect Sum.isLeft (f x))
    (odd : ∀ x, ‖x‖ = R → A x = x → f (-x) = -f x) :
    ∃ x, ‖x‖ = R ∧ f x = 0 := by
  by_contra! z
  have nonzero (x : E) (u : x ∈ skin (l ++ r)) : x ≠ 0 := fun hx => skin_avoids h (hx ▸ u)
  have sz (x : E) (u : x ∈ skin (l ++ r)) := radial_norm p (nonzero x u)
  have hz (x : E) (u : x ∈ skin (l ++ r)) := z _ (sz x u)
  obtain ⟨x,hx⟩ := skin_nonempty (l := l++r) (by rw [List.length_append]; omega)
  have : Nonempty (K ⊕ J) := by
    by_contra e
    exact hz _ hx (funext fun i => (e ⟨i⟩).elim)
  have m : ContinuousOn (radial R) (skin (l ++ r)) := by
    exact (continuousOn_const.div continuousOn_id.norm (fun a ha => norm_ne_zero_iff.mpr (nonzero a ha))).smul continuousOn_id
  have t : ContinuousOn (f ∘ radial R) (skin (l ++ r)) := by
    refine c.comp m ?_
    intro y hy
    rw [Metric.mem_sphere,dist_zero_right,sz y hy]
  have o : Rule (turn (Sum.isLeft : K ⊕ J → Bool)) r.length Clean := hi ▸ mixed_rule
  have dim := label_dimension b neg pos o t hz
  have a : ∀ x ∈ skin (l ++ r), (f ∘ radial R) (A x) = reflect Sum.isLeft ((f ∘ radial R) x) := by
    intro y hy
    simp only [Function.comp_apply,radial_natural R iso,eq _ (sz _ hy)]
  have d : ∀ x ∈ skin r, (f ∘ radial R) (-x) = -(f ∘ radial R) x := by
    intro y hy
    have e := odd _ (sz y (skin_suffix (List.suffix_append l r) hy))
    rw [← radial_natural R iso,skin_fixed pos _ hy] at e
    simpa [radial] using e rfl
  have impossible := dim a d
  rw [List.length_append,Fintype.card_sum] at impossible
  omega

end

/-! ## Separated axes in a product -/

section
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

def un (v : V) : V := ‖v‖⁻¹ • v

def flip : V × W →ₗ[ℝ] V × W :=
  (-(LinearMap.fst ℝ V W)).prod (LinearMap.snd ℝ V W)

theorem un_norm {v : V} (h : v ≠ 0) : ‖un v‖ = 1 := by
  simp [un,norm_smul,norm_ne_zero_iff.mpr h]

theorem flip_iso (x : V × W) : ‖flip x‖ = ‖x‖ := by
  change ‖(-x.1,x.2)‖ = ‖x‖
  simp [Prod.norm_def]

theorem flip_fixed {x : V × W} (h : flip x = x) : x.1 = 0 := by
  have a : -x.1 = x.1 := congrArg Prod.fst h
  have t : (2:ℝ) • x.1 = 0 := by rw [two_smul,← neg_eq_iff_add_eq_zero]; exact a
  exact (smul_eq_zero.mp t).resolve_left two_ne_zero

theorem un_coord {I : Type*} (b : Basis I ℝ V) (i : I) :
    b.coord i (un (b i)) ≠ 0 := by
  simp [un,Basis.coord_apply,b.repr_self,norm_ne_zero_iff.mpr (b.ne_zero i)]

theorem other_coord {I : Type*} (b : Basis I ℝ V) {i j : I} (h : i ≠ j) :
    b.coord i (un (b j)) = 0 := by
  simp [un,Basis.coord_apply,b.repr_self,h]

theorem separated_append {I : Type*} {l : List I} {r : List V} (hr : Separated r)
    (hl : l.Nodup) (a : I → V) (d : I → V →ₗ[ℝ] ℝ)
    (v : ∀ i, d i (a i) ≠ 0) (w : ∀ i j, i ≠ j → d i (a j) = 0)
    (z : ∀ i, ∀ x ∈ r, d i x = 0) : Separated (l.map a ++ r) := by
  induction l
  · exact hr
  rename_i i l ih
  obtain ⟨b,h⟩ := List.nodup_cons.mp hl
  refine ⟨ih h,d i,v i,?_⟩
  intro x hx
  rcases List.mem_append.mp hx with u|u
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp u
    exact w i j (fun e => b (e.symm ▸ hj))
  exact z _ _ u

theorem separated_axes {I J : Type*} (a : Basis I ℝ V) (b : Basis J ℝ W)
    {l : List I} {r : List J} (hl : l.Nodup) (hr : r.Nodup) :
    Separated (l.map (fun i => (un (a i), (0:W))) ++ r.map (fun j => ((0:V), un (b j)))) := by
  refine separated_append ?_ hl _ (fun i => (a.coord i).comp (LinearMap.fst ℝ V W))
    (un_coord a) (fun _ _ h => other_coord a h) ?_
  · rw [← List.append_nil (r.map _)]
    exact separated_append (r := []) trivial hr _ (fun i => (b.coord i).comp (LinearMap.snd ℝ V W))
      (un_coord b) (fun _ _ h => other_coord b h) (by simp)
  intro i x hx
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
  simp

theorem bounded_axes {I J : Type*} (a : Basis I ℝ V) (b : Basis J ℝ W)
    (l : List I) (r : List J) :
    UnitBall (l.map (fun i => (un (a i), (0:W))) ++ r.map (fun j => ((0:V), un (b j)))) := by
  intro x hx
  rcases List.mem_append.mp hx with z|z
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp z
    simp [Prod.norm_def,un_norm (a.ne_zero i)]
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp z
  simp [Prod.norm_def,un_norm (b.ne_zero i)]

end

/-! ## Arbitrary finite-dimensional normed spaces -/

section
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
variable {P Q : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [FiniteDimensional ℝ P] [FiniteDimensional ℝ Q]

def encode (y : P × Q) : Fin (finrank ℝ P) ⊕ Fin (finrank ℝ Q) → ℝ :=
  Sum.elim ((finBasis ℝ P).equivFun y.1) ((finBasis ℝ Q).equivFun y.2)

theorem encode_zero {y : P × Q} (h : encode y = 0) : y = 0 := by
  refine Prod.ext ?_ ?_
  · apply (finBasis ℝ P).equivFun.injective
    change (finBasis ℝ P).equivFun y.1 = (finBasis ℝ P).equivFun 0
    rw [map_zero]
    exact funext fun i => congrFun h (Sum.inl i)
  apply (finBasis ℝ Q).equivFun.injective
  change (finBasis ℝ Q).equivFun y.2 = (finBasis ℝ Q).equivFun 0
  rw [map_zero]
  exact funext fun i => congrFun h (Sum.inr i)

theorem encode_continuous : Continuous (@encode P Q _ _ _ _ _ _) := by
  apply continuous_pi
  rintro (i|i)
  · exact (continuous_apply i).comp ((finBasis ℝ P).equivFun.toLinearMap.continuous_of_finiteDimensional.comp continuous_fst)
  exact (continuous_apply i).comp ((finBasis ℝ Q).equivFun.toLinearMap.continuous_of_finiteDimensional.comp continuous_snd)

theorem encode_flip (y : P × Q) : encode (flip y) = reflect Sum.isLeft (encode y) := by
  funext i
  cases i <;> simp [encode,flip,reflect_apply]

theorem encode_neg (y : P × Q) : encode (-y) = -encode y := by
  funext i
  cases i <;> simp [encode]

/-- A relative Borsuk-Ulam theorem. The involution negates only the
first summand. Oddness on the fixed summand, without linearity or
invertibility there, suffices. No assumption on f inside the sphere. -/
theorem finite_zero [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    (less : finrank ℝ P < finrank ℝ V) (same : finrank ℝ Q = finrank ℝ W)
    {R : ℝ} (p : 0 < R) {f : V × W → P × Q}
    (c : ContinuousOn f (Metric.sphere 0 R))
    (eq : ∀ x, ‖x‖ = R → f (flip x) = flip (f x))
    (odd : ∀ w, ‖((0:V),w)‖ = R → f (0,-w) = -f (0,w)) :
    ∃ x, ‖x‖ = R ∧ f x = 0 := by
  let a := finBasis ℝ V
  let b := finBasis ℝ W
  let l := (Finset.univ : Finset (Fin (finrank ℝ V))).toList
  let r := (Finset.univ : Finset (Fin (finrank ℝ W))).toList
  have e (x : V × W) (h : ‖x‖ = R) :
      (encode ∘ f) (flip x) = reflect Sum.isLeft ((encode ∘ f) x) := by
    rw [Function.comp_apply,eq x h,encode_flip]
    rfl
  have o (x : V × W) (h : ‖x‖ = R) (u : flip x = x) : (encode ∘ f) (-x) = -(encode ∘ f) x := by
    obtain ⟨v,w⟩ := x
    have g : v = 0 := flip_fixed u
    subst v
    change encode (f (-(0:V), -w)) = -encode (f (0,w))
    rw [neg_zero,odd w h,encode_neg]
  have sep := separated_axes a b (Finset.nodup_toList (Finset.univ : Finset (Fin (finrank ℝ V))))
    (Finset.nodup_toList (Finset.univ : Finset (Fin (finrank ℝ W))))
  have q := sphere_zero flip_iso (bounded_axes a b l r) sep (by simp [flip]) (by simp [flip])
    (by simpa [l] using less) (by simpa [r] using same) p (encode_continuous.comp_continuousOn c) e o
  obtain ⟨x,hx,z⟩ := q
  exact ⟨x,hx,encode_zero z⟩

end

end RelativeSphere
end
