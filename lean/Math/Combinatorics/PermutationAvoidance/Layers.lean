module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Combinatorics.PermutationAvoidance.Arithmetic

-- Reorganized for Lean 4.35.0. See NOTICE for sources and credits.

@[expose] public section

namespace Avoidance
open OMA.S_oeis_a053617 Finset
variable {n : ℕ}
open scoped Classical
open scoped PowerSeries.WithPiTopology
open PowerSeries
noncomputable section
variable {z₀ : S} {ι κ : Type}
variable {t c₀ : S}

/- Diagonal levels and angular coefficients. The angular recurrence has a
   finite difference part and a remainder with a high power of the variable. -/

namespace Layers
open Arithmetic
def q0 : S := T^2
def Den : S := (1-q0)^2*(1-q0^2)
def E : S := Den*(1-q0^2)
abbrev F := ℕ → ℕ → S
def size (x : Idx) := x.1+x.2
def W (x : Idx) := T^(3*size x)*V0 x
def rowSum {A : Type} [AddCommMonoid A] (n : ℕ) (f : Idx → A) :=
  ∑ i ∈ range (n+1), f (i,n-i)
def step (g : ℕ) : S :=
  if g=0 then q0^6 else if g=1 then -2*q0^4*(1+q0) else
  if g=2 then q0^2+4*q0^3+q0^4 else if g=3 then -2*q0*(1+q0) else 1
def deps (n g : ℕ) := n+g-2
def wtG (n g : ℕ) : S := if 2 ≤ n+g then step g else 0
def small (x y : Idx) := min (x.1+y.1) (x.2+y.2)

theorem W_swap (x : Idx) : W x.swap=W x := by
  simp only [W,size,Prod.fst_swap,Prod.snd_swap,v_symm,add_comm]

theorem row_swap {A : Type} [AddCommMonoid A] (n : ℕ) (f : Idx → A) :
    rowSum n (fun i => f i.swap)=rowSum n f := by
  unfold rowSum
  rw [←sum_range_reflect (fun i => f (i,n-i)) (n+1)]
  apply sum_congr rfl
  intro i hi
  simp only [mem_range] at hi
  simp only [Prod.swap_prod_mk,Nat.add_sub_cancel,show n-(n-i)=i by omega]
theorem row_congr {A : Type} [AddCommMonoid A] {n : ℕ} {f g : Idx → A}
    (h : ∀ i, size i=n → f i=g i) : rowSum n f=rowSum n g := by
  apply sum_congr rfl
  intro i hi
  exact h _ (by simp [size];simp at hi;omega)
theorem row_mem (n : ℕ) (x : Idx) (hx : size x=n) :
    x.1 ∈ range (n+1) ∧ (x.1,n-x.1)=x := by
  rcases x with ⟨i,j⟩
  simp [size] at *
  omega
theorem step_eq {N M g : ℕ} (hg : g < 5) (h : M+2=N+g) :
    T^(3*N)*q0*coeffBand (Nat.dist N M)=step g*T^(3*M) := by
  rw [show Nat.dist N M=Nat.dist 2 g by simp only [Nat.dist];omega]
  interval_cases g <;> norm_num [step,coeffBand,q0,Nat.dist]
  all_goals first
    | rw [show 3*N=3*M+6 by omega,pow_add]; ring
    | rw [show 3*N=3*M+3 by omega,pow_add]; ring
    | rw [show N=M by omega]; ring
    | rw [show 3*M=3*N+3 by omega,pow_add]; ring
    | rw [show 3*M=3*N+6 by omega,pow_add]; ring

def packed (N : ℕ) := ((range 5).filter (fun g => 2 ≤ N+g)).sigma
  (fun g => range (deps N g+1))
def unpack (N : ℕ) (p : Σ _ : ℕ, ℕ) : Idx := (p.2,deps N p.1-p.2)
theorem packed_iff {N g i : ℕ} :
    (⟨g,i⟩ : Σ _ : ℕ, ℕ) ∈ packed N ↔ g<5 ∧ 2 ≤ N+g ∧ i ≤ deps N g := by
  simp only [packed,mem_sigma,mem_filter,mem_range]
  omega
theorem unpack_size {N : ℕ} {p : Σ _ : ℕ, ℕ} (h : p ∈ packed N) :
    size (unpack N p)+2=N+p.1 := by
  rcases p with ⟨g,i⟩
  rw [packed_iff] at h
  simp only [size,unpack,deps] at *
  omega
def bandTerm (x y : Idx) := coeffBand (Nat.dist (size x) (size y)) *
  q0^(small x y)*V0 y

theorem packed_sum (x : Idx) {f : Idx → S}
    (hf : ∀ y, 2 < Nat.dist (size x) (size y) → f y=0) :
    (∑' y, f y) = ∑ g ∈ (range 5).filter (fun g => 2 ≤ size x+g),
      rowSum (deps (size x) g) f := by
  let N := size x
  rw [tsum_eq_sum (s:=(packed N).image (unpack N))]
  · rw [sum_image]
    · unfold packed rowSum unpack
      rw [sum_sigma]
    · rintro ⟨g,i⟩ ha ⟨g',i'⟩ hb e
      have he := unpack_size ha
      have hf := unpack_size hb
      rw [e] at he
      have hi := congrArg Prod.fst e
      simp only [unpack] at hi
      simp only at he hf
      congr; omega
  · rintro ⟨i,j⟩ h
    apply hf
    by_contra! he
    apply h
    have hh : i+j+2 ≥ N ∧ i+j ≤ N+2 := by
      change Nat.dist N (i+j) ≤ 2 at he
      simp only [Nat.dist] at he;omega
    refine mem_image.mpr ⟨⟨i+j+2-N,i⟩,packed_iff.mpr ?_,?_⟩
    · unfold deps;omega
    · change (i,N+(i+j+2-N)-2-i)=(i,j);congr 1;omega

def segment (x : Idx) (M : ℕ) :=
  rowSum M (fun y => q0^(small x y)*W y)
theorem band_pack (x : Idx) :
    T^(3*size x)*q0*(∑' y, bandTerm x y) =
      ∑ g ∈ range 5, wtG (size x) g*segment x (deps (size x) g) := by
  rw [packed_sum x, mul_sum]
  · simp only [wtG,ite_mul,zero_mul,←sum_filter]
    apply sum_congr rfl
    intro g hg
    obtain ⟨hg,hg'⟩ := mem_filter.mp hg
    have hl := mem_range.mp hg
    unfold segment rowSum
    rw [mul_sum,mul_sum]
    refine sum_congr rfl (fun i hi => ?_)
    let y : Idx := (i,deps (size x) g-i)
    have e : size y+2=size x+g := unpack_size (p:=⟨g,i⟩)
      (packed_iff.mpr ⟨hl,hg',Nat.le_of_lt_succ (mem_range.mp hi)⟩)
    change T^(3*size x)*q0*bandTerm x y=step g*(q0^(small x y)*W y)
    unfold bandTerm W
    linear_combination q0^(small x y)*V0 y*step_eq hl e
  intro y hy
  unfold bandTerm coeffBand
  rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),zero_mul,zero_mul]

theorem strip_term (x y : Idx) :
    V0 y*strip x y = bandTerm x y +
    (if y=x.swap then q0^(size x)*(T^2-T^6)*V0 y else 0) -
    (if y=0 then T^6*e₀ x*V0 y else 0) := by
  have hp : x.1=y.2 ∧ y.1=x.2 ↔ y=x.swap := by
    simp [Prod.ext_iff,eq_comm,and_comm]
  have he : min (x.1+y.1) (y.2+x.2)=small x y := by rw [add_comm y.2 x.2];rfl
  simp only [strip,reframe,dig,Δ,he,hp,bandTerm,size,q0,←pow_mul,add_comm y.2 y.1]
  have h0 : e₀ y=(if y=0 then 1 else 0) := rfl
  rw [h0]
  by_cases h : y=x.swap
  · have h' : small x y=x.1+x.2 := by rw [h];simp [small,add_comm]
    rw [h']
    split_ifs
    all_goals ring
  rw [ite_eq_right h,ite_eq_right h];split_ifs <;> ring

theorem strip_sum (x : Idx) : act strip V0 x =
    (∑' y, bandTerm x y)+q0^(size x)*(T^2-T^6)*V0 x - T^6*e₀ x*V0 0 := by
  let a := fun y => if y=x.swap then q0^(size x)*(T^2-T^6)*V0 y else 0
  let b := fun y => if y=0 then T^6*e₀ x*V0 y else 0
  have ha : Summable a := summable_of_ne_finset_zero (s:={x.swap})
    (fun y hy => ite_eq_right (by simpa using hy))
  have hb : Summable b := summable_of_ne_finset_zero (s:={0})
    (fun y hy => ite_eq_right (by simpa using hy))
  have ht : Summable (bandTerm x) := by
    exact ((V_decay.smul (fun y => coeffBand (Nat.dist (size x) (size y)) *
      q0^(small x y))).sum).congr fun i => mul_comm _ _
  have he : act strip V0 x=∑' y, (bandTerm x y+a y-b y) := tsum_congr (strip_term x)
  rw [he,(ht.add ha).tsum_sub hb,ht.tsum_add ha,tsum_eq_single (f:=a) x.swap
    (fun y hy => ite_eq_right hy),tsum_eq_single (f:=b) 0 (fun y hy => ite_eq_right hy)]
  simp [a,b,v_symm]

theorem scaled_step (x : Idx) :
    Den*W x=(1-q0^2)*(1+q0)*q0*e₀ x - q0^4*e₀ x*W 0 +
      (∑ g ∈ range 5,wtG (size x) g*segment x (deps (size x) g)) +
        q0^(size x)*q0^2*(1-q0^2)*W x := by
  have h := layer_step x
  rw [strip_sum] at h
  have hc : (1-T^2)^2*R^2=1 := by rw [←mul_pow,mul_comm (1-T^2),Rq,one_pow]
  have he : T^(3*size x)*e₀ x=e₀ x := by
    by_cases h' : x=0 <;> simp [e₀,h',size]
  rw [←band_pack,W,W,show size 0=0 by rfl]
  unfold Den q0 at *
  have h' := congrArg ((1-T^2)^2 * ·) h
  simp only [show ∀ a b : S,(1-T^2)^2*(a*R^2*b)=a*b by
    intros a b;linear_combination a*b*hc] at h'
  linear_combination T^(3*size x)*h' +
    ((1-T^4)*(1+T^2)*T^2 - T^8*V0 0)*he +
    (1-T^4)*(1+T^2)*T^2*(T^(3*size x)*e₀ x)*hc

section Geometric
variable {A : Type} [CommRing A]
def plusOne (g : ℕ) := if g<2 then 1 else 0
def delta (g : ℕ) := g+2*plusOne g-2
def cap (p v : A) (g : ℕ) :=
  ((v-1)*p^(delta g)+(1-p^2*v))*v^(plusOne g)
theorem boundary_split (p v : A) {N k l g : ℕ} (hg : g<5) (hm : k+l+2=N+g) :
    (∑ i ∈ range (N+1), (p*v)^i*p^min (i+k) (N-i+l)) =
    p^(N+l)*(∑ i ∈ range (N+1),v^i)+
      (p^k*(∑ i ∈ range (l+plusOne g),(p^2*v)^i) -
       p^(N+l)*(∑ i ∈ range (l+plusOne g),v^i)) := by
  let h := l+plusOne g
  let f (i : ℕ) := p^k*(p^2*v)^i-p^(N+l)*v^i
  have he (i : ℕ) : p^k*(p^2*v)^i=p^(k+2*i)*v^i := by
    rw [mul_pow,←pow_mul,←mul_assoc,←pow_add]
  have hh : h ≤ N+2 := by unfold h plusOne;split_ifs <;> omega
  have hk : ∑ i ∈ range h, f i = ∑ i ∈ range (N+1), if i<h then f i else 0 := by
    by_cases ht : h ≤ N+1
    · rw [←sum_filter,show ((range (N+1)).filter (fun i => i<h))=range h by
        ext i;simp;omega]
    have hw : h=N+2 := by omega
    have h0 : k+2*(N+1)=N+l := by unfold h plusOne at hw;split_ifs at hw <;> omega
    rw [hw,sum_range_succ,show f (N+1)=0 from by unfold f;rw [he,h0,sub_self],add_zero]
    exact sum_congr rfl fun i hi => (ite_eq_left (by simp at hi;omega)).symm
  rw [mul_sum,mul_sum,mul_sum,←sum_sub_distrib]
  change _=(∑ i ∈ range (N+1),p^(N+l)*v^i)+∑ i ∈ range h, f i
  rw [hk,←sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  simp only [mem_range] at hi
  rw [mul_pow,mul_right_comm,←pow_add]
  by_cases hd : i < h
  · have hm' : i+min (i+k) (N-i+l)=k+2*i := by
      unfold h plusOne at hd;split_ifs at hd <;> omega
    rw [ite_eq_left hd,hm'];unfold f;rw [he];ring
  · have hm' : i+min (i+k) (N-i+l)=N+l := by
      unfold h plusOne at hd;split_ifs at hd <;> omega
    rw [ite_eq_right hd,hm',add_zero]

theorem boundary_geom (p v : A) {N k l g : ℕ} (hg : g<5) (hm : k+l+2=N+g) :
    (v-1)*(1-p^2*v)*(∑ i ∈ range (N+1), (p*v)^i*p^min (i+k) (N-i+l)) =
      (v-1)*p^k+p^N*(v^(N+1)*(1-p^2*v)*p^l-cap p v g*(p*v)^l) := by
  have h : p^k*(p^2*v)^(l+plusOne g)=p^N*p^(delta g)*v^(plusOne g)*(p*v)^l := by
    rw [mul_pow,mul_pow,←pow_mul,←mul_assoc,←pow_add,←pow_add,
      show k+2*(l+plusOne g)=(N+delta g)+l by
        unfold delta plusOne;split <;> omega,pow_add,pow_add v]
    ring
  rw [boundary_split p v hg hm]
  unfold cap
  linear_combination
    ((1-p^2*v)*p^(N+l))*mul_geom_sum v (N+1)
    + (v-1)*p^k*mul_neg_geom_sum (p^2*v) (l+plusOne g)
    - (1-p^2*v)*p^(N+l)*mul_geom_sum v (l+plusOne g)
    - (v-1)*h
end Geometric

abbrev Aux := PowerSeries S
abbrev J : S →+* Aux := PowerSeries.C
def V : Aux := 1+X
def ang (N : ℕ) := rowSum N (fun x => (J q0*V)^x.1*J (W x))
def edge (N : ℕ) := rowSum N (fun x => q0^x.1*W x)

theorem row_J (n : ℕ) (f : Idx → S) : J (rowSum n f)=rowSum n (fun x => J (f x)) :=
  map_sum _ _ _
theorem row_mul (n : ℕ) (f : Idx → Aux) (p : Aux) :
    p*rowSum n f=rowSum n (fun x => p*f x) := mul_sum _ _ _
theorem row_flip_J (n : ℕ) (f : ℕ → Aux) :
    rowSum n (fun x => f x.2*J (W x))=rowSum n (fun x => f x.1*J (W x)) := by
  rw [←row_swap n (fun x => f x.1*J (W x))]
  simp only [Prod.fst_swap,W_swap]

theorem seg_angular (N g : ℕ) (hg : g<5) (hN : 2 ≤ N+g) :
    (V-1)*(1-J q0^2*V)*rowSum N
      (fun x => (J q0*V)^x.1*J (segment x (deps N g))) =
    (V-1)*J (edge (deps N g)) + J q0^N*
      (V^(N+1)*(1-J q0^2*V)*J (edge (deps N g))-
      cap (J q0) V g*ang (deps N g)) := by
  let m := deps N g
  have e : rowSum N (fun x => (J q0*V)^x.1*J (segment x m)) =
      rowSum m (fun y => (∑ i ∈ range (N+1),
        (J q0*V)^i*J q0^min (i+y.1) (N-i+y.2))*J (W y)) := by
    simp only [segment,rowSum,small,map_sum,map_mul,map_pow,mul_sum,sum_mul]
    rw [sum_comm]
    simp only [mul_assoc]
  rw [e,row_mul]
  have h (y : Idx) (hy : size y=m) : y.1+y.2+2=N+g := by
    unfold size at hy;unfold m deps at hy;omega
  refine (row_congr (g:=fun y =>
    ((V-1)*J q0^y.1+J q0^N*(V^(N+1)*(1-J q0^2*V)*J q0^y.2-
      cap (J q0) V g*(J q0*V)^y.2))*J (W y)) (fun y hy => ?_)).trans ?_
  · rw [←mul_assoc,boundary_geom _ _ hg (h y hy)]
  have h1 := row_flip_J m (fun i => J q0^i)
  have h2 := row_flip_J m (fun i => (J q0*V)^i)
  simp only [rowSum] at h1 h2
  simp only [rowSum,edge,ang,map_sum,map_mul,map_pow,add_mul,sub_mul,mul_assoc,sum_add_distrib,
    sum_sub_distrib,←mul_sum,h1,h2,m]

def source (N : ℕ) : S := if N=0 then (1-q0^2)*(1+q0)*q0-q0^4*W 0 else 0
def localOp (N : ℕ) := q0^N*q0^2*(1-q0^2)
def control (N : ℕ) := ∑ g ∈ range 5,wtG N g*edge (deps N g)
def deltaAng (N : ℕ) := ∑ g ∈ range 5, J (wtG N g)*cap (J q0) V g*ang (deps N g)
def segAng (N g : ℕ) := rowSum N (fun x => (J q0*V)^x.1*J (segment x (deps N g)))

theorem step_source (N : ℕ) {x : Idx} (h : size x=N) :
    Den*W x = source N + (∑ g ∈ range 5,wtG N g*segment x (deps N g))+localOp N*W x := by
  rw [scaled_step,h,source,localOp]
  by_cases hx : N=0
  · have h0 : x=0 := by simp [size,Prod.ext_iff] at *;omega
    simp [h0,hx,e₀]
  have h0 : x≠0 := fun e => hx (by rw [←h,e];rfl)
  simp [hx,h0,e₀]

theorem ang_step (N : ℕ) :
    J Den*ang N = J (source N)+(∑ g ∈ range 5,J (wtG N g)*segAng N g)+J (localOp N)*ang N := by
  have h (i : ℕ) (hi : i ∈ range (N+1)) :
      J Den*((J q0*V)^i*J (W (i,N-i))) =
      (J q0*V)^i*J (source N)+
        (∑ g ∈ range 5, J (wtG N g)*((J q0*V)^i*J (segment (i,N-i) (deps N g)))) +
        J (localOp N)*((J q0*V)^i*J (W (i,N-i))) := by
    rw [mul_left_comm,←map_mul,step_source N (by simp [size];simp at hi;omega),map_add,
      map_add,map_sum,mul_add,mul_add,mul_sum]
    simp only [map_mul,mul_left_comm]
  have he : (∑ i ∈ range (N+1), (J q0*V)^i*J (source N)) = J (source N) := by
    by_cases hn : N=0
    · simp [hn]
    simp [source,hn]
  unfold ang rowSum segAng
  rw [mul_sum,sum_congr rfl h,sum_add_distrib,sum_add_distrib,he,
    sum_comm (s:=range (N+1)) (t:=range 5)]
  simp only [rowSum,mul_sum]

theorem ang_eq (N : ℕ) :
    J Den*((V-1)*(1-J q0^2*V))*ang N =
      (V-1)*J (control N) + (V-1)*(1-J q0^2*V)*J (source N)
      + J q0^N*(V^(N+1)*(1-J q0^2*V)*J (control N)-deltaAng N+
        J q0^2*(1-J q0^2)*((V-1)*(1-J q0^2*V))*ang N) := by
  let P := (V-1)*(1-J q0^2*V)
  have h : P*(∑ g ∈ range 5, J (wtG N g)*segAng N g) =
      (V-1)*J (control N) + J q0^N*(V^(N+1)*(1-J q0^2*V)*J (control N)-deltaAng N) := by
    simp only [control,deltaAng,mul_sum,mul_sub,map_sum,map_mul,←sum_sub_distrib,←sum_add_distrib]
    apply sum_congr rfl
    intro g hg
    by_cases hN : 2 ≤ N+g
    · unfold P;rw [mul_left_comm,segAng,seg_angular _ _ (mem_range.mp hg) hN]
      ring
    simp [wtG,hN]
  unfold P at h
  rw [mul_comm (J Den),mul_assoc,ang_step,mul_add,mul_add,h,localOp]
  simp only [map_mul,map_sub,map_one,map_pow]
  ring

def Y (N a : ℕ) := coeff a (ang N)
def back (x : F) (N a : ℕ) := if a=0 then 0 else x N (a-1)
def flux (x : F) (N : ℕ) := ∑ g ∈ range 5, wtG N g*x (deps N g) 0
def c₁ (g : ℕ) : S := q0^(delta g)-q0^2+(1-q0^2)*↑(plusOne g)
def c₂ (g : ℕ) : S := (q0^(delta g)-q0^2)*↑(plusOne g)
def mix (x : F) (N a g : ℕ) := (1-q0^2)*x (deps N g) (a+1)
    + c₁ g*x (deps N g) a + c₂ g*back x (deps N g) a
def comb (N a : ℕ) : S :=
    (1-q0^2)*(↑((N+1).choose (a+1))) - q0^2*↑((N+1).choose a)
def err (x : F) (N a : ℕ) :=
    comb N a*flux x N - (∑ g ∈ range 5, wtG N g*mix x N a g) +
      q0^2*(1-q0^2)*((1-q0^2)*x N a-q0^2*back x N a)

theorem V_coeff (n i : ℕ) : coeff i (V^n)=(n.choose i:S) := by
  rw [V,add_comm,add_pow,map_sum]
  by_cases hi : i ≤ n
  · rw [sum_eq_single_of_mem i (mem_range.mpr (by omega))]
    · rw [one_pow,mul_one,←map_natCast (PowerSeries.C (R:=S)),coeff_mul_C,
        coeff_X_pow,ite_eq_left rfl,one_mul]
    intro j _ hj
    rw [one_pow,mul_one,←map_natCast (PowerSeries.C (R:=S)),coeff_mul_C,
      coeff_X_pow,ite_eq_right (Ne.symm hj),zero_mul]
  · rw [Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero]
    apply sum_eq_zero
    intro j hj
    simp only [mem_range] at hj
    rw [one_pow,mul_one,←map_natCast (PowerSeries.C (R:=S)),coeff_mul_C,
      coeff_X_pow,ite_eq_right (by omega),zero_mul]

theorem Y_eq (N a : ℕ) :
    Y N a = rowSum N (fun x => q0^x.1*↑(x.1.choose a)*W x) := by
  rw [Y,ang,rowSum,map_sum]
  refine sum_congr rfl (fun i _ => ?_)
  simp only [mul_pow,←map_pow,coeff_mul_C,coeff_C_mul,V_coeff]
theorem Y_zero (N : ℕ) : Y N 0=edge N := by simp [Y_eq,edge]
theorem Y_last (N a : ℕ) (h : N < a) : Y N a=0 := by
  rw [Y_eq,rowSum]
  apply sum_eq_zero
  intro i hi
  simp only [mem_range] at hi
  simp only [Nat.choose_eq_zero_of_lt (show i<a by omega),Nat.cast_zero,mul_zero,zero_mul]
theorem Y_div (N a : ℕ) : (X:S)^(3*N) ∣ Y N a := by
  rw [Y_eq,rowSum]
  apply Finset.dvd_sum
  intro i hi
  simp only [mem_range] at hi
  apply dvd_mul_of_dvd_right
  rw [W,size,show i+(N-i)=N by omega]
  exact dvd_mul_right _ _
theorem edge_zero : Y 0 0=V0 0 := by
  rw [Y_zero,edge,rowSum]
  simp [W,size,show ((0,0):Idx)=0 by rfl]

def dng : Aux := (V-1)*(1-J q0^2*V)
theorem dng_eq : dng=J (1-q0^2)*X-J (q0^2)*X^2 := by
  simp only [dng,V,map_sub,map_one,map_pow];ring
theorem cap_eq (g : ℕ) :
    cap (J q0) V g = J (1-q0^2)+J (c₁ g)*X+J (c₂ g)*X^2 := by
  unfold cap c₁ c₂
  have h : V^(plusOne g)=1+J (↑(plusOne g))*X := by
    unfold plusOne V;split <;> simp
  rw [h,V]
  simp only [map_sub,map_add,map_pow,map_one,map_mul,map_natCast]
  ring
theorem lag_coeff (N a : ℕ) : coeff (a+1) (X^2*ang N)=back Y N a := by
  unfold Layers.back
  rw [coeff_X_pow_mul']
  split_ifs <;> try omega
  all_goals simp [Y,show a+1-2=a-1 by omega]
theorem dng_coeff (N a : ℕ) :
    coeff (a+1) (dng*ang N)=(1-q0^2)*Y N a-q0^2*back Y N a := by
  rw [dng_eq,sub_mul,mul_assoc,mul_assoc,map_sub,coeff_C_mul,coeff_C_mul,lag_coeff,
    coeff_succ_X_mul];rfl
theorem srcC (a : ℕ) : coeff (a+1) dng =
    (if a=0 then 1-q0^2 else 0)-(if a=1 then q0^2 else 0) := by
  rw [dng_eq,map_sub,coeff_C_mul,coeff_C_mul,coeff_X,coeff_X_pow]
  split_ifs <;> try omega
  all_goals ring
theorem deltaC (N a : ℕ) : coeff (a+1) (deltaAng N) =
    ∑ g ∈ range 5,wtG N g*mix Y N a g := by
  rw [deltaAng,map_sum]
  apply sum_congr rfl
  intro g _
  rw [mul_assoc,coeff_C_mul,cap_eq,add_mul,add_mul,mul_assoc,mul_assoc,
    map_add,map_add,coeff_C_mul,coeff_C_mul,coeff_C_mul,lag_coeff,coeff_succ_X_mul]
  rfl
theorem boxC (N a : ℕ) :
    coeff (a+1) (V^(N+1)*(1-J q0^2*V))=comb N a := by
  have h : V^(N+1)*(1-J q0^2*V)=J (1-q0^2)*V^(N+1)-
      J (q0^2)*(X*V^(N+1)) := by
    simp only [V,map_sub,map_pow,map_one]
    ring
  rw [h,map_sub,coeff_C_mul,coeff_C_mul,coeff_succ_X_mul,V_coeff,V_coeff];rfl

theorem angular (N a : ℕ) :
    Den*((1-q0^2)*Y N a-q0^2*back Y N a) =
      (if a=0 then flux Y N else 0) +
      ((if a=0 then 1-q0^2 else 0)-(if a=1 then q0^2 else 0))*source N +
      q0^N * err Y N a := by
  have e := congrArg (coeff (a+1)) (ang_eq N)
  have h : (V-1)=(X:Aux) := by simp [V]
  have hu : control N=flux Y N := by simp only [control,flux,Y_zero]
  change coeff _ (J Den*dng*ang N) =
    coeff _ ((V-1)*J (control N)+ dng*J (source N)+J q0^N*
      (V^(N+1)*(1-J q0^2*V)*J (control N)-deltaAng N+
        J q0^2*(1-J q0^2)*dng*ang N)) at e
  rw [h,hu,mul_assoc (J Den),mul_assoc _ dng,
    show J q0^2*(1-J q0^2)=J (q0^2*(1-q0^2)) by rw [map_mul,map_sub,map_one,map_pow],
    ←map_pow J q0 N] at e
  simp only [map_add,map_sub,coeff_C_mul,coeff_mul_C,dng_coeff,srcC,boxC,deltaC,coeff_X,
    Nat.add_eq_right,ite_mul,zero_mul,one_mul] at e
  exact e

def geoInv (n : ℕ) : S := invOfUnit (1-X^n) 1
theorem gi (n : ℕ) (hn : n ≠ 0) : geoInv n*(1-T^n)=1 :=
  invOfUnit_mul _ _ (by simp [zero_pow hn])
def Ginv := (geoInv 2)^2*(geoInv 4)^2
theorem ge : Ginv*E=1 := by
  have h : geoInv 4*(1-q0^2)=1 := by unfold q0;rw [←pow_mul];exact gi 4 (by decide)
  have h' : geoInv 2*(1-q0)=1 := gi _ (by decide)
  calc
    Ginv*E=(geoInv 2*(1-q0))^2*(geoInv 4*(1-q0^2))^2 := by unfold Ginv E Den;ring
    _ = _ := by rw [h,h'];norm_num
theorem en : E≠0 := by intro h;have e := ge;rw [h,mul_zero] at e;exact zero_ne_one e

theorem flux_ge (x : F) (n : ℕ) : flux x (n+2)=∑ g ∈ range 5, step g*x (n+g) 0 := by
  unfold flux
  apply sum_congr rfl
  intro g _
  rw [wtG,ite_eq_left (by omega),deps,show n+2+g-2=n+g by omega]
theorem forward (n : ℕ) : Y (n+4) 0 =
    E*Y (n+2) 0 - (∑ g ∈ range 4,step g*Y (n+g) 0)-q0^(n+2)*err Y (n+2) 0 := by
  have h := angular (n+2) 0
  rw [flux_ge Y n,sum_range_succ,show step 4=1 by simp [step]] at h
  simp only [Layers.back,source,↓reduceIte,Nat.succ_ne_zero,mul_zero,
    add_zero,sub_zero,one_mul] at h
  unfold E
  linear_combination -h
theorem upward (N a : ℕ) (hN : 2 ≤ N) : Y N (a+1)=
    (Ginv*Den*q0^2)*Y N a + Ginv*(q0^N*err Y N (a+1)) := by
  have h := angular N (a+1)
  rw [source,ite_eq_right (show N ≠ 0 by omega)] at h
  simp only [Layers.back,Nat.succ_ne_zero,↓reduceIte,mul_zero,zero_add,Nat.add_sub_cancel] at h
  have he := ge
  unfold E at he
  linear_combination Ginv*h-Y N (a+1)*he

abbrev Grid := ℕ → ℕ → S
def high (x : Grid) (N a : ℕ) : S :=
  if a=0 then E*x (N-2) 0 - (∑ g ∈ range 4,step g*x (N-4+g) 0)-
    q0^(N-2)*err x (N-2) 0
  else (Ginv*Den*q0^2)*x N (a-1)+Ginv*(q0^N*err x N a)
theorem Y_high {N : ℕ} (hN : 4 ≤ N) (a : ℕ) : Y N a=high Y N a := by
  cases a with
  | zero =>
    obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le hN
    subst N
    rw [high,ite_eq_left rfl,add_comm 4 n,show n+4-2=n+2 by omega,Nat.add_sub_cancel]
    exact forward n
  | succ a => exact upward _ _ (by omega)

/- A weighted sum of absolute coefficients on a smaller disk. -/

def amount (r : ℝ) (f : S) (i : ℕ) : ℝ := |(↑(coeff i f : ℤ):ℝ)| * r^i
def cost (r : ℝ) (f : S) (B : ℝ) :=
  0 ≤ r ∧ ∀ n, ∑ i ∈ range n, amount r f i ≤ B
section Bounds
variable {r B C D : ℝ} {a b : S}
theorem nonneg (hr : 0 ≤ r) (a : S) (j : ℕ) : 0 ≤ amount r a j := by
  unfold amount;positivity
theorem cost.le (h : cost r a B) (hc : B ≤ C) : cost r a C :=
  ⟨h.1,fun j => (h.2 j).trans hc⟩
theorem cost.nn (h : cost r a B) : 0 ≤ B := by simpa using h.2 0
theorem cost.sum (h : cost r a B) : Summable (amount r a) :=
  summable_of_sum_range_le (nonneg h.1 _) h.2
theorem cost.tsum (h : cost r a B) : ∑' i, amount r a i ≤ B :=
  Real.tsum_le_of_sum_range_le (nonneg h.1 _) h.2
theorem cost.add (h : cost r a B) (h' : cost r b C) : cost r (a+b) (B+C) := by
  refine ⟨h.1,fun n => le_trans ?_ (add_le_add (h.2 n) (h'.2 n))⟩
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro i _
  simp only [amount,map_add,Int.cast_add,←add_mul]
  exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (pow_nonneg h.1 _)
theorem cost.neg (h : cost r a B) : cost r (-a) B := by simpa [cost,amount] using h
theorem cost.sub (h : cost r a B) (h' : cost r b C) : cost r (a-b) (B+C) := by
  rw [sub_eq_add_neg];exact h.add h'.neg
theorem cost.mul (h : cost r a B) (h' : cost r b C) : cost r (a*b) (B*C) := by
  have hi : (∑' i, amount r a i)*(∑' i, amount r b i) ≤ B*C :=
    mul_le_mul h.tsum h'.tsum (tsum_nonneg (nonneg h.1 _)) h.nn
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm h.sum.norm h'.sum.norm] at hi
  have hs := summable_sum_mul_antidiagonal_of_summable_norm' h.sum.norm h.sum h'.sum.norm h'.sum
  refine ⟨h.1,fun n => le_trans ?_ (le_trans (hs.sum_le_tsum (range n) ?_) hi)⟩
  · apply sum_le_sum
    intro i _
    unfold amount
    rw [coeff_mul,Int.cast_sum]
    apply (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) (pow_nonneg h.1 i)).trans
    rw [sum_mul]
    refine sum_le_sum fun p hp => ?_
    have he := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    rw [Int.cast_mul,abs_mul,←he,pow_add]
    exact le_of_eq (by ring)
  · exact fun _ _ => sum_nonneg fun _ _ => mul_nonneg (nonneg h.1 _ _) (nonneg h.1 _ _)
theorem cost_zero (hr : 0 ≤ r) : cost r 0 0 := ⟨hr,by simp [amount]⟩
theorem cost_nat (hr : 0 ≤ r) (n : ℕ) : cost r (n:S) (n:ℝ) := by
  refine ⟨hr,fun j => ?_⟩
  cases j with
  | zero => simp
  | succ j =>
    rw [sum_eq_single_of_mem 0 (by simp)]
    · simp [amount]
    intro i _ hi
    simp only [amount,←map_natCast (PowerSeries.C (R:=ℤ)),coeff_C,ite_eq_right hi,
      Int.cast_zero,abs_zero,zero_mul]

theorem cost_one (hr : 0 ≤ r) : cost r 1 1 := by simpa using cost_nat hr 1
theorem cost_X (hr : 0 ≤ r) (n : ℕ) : cost r (T^n) (r^n) := by
  refine ⟨hr,fun j => ?_⟩
  have he (i : ℕ) : amount r (T^n) i=if i=n then r^n else 0 := by
    simp only [amount,T,coeff_X_pow];split_ifs with hi <;> simp [*]
  simp_rw [he,sum_ite_eq',mem_range]
  split <;> first | exact le_rfl | positivity
theorem cost.pow (h : cost r a B) (n : ℕ) : cost r (a^n) (B^n) := by
  induction n with
  | zero => simp only [pow_zero];exact cost_one h.1
  | succ n ih => rw [pow_succ,pow_succ];exact ih.mul h

theorem cost_sum (l : Finset ι) {f : ι → S} (hr : 0 ≤ r)
    (h : ∀ i ∈ l, cost r (f i) B) : cost r (∑ i ∈ l, f i) (l.card*B) := by
  induction l using Finset.induction_on with
  | empty => rw [sum_empty,card_empty,Nat.cast_zero,zero_mul];exact cost_zero hr
  | insert i l hi ih =>
    rw [sum_insert hi,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul,
      add_comm (↑l.card*B)]
    exact (h i (mem_insert_self _ _)).add (ih (fun j hj => h _ (mem_insert_of_mem hj)))

theorem amount_eq (z : ℂ) (a : S) (n : ℕ) :
    amount ‖z‖ a n=‖term (castC (toQ a)) z n‖ := by
  rw [amount,term,norm_mul,norm_pow,castC_norm,toQ,coeff_map,Int.coe_castRingHom]
  simp only [←Rat.norm_cast_real,Real.norm_eq_abs,Rat.cast_intCast,mul_comm]
theorem cost.slow (h : cost r a B) : slow r a := by
  intro z hz
  apply Summable.of_norm_bounded h.sum
  intro i
  rw [←amount_eq]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz.le _) (abs_nonneg _)
theorem cost_some {s : ℝ} (hr : 0 ≤ r) (hr' : r < s) (h : slow s a) :
    ∃ B, cost r a B := by
  have hs := (h (r:ℂ) (by simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr])).norm
  simp_rw [←amount_eq,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr] at hs
  exact ⟨_,hr,fun n => hs.sum_le_tsum _ (fun _ _ => nonneg hr _ _)⟩

theorem inv_cost (hr : 0 ≤ r) (hr' : r<1) (n : ℕ) (hn : n≠0) :
    ∃ M, cost r (geoInv n) M := by
  have ha (i : ℕ) : |(↑(coeff i (geoInv n) : ℤ):ℝ)| ≤ 1 := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      have h := congrArg (coeff i) (gi n hn)
      rw [mul_sub,mul_one,mul_comm _ (T^n),map_sub,T,coeff_X_pow_mul',coeff_one] at h
      by_cases he : n ≤ i
      · rw [ite_eq_left he,ite_eq_right (by omega),sub_eq_zero] at h
        rw [h];exact ih _ (by omega)
      rw [ite_eq_right he,sub_zero] at h
      rw [h];split <;> norm_num
  have hs := summable_geometric_of_lt_one hr hr'
  refine ⟨_,hr,fun j => le_trans ?_ (hs.sum_le_tsum (range j) (fun i _ => pow_nonneg hr i))⟩
  apply sum_le_sum
  intro i _
  exact mul_le_of_le_one_left (pow_nonneg hr i) (ha i)
end Bounds

theorem poly_nat (n : ℕ) : poly (n:S) := by rw [←map_natCast (PowerSeries.C (R:=ℤ))];exact poly_const _
theorem p2 : poly (2:S) := by simpa using poly_nat 2
theorem p4 : poly (4:S) := by simpa using poly_nat 4
theorem pq : poly q0 := poly_X.pow 2
theorem pd : poly Den := ((poly_one.sub pq).pow 2).mul (poly_one.sub (pq.pow 2))
theorem pe : poly E := pd.mul (poly_one.sub (pq.pow 2))
theorem pstep (g : ℕ) : poly (step g) := by
  have h : poly (-(2:S)) := by simpa using (poly_zero (F:=ℤ)).sub p2
  unfold step
  split_ifs
  · exact pq.pow _
  · exact (h.mul (pq.pow _)).mul (poly_one.add pq)
  · exact ((pq.pow _).add (p4.mul (pq.pow _))).add (pq.pow _)
  · exact (h.mul pq).mul (poly_one.add pq)
  · exact poly_one
theorem pc₁ (g : ℕ) : poly (c₁ g) :=
  ((pq.pow _).sub (pq.pow 2)).add ((poly_one.sub (pq.pow 2)).mul (poly_nat _))
theorem pc₂ (g : ℕ) : poly (c₂ g) :=
  ((pq.pow _).sub (pq.pow 2)).mul (poly_nat _)
structure Caps (r B : ℝ) : Prop where
  pos : 0 ≤ r
  big : 1 ≤ B
  sq : cost r (q0^2) B
  co : cost r (1-q0^2) B
  prod : cost r (q0^2*(1-q0^2)) B
  t : ∀ g < 5, cost r (step g) B
  l : ∀ g < 5, cost r (c₁ g) B
  s : ∀ g < 5, cost r (c₂ g) B
  e : cost r E B
  gi : cost r Ginv B
  up : cost r (Ginv*Den*q0^2) B

theorem get_caps (r : ℝ) (h : 0 < r) (h' : r < 1) : ∃ B, Caps r B := by
  obtain ⟨m,hm⟩ := inv_cost h.le h' 2 (by decide)
  obtain ⟨n,hn⟩ := inv_cost h.le h' 4 (by decide)
  have hg : cost r Ginv (m^2*n^2) := (hm.pow 2).mul (hn.pow 2)
  obtain ⟨d,hd⟩ := cost_some h.le h' (poly_slow pd)
  let l : Finset S := {q0^2,1-q0^2,q0^2*(1-q0^2),E} ∪
    ((range 5).image step ∪ (range 5).image c₁ ∪ (range 5).image c₂)
  have he (x : S) (hx : x∈l) : ∃ B, cost r x B := by
    apply cost_some h.le h'
    apply poly_slow
    simp only [l,mem_union,mem_insert,mem_singleton,mem_image] at hx
    rcases hx with (rfl|rfl|rfl|rfl)|((⟨i,_,rfl⟩|⟨i,_,rfl⟩)|⟨i,_,rfl⟩)
    · exact pq.pow _
    · exact poly_one.sub (pq.pow _)
    · exact (pq.pow _).mul (poly_one.sub (pq.pow _))
    · exact pe
    · exact pstep _
    · exact pc₁ _
    · exact pc₂ _
  choose! b hb using he
  obtain ⟨K,hk⟩ := (l.finite_toSet.image b).bddAbove
  let B := max (max K 1) (max (m^2*n^2) (m^2*n^2*d*(r^2)^2))
  have hB (x : S) (hx : x∈l) : cost r x B :=
    (hb _ hx).le ((hk (Set.mem_image_of_mem _ hx)).trans (le_trans (le_max_left _ _) (le_max_left _ _)))
  refine ⟨B,h.le,le_trans (le_max_right K 1) (le_max_left _ _),
    hB _ (by simp [l]),hB _ (by simp [l]),hB _ (by simp [l]),?_,?_,?_,hB _ (by simp [l]),
    hg.le (le_trans (le_max_left _ _) (le_max_right _ _)),
    ((hg.mul hd).mul ((cost_X h.le 2).pow 2)).le (le_trans (le_max_right _ _) (le_max_right _ _))⟩
  all_goals intro g hg';apply hB;simp only [l,mem_union];right
  · exact Or.inl (Or.inl (mem_image_of_mem _ (mem_range.mpr hg')))
  · exact Or.inl (Or.inr (mem_image_of_mem _ (mem_range.mpr hg')))
  · exact Or.inr (mem_image_of_mem _ (mem_range.mpr hg'))

section BoundHigh
variable {r B C : ℝ} {x : Grid}

def bounded (r C : ℝ) (x : Grid) := ∀ N a, cost r (x N a) (C^(N+a))

theorem choose_cap (hC : 1 ≤ C) (n i : ℕ) :
    (↑(n.choose i):ℝ) ≤ C^i*(1/C+1)^n := by
  have h : 0 < C := by linarith
  by_cases hi : i ≤ n
  · rw [add_pow]
    apply le_trans _ (mul_le_mul_of_nonneg_left (single_le_sum
      (f:=fun j => (1/C)^j*1^(n-j)*(↑(n.choose j):ℝ))
      (fun j _ => by positivity) (mem_range.mpr (show i < n+1 by omega))) (by positivity))
    rw [one_pow,mul_one,←mul_assoc,←mul_pow,mul_one_div,div_self h.ne',one_pow,one_mul]
  rw [Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero]
  positivity

theorem cost_comb (hb : Caps r B) (hC : 1 ≤ C) (N a : ℕ) :
    cost r (comb N a) (2*B*C^(a+1)*(1/C+1)^(N+1)) := by
  have h : 0 < C := by linarith
  have h' := (choose_cap hC (N+1) a).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ hC (show a ≤ a+1 by omega)) (by positivity))
  refine ((hb.co.mul ((cost_nat hb.pos _).le (choose_cap hC (N+1) (a+1)))).sub
    (hb.sq.mul ((cost_nat hb.pos _).le h'))).le ?_
  exact le_of_eq (by ring)

theorem cap_wt (hb : Caps r B) (N g : ℕ) (hg : g < 5) :
    cost r (wtG N g) B := by
  unfold wtG
  split
  · exact hb.t g hg
  · exact (cost_zero hb.pos).le (by linarith [hb.big])

theorem cap_flux (hb : Caps r B) (hC : 1 ≤ C) (hx : bounded r C x) (N : ℕ) :
    cost r (flux x N) (5*B*C^(N+2)) := by
  convert cost_sum (range 5) (f:=fun g => wtG N g*x (deps N g) 0) hb.pos
    (B:=B*C^(N+2)) (fun g hg => (cap_wt hb N g (mem_range.mp hg)).mul
      ((hx _ _).le (pow_le_pow_right₀ hC (by unfold deps;have := mem_range.mp hg;omega)))) using 1
  all_goals norm_num [flux,mul_assoc]

theorem cap_back (h : 0 ≤ r) (hC : 1 ≤ C) (hx : bounded r C x) (N a : ℕ) :
    cost r (back x N a) (C^(N+a)) := by
  unfold Layers.back
  split
  · exact (cost_zero h).le (pow_nonneg (by linarith) _)
  · exact (hx _ _).le (pow_le_pow_right₀ hC (by omega))

theorem cap_mix (hb : Caps r B) (hC : 1 ≤ C) (hx : bounded r C x)
    (N a g : ℕ) (hg : g < 5) : cost r (mix x N a g) (3*B*C^(N+a+3)) := by
  have h (l : ℕ) (hl : l ≤ a+1) := pow_le_pow_right₀ hC
    (show deps N g+l ≤ N+a+3 by unfold deps;omega)
  exact (((hb.co.mul ((hx _ _).le (h (a+1) le_rfl))).add
    ((hb.l g hg).mul ((hx _ _).le (h a (by omega))))).add
    ((hb.s g hg).mul ((cap_back hb.pos hC hx _ _).le (h a (by omega))))).le
      (le_of_eq (by ring))

theorem cap_err (hb : Caps r B) (hC : 1 ≤ C) (hx : bounded r C x) (N a : ℕ) :
    cost r (err x N a) (27*B^2*C^(N+a+3)*(1/C+1)^(N+1)) := by
  have h : 0 < C := by linarith
  have hn : 0 ≤ B := by linarith [hb.big]
  have hv : 1 ≤ (1/C+1)^(N+1) := one_le_pow₀ (by simp [h.le])
  have hm := cost_sum (range 5) (f:=fun g => wtG N g*mix x N a g) hb.pos
    (fun g hg => (cap_wt hb N g (mem_range.mp hg)).mul (cap_mix hb hC hx N a g (mem_range.mp hg)))
  have hc := pow_le_pow_right₀ hC (show N+a ≤ N+a+3 by omega)
  refine ((((cost_comb hb hC N a).mul (cap_flux hb hC hx N)).sub hm).add
    (hb.prod.mul ((hb.co.mul ((hx _ _).le hc)).sub
      (hb.sq.mul ((cap_back hb.pos hC hx _ _).le hc))))).le ?_
  rw [card_range]
  have hx' := mul_le_mul_of_nonneg_left hv (show 0 ≤ 17*B^2*C^(N+a+3) by positivity)
  norm_num at hx' ⊢
  simp only [pow_add] at hx' ⊢
  linarith only [hx']

def fits (r B C : ℝ) (N : ℕ) :=
  54*B^3*C^3*(1/C+1)*(r^2*(1/C+1))^N ≤ 1

theorem cap_damp (hb : Caps r B) (hC : 1 ≤ C) (hx : bounded r C x) (N a : ℕ)
    (hf : fits r B C N) : cost r (q0^N*err x N a) (C^(N+a)/(2*B)) := by
  have h : 0 < C := by linarith
  have hn : 0 < B := by linarith [hb.big]
  refine (((cost_X hb.pos 2).pow N).mul (cap_err hb hC hx N a)).le ?_
  rw [le_div_iff₀ (by positivity)]
  unfold fits at hf
  convert mul_le_mul_of_nonneg_right hf (pow_nonneg h.le (N+a)) using 1 <;>
    simp only [one_mul,mul_pow,pow_add]; ring

theorem get_fit (hb : Caps r B) (hr : r<1) :
    ∃ C : ℝ, 1 ≤ C ∧ 10*B ≤ C ∧ ∃ L : ℕ, 4 ≤ L ∧ ∀ N : ℕ, L ≤ N+2 → fits r B C N := by
  have ht : 0 < 1-r^2 := by nlinarith [hb.pos]
  let C := max (10*B) (1/(1-r^2))
  have hc : 10*B ≤ C := le_max_left _ _
  have hC : 1 ≤ C := by linarith [hb.big]
  have h : 0 < C := by linarith
  have h' : r^2*(1/C+1) < 1 := by
    have hd : 1 ≤ C*(1-r^2) := (div_le_iff₀ ht).mp (le_max_right _ _)
    rw [div_add_one h.ne',←mul_div_assoc,div_lt_iff₀ h]
    linarith
  have hl := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) h').const_mul
    (54*B^3*C^3*(1/C+1))
  rw [mul_zero] at hl
  obtain ⟨n,hn⟩ := Filter.eventually_atTop.1 (hl.eventually (gt_mem_nhds zero_lt_one))
  exact ⟨C,hC,hc,n+4,by omega,fun N hN => (hn N (by omega)).le⟩

set_option maxHeartbeats 600000 in
theorem cap_high (hb : Caps r B) (hC : 1 ≤ C) (hc : 10*B ≤ C)
    (hx : bounded r C x) {L N : ℕ} (hl : 4 ≤ L) (hN : L ≤ N)
    (hf : ∀ j, L ≤ j+2 → fits r B C j) (a : ℕ) :
    cost r (high x N a) (C^(N+a)) := by
  have hp : 0 < C := by linarith
  have hn : 0 < B := by linarith [hb.big]
  have half (j : ℕ) (hj : 1 ≤ j) : 5*B*C^(j-1) ≤ C^j/2 := by
    have e : C^j=C*C^(j-1) := by rw [←pow_succ',Nat.sub_add_cancel hj]
    rw [e]
    linarith only [mul_le_mul_of_nonneg_right hc (pow_nonneg hp.le (j-1))]
  unfold high
  split_ifs with ha
  · subst a
    have hs := cost_sum (range 4) (f:=fun g => step g*x (N-4+g) 0) hb.pos (B:=B*C^(N-1))
      (fun g hg => (hb.t g (by have := mem_range.mp hg;omega)).mul
        ((hx _ _).le (pow_le_pow_right₀ hC (by have := mem_range.mp hg;omega))))
    have h₁ := pow_le_pow_right₀ hC (show N-2+0 ≤ N-1 by omega)
    refine (((hb.e.mul ((hx (N-2) 0).le h₁)).sub hs).sub
      (cap_damp hb hC hx (N-2) 0 (hf (N-2) (by omega)))).le ?_
    have h₂ := div_le_div₀ (pow_nonneg hp.le N) (pow_le_pow_right₀ hC (show N-2 ≤ N by omega))
      (show (0:ℝ)<2 by norm_num) (show (2:ℝ) ≤ 2*B by linarith [hb.big])
    norm_num
    linarith only [half N (by omega),h₂]
  · refine ((hb.up.mul (hx N (a-1))).add
      (hb.gi.mul (cap_damp hb hC hx N a (hf N (by omega))))).le ?_
    rw [show N+(a-1)=N+a-1 by omega,show B*(C^(N+a)/(2*B))=C^(N+a)/2 by field_simp]
    linarith only [half (N+a) (by omega),show 0 ≤ B*C^(N+a-1) by positivity]
end BoundHigh

/- The transition on high levels. Its iterates stabilize coefficient by
   coefficient, giving an expansion in finitely many bounded columns. -/

theorem high_sub (x y : Grid) (N a : ℕ) :
    high (x-y) N a=high x N a-high y N a := by
  have hb (j i : ℕ) : back (x-y) j i=back x j i-back y j i := by
    unfold Layers.back;split <;> simp
  have hf (j : ℕ) : flux (x-y) j=flux x j-flux y j := by
    simp only [flux,Pi.sub_apply,mul_sub,sum_sub_distrib]
  have hm (j i g : ℕ) : mix (x-y) j i g=mix x j i g-mix y j i g := by
    simp only [mix,hb,Pi.sub_apply,mul_sub];abel
  have he (j i : ℕ) : err (x-y) j i=err x j i-err y j i := by
    simp only [err,hb,Pi.sub_apply,hf,hm,mul_sub,sum_sub_distrib];abel
  unfold high
  split <;> simp only [he,Pi.sub_apply,mul_sub,sum_sub_distrib] <;> abel

theorem high_mul (c : S) (x : Grid) (N a : ℕ) :
    high (fun j i => c*x j i) N a=c*high x N a := by
  have m (u v : S) : u*(c*v)=c*(u*v) := mul_left_comm _ _ _
  let y : Grid := fun j i => c*x j i
  have hb (j i : ℕ) : back y j i=c*back x j i := by
    unfold Layers.back;split <;> simp [y]
  have hf (j : ℕ) : flux y j=c*flux x j := by
    simp only [flux,y,m,mul_sum]
  have hm (j i g : ℕ) : mix y j i g=c*mix x j i g := by
    simp only [mix,hb,y,m,mul_add]
  have he (j i : ℕ) : err y j i=c*err x j i := by
    simp only [err,hf,hm,hb,y,m,mul_sub,mul_sum,mul_add]
  change high y N a=_
  unfold high
  split <;> simp only [he,y,m,mul_sub,mul_sum,mul_add]
theorem high_zero (N a : ℕ) : high 0 N a=0 := by
  have h := high_sub 0 0 N a
  simpa using h

theorem high_add (x y : Grid) (N a : ℕ) :
    high (x+y) N a=high x N a+high y N a := by
  have h := high_sub (x+y) y N a
  rw [add_sub_cancel_right] at h
  exact (eq_sub_iff_add_eq.mp h).symm

theorem high_sum (l : Finset ι) (x : ι → Grid) (N a : ℕ) :
    high (∑ i ∈ l,x i) N a=∑ i ∈ l,high (x i) N a := by
  induction l using Finset.induction_on with
  | empty => simp [high_zero]
  | insert i l hi ih => rw [sum_insert hi,sum_insert hi,high_add,ih]

theorem xq : (X:S) ∣ q0 := dvd_pow_self X (by decide : 2 ≠ 0)
theorem err_dvd (x : Grid) (d : S) (N a : ℕ)
    (h : ∀ i ≤ N+2, ∀ j, d ∣ x i j) : d ∣ err x N a := by
  have hb (i : ℕ) (hi : i ≤ N+2) : d ∣ back x i a := by
    unfold Layers.back;split
    · exact dvd_zero _
    · exact h i hi _
  have hf : d ∣ flux x N := by
    apply Finset.dvd_sum
    intro g hg
    exact dvd_mul_of_dvd_right (h _ (by unfold deps;have := mem_range.mp hg;omega) _) _
  unfold err
  refine dvd_add (dvd_sub (dvd_mul_of_dvd_right hf _) (Finset.dvd_sum ?_))
    (dvd_mul_of_dvd_right (dvd_sub (dvd_mul_of_dvd_right (h N (by omega) _) _)
      (dvd_mul_of_dvd_right (hb N (by omega)) _)) _)
  intro g hg
  have hd : deps N g ≤ N+2 := by unfold deps;have := mem_range.mp hg;omega
  exact dvd_mul_of_dvd_right (dvd_add (dvd_add (dvd_mul_of_dvd_right (h _ hd _) _)
    (dvd_mul_of_dvd_right (h _ hd _) _)) (dvd_mul_of_dvd_right (hb _ hd) _)) _

def closeAt (x : Grid) (t : ℕ) := ∀ k N : ℕ, 4*k+N ≤ t → ∀ a, (X:S)^k ∣ x N a
theorem close_high (x : Grid) (t : ℕ) (h : closeAt x t) (k N : ℕ)
    (hN : 4 ≤ N) (ht : 4*k+N ≤ t+1) (a : ℕ) : (X:S)^k ∣ high x N a := by
  cases k with
  | zero => simp
  | succ k =>
    have he (i j : ℕ) (hi : 1 ≤ i) (hi' : i ≤ N) :
        (X:S)^(k+1) ∣ q0^i*err x i j := by
      rw [pow_succ']
      exact mul_dvd_mul (xq.trans (dvd_pow_self _ (by omega))) (err_dvd _ _ i j
        (fun m hm => h k m (by omega)))
    unfold high
    split
    · refine dvd_sub (dvd_sub (dvd_mul_of_dvd_right (h _ _ (by omega) _) _)
        (Finset.dvd_sum ?_)) (he _ _ (by omega) (by omega))
      intro g hg
      exact dvd_mul_of_dvd_right (h _ _ (by have := mem_range.mp hg;omega) _) _
    · refine dvd_add ?_ (dvd_mul_of_dvd_right (he _ _ (by omega) (by omega)) _)
      rw [pow_succ']
      exact mul_dvd_mul (dvd_mul_of_dvd_right (xq.trans (dvd_pow_self _ (by decide : 2 ≠ 0))) _)
        (h _ _ (by omega) _)

def evolve (L : ℕ) (b x : Grid) : Grid := fun N a => if N < L then b N a else high x N a
def stage (L : ℕ) (b : Grid) : ℕ → Grid
  | 0 => 0
  | k+1 => evolve L b (stage L b k)

theorem close_begin (x : Grid) : closeAt x 0 := by
  intro k N he a
  rw [show k=0 by omega,pow_zero]
  exact one_dvd _
theorem close_next {L : ℕ} (hL : 4 ≤ L) (b x y : Grid) (t : ℕ) (h : closeAt (x-y) t) :
    closeAt (evolve L b x-evolve L b y) (t+1) := by
  intro k N ht a
  simp only [evolve,Pi.sub_apply]
  split
  · rw [sub_self];exact dvd_zero _
  · rw [←high_sub];exact close_high _ t h k N (by omega) ht a

theorem close_stages {L : ℕ} (hL : 4 ≤ L) (b : Grid) (i j : ℕ) (hi : i ≤ j) :
    closeAt (stage L b i-stage L b j) i := by
  induction i generalizing j with
  | zero => exact close_begin _
  | succ i ih =>
    cases j with
    | zero => omega
    | succ j => exact close_next hL b _ _ i (ih j (by omega))

def depth (k N : ℕ) := 4*(k+1)+N
def extend (L : ℕ) (b : Grid) : Grid :=
  fun N a => PowerSeries.mk fun k => coeff k (stage L b (depth k N) N a)

theorem close_value {i k N a : ℕ} {x y : Grid} (hx : closeAt (x-y) i)
    (hi : depth k N ≤ i) : coeff k (x N a)=coeff k (y N a) := by
  have e := X_pow_dvd_iff.mp (hx (k+1) N hi a) k (by omega)
  simpa only [Pi.sub_apply,map_sub,sub_eq_zero] using e
theorem extend_value {L : ℕ} (hL : 4 ≤ L) (b : Grid) (k N a i : ℕ)
    (hi : depth k N ≤ i) : coeff k (extend L b N a)=coeff k (stage L b i N a) := by
  rw [extend,coeff_mk]
  exact close_value (close_stages hL b _ _ hi) le_rfl

theorem close_extend {L : ℕ} (hL : 4 ≤ L) (b : Grid) (i : ℕ) :
    closeAt (extend L b-stage L b i) i := by
  intro k N ht a
  apply X_pow_dvd_iff.mpr
  intro j hj
  simp only [Pi.sub_apply,map_sub,sub_eq_zero]
  exact extend_value hL b j N a i (by unfold depth;omega)

theorem extend_evolves {L : ℕ} (hL : 4 ≤ L) (b : Grid) :
    evolve L b (extend L b)=extend L b := by
  funext N a
  ext k
  rw [extend_value hL b k N a (depth k N+1) (by omega)]
  exact close_value (close_next hL b _ _ _ (close_extend hL b (depth k N))) (by omega)

theorem evolve_unique {L : ℕ} (hL : 4 ≤ L) (b x y : Grid)
    (hx : evolve L b x=x) (hy : evolve L b y=y) : x=y := by
  have h (i : ℕ) : closeAt (x-y) i := by
    induction i with
    | zero => exact close_begin _
    | succ i ih => simpa only [hx,hy] using close_next hL b _ _ _ ih
  funext N a
  ext k
  exact close_value (h (depth k N)) le_rfl

theorem extend_bound {r B C : ℝ} (hb : Caps r B) (hC : 1 ≤ C) (hc : 10*B ≤ C)
    {L : ℕ} (hl : 4 ≤ L) (hf : ∀ j, L ≤ j+2 → fits r B C j)
    {b : Grid} (h : bounded r C b) : bounded r C (extend L b) := by
  have hs (i : ℕ) : bounded r C (stage L b i) := by
    induction i with
    | zero =>
      intro N a
      exact (cost_zero hb.pos).le (pow_nonneg (by linarith) _)
    | succ i ih =>
      intro N a
      rw [stage,evolve]
      split_ifs with hn
      · exact h N a
      · exact cap_high hb hC hc ih hl (by omega : L ≤ N) hf a
  intro N a
  refine ⟨hb.pos,fun n => ?_⟩
  apply le_trans _ ((hs (depth n N) N a).2 n)
  apply le_of_eq
  refine sum_congr rfl (fun j hj => ?_)
  unfold amount
  rw [extend_value hl b j N a (depth n N) (by unfold depth;have := mem_range.mp hj;omega)]

abbrev Cell (L : ℕ) := Fin L × Fin L
def seed {L : ℕ} (i : Cell L) : Grid := fun N a =>
  if i.1.val=N ∧ i.2.val=a then 1 else 0
def basisY {L : ℕ} (i : Cell L) : S := Y i.1.val i.2.val
theorem seed_decomp (L N a : ℕ) (hn : N < L) :
    Y N a=∑ i : Cell L,basisY i*seed i N a := by
  by_cases ha : a < L
  · symm
    rw [sum_eq_single (⟨N,hn⟩,⟨a,ha⟩)]
    · simp [basisY,seed]
    · intro i _ hi
      have hf : ¬ (i.1.val=N ∧ i.2.val=a) := by
        intro h
        exact hi (Prod.ext (Fin.ext h.1) (Fin.ext h.2))
      simp [seed,hf]
    · simp
  · rw [Y_last N a (by omega)]
    symm
    apply sum_eq_zero
    intro i _
    simp [seed,show i.2.val ≠ a by omega]

theorem extend_decomp {L : ℕ} (hl : 4 ≤ L) (N a : ℕ) :
    Y N a=∑ i : Cell L,basisY i*extend L (seed i) N a := by
  let v (i : Cell L) : Grid := fun j k => basisY i*extend L (seed i) j k
  have e : Y=∑ i : Cell L,v i := by
    apply evolve_unique hl Y
    · funext j k
      rw [evolve]
      split
      · rfl
      · exact (Y_high (by omega) _).symm
    funext j k
    have et (i : Cell L) :
        (if j<L then seed i j k else high (extend L (seed i)) j k)=extend L (seed i) j k :=
      congrFun (congrFun (extend_evolves hl (seed i)) j) k
    rw [evolve,Finset.sum_apply,Finset.sum_apply]
    split_ifs with hj
    · rw [seed_decomp L j k hj]
      refine sum_congr rfl (fun i _ => ?_)
      simpa only [ite_eq_left hj,v] using congrArg (basisY i * ·) (et i)
    · rw [high_sum]
      refine sum_congr rfl (fun i _ => ?_)
      unfold v
      rw [high_mul]
      simpa only [ite_eq_right hj] using congrArg (basisY i * ·) (et i)
  simpa only [v,Finset.sum_apply] using congrFun (congrFun e N) a

theorem decomp {r : ℝ} (hr : 0 < r) (hr' : r<1) :
    ∃ (L : ℕ) (C : ℝ) (v : Cell L → Grid), 1 ≤ C ∧ (∀ i, bounded r C (v i)) ∧
      ∀ N a, Y N a=∑ i : Cell L,basisY i*v i N a := by
  obtain ⟨B,hb⟩ := get_caps r hr hr'
  obtain ⟨C,hC,hc,L,hL,hf⟩ := get_fit hb hr'
  refine ⟨L,C,fun i => extend L (seed i),hC,fun i =>
    extend_bound hb hC hc hL hf ?_,extend_decomp hL⟩
  intro N a
  unfold seed
  split
  · exact (cost_one hr.le).le (one_le_pow₀ hC)
  · exact (cost_zero hr.le).le (pow_nonneg (by linarith) _)

/- The small characteristic root and the quadratic extension on each disk. -/

def theta := (0-1:S)+2*q0+2*q0^2-q0^3
theorem ptheta : poly theta :=
  (((poly_zero.sub poly_one).add (p2.mul pq)).add (p2.mul (pq.pow 2))).sub (pq.pow 3)
def slant (z : S) := -1+(theta+1)*z-q0^3*z^2

theorem slant_step (n : ℕ) {x y : S} (h : X^n ∣ x-y) : X^(n+1) ∣ slant x-slant y := by
  have hb : (X:S) ∣ theta+1 := by rw [X_dvd_iff];simp [theta,q0,T]
  rw [pow_succ,show slant x-slant y=(x-y)*(theta+1-q0^3*(x+y)) by unfold slant;ring]
  exact mul_dvd_mul h (dvd_sub hb (dvd_mul_of_dvd_left (xq.trans (dvd_pow_self _ (by decide))) _))

theorem root_exists : ∃ z : S, 1-theta*z+q0^3*z^2=0 := by
  let v (n : ℕ) := slant^[n] (0:S)
  have e (n : ℕ) : v (n+1)=slant (v n) := Function.iterate_succ_apply' _ _ _
  have h (n j : ℕ) (hn : n ≤ j) : X^n ∣ v n-v j := by
    induction n generalizing j with
    | zero => simp
    | succ n ih =>
      cases j with
      | zero => omega
      | succ j => rw [e,e];exact slant_step _ (ih _ (by omega))
  let z : S := PowerSeries.mk fun k => coeff k (v (k+1))
  have hi (n : ℕ) : X^n ∣ z-v n := by
    apply X_pow_dvd_iff.mpr
    intro k hk
    rw [map_sub,show coeff k z=coeff k (v (k+1)) by simp [z],←map_sub]
    exact X_pow_dvd_iff.mp (h (k+1) n hk) k (by omega)
  have he : z=slant z := by
    apply by_powers
    intro n
    have hv := slant_step n (hi n)
    rw [←e] at hv
    exact (pow_dvd_pow X (show n ≤ n+1 by omega)).trans
      (by simpa using dvd_sub (hi (n+1)) hv)
  refine ⟨z,?_⟩
  unfold slant at he
  linear_combination he

def alpha : S := root_exists.choose
theorem alpha_eq : 1-theta*alpha+q0^3*alpha^2=0 := root_exists.choose_spec
theorem alpha_const : constantCoeff alpha = -1 := by
  have h := congrArg constantCoeff alpha_eq
  simp [theta,q0,T] at h
  linarith
def disc := theta-2*q0^3*alpha
theorem disc_sq : poly (disc^2) := by
  rw [show disc^2=theta^2-4*q0^3 by unfold disc;linear_combination 4*q0^3*alpha_eq]
  exact (ptheta.pow _).sub (p4.mul (pq.pow _))
theorem disc_ne : disc≠0 := by
  intro h
  simpa [disc,theta,q0,T] using congrArg constantCoeff h

abbrev FieldS := FractionRing S
def emb : S →+* FieldS := algebraMap S FieldS
theorem emb_inj : Function.Injective emb := IsFractionRing.injective _ _
theorem emb_ne {x : S} (h : x≠0) : emb x≠0 := by
  intro e;exact h (emb_inj (e.trans (map_zero emb).symm))

section Algebra
variable {s : ℝ} {a b c x y : S}

def inside (s : ℝ) (x : S) := ∃ a b : S, slow s a ∧ slow s b ∧ x=a+b*disc
theorem ins (ha : slow s a) : inside s a := ⟨a,0,ha,poly_slow poly_zero,by ring⟩
theorem ins_one : inside s 1 := ins (poly_slow poly_one)
theorem ins_zero : inside s 0 := ins (poly_slow poly_zero)
theorem ins_disc : inside s disc :=
  ⟨0,1,poly_slow poly_zero,poly_slow poly_one,by ring⟩
theorem inside.mul (ha : inside s a) (hb : inside s b) : inside s (a*b) := by
  obtain ⟨u,v,hu,hv,rfl⟩ := ha
  obtain ⟨m,n,hm,hn,rfl⟩ := hb
  exact ⟨u*m+v*n*disc^2,u*n+v*m,(hu.mul hm).add ((hv.mul hn).mul (poly_slow disc_sq)),
    (hu.mul hn).add (hv.mul hm),by ring⟩
theorem inside.add (ha : inside s a) (hb : inside s b) : inside s (a+b) := by
  obtain ⟨u,v,hu,hv,rfl⟩ := ha
  obtain ⟨m,n,hm,hn,rfl⟩ := hb
  exact ⟨u+m,v+n,hu.add hm,hv.add hn,by ring⟩
theorem inside.neg (ha : inside s a) : inside s (-a) := by
  obtain ⟨u,v,hu,hv,rfl⟩ := ha
  exact ⟨0-u,0-v,(poly_slow poly_zero).sub hu,(poly_slow poly_zero).sub hv,by ring⟩

def contained (s : ℝ) (f : FieldS) := ∃ a b : S, b≠0 ∧ inside s a ∧ inside s b ∧ emb b*f=emb a
theorem inside.mem (ha : inside s a) : contained s (emb a) :=
  ⟨a,1,one_ne_zero,ha,ins_one,by rw [map_one,one_mul]⟩
theorem cm_zero : contained s 0 := by rw [←map_zero emb];exact ins_zero.mem
def subK (s : ℝ) : Subfield FieldS where
  carrier := {x | contained s x}
  zero_mem' := cm_zero
  one_mem' := by change contained s 1;rw [←map_one emb];exact ins_one.mem
  add_mem' := by
    rintro x y ⟨a,b,hb,ha,hb',ex⟩ ⟨u,v,hv,hu,hv',ey⟩
    refine ⟨a*v+b*u,b*v,mul_ne_zero hb hv,(ha.mul hv').add (hb'.mul hu),hb'.mul hv',?_⟩
    simp only [map_mul,map_add,←ex,←ey]
    ring
  neg_mem' := by
    rintro x ⟨a,b,hb,ha,hb',ex⟩
    exact ⟨-a,b,hb,ha.neg,hb',by rw [map_neg,←ex,mul_neg]⟩
  mul_mem' := by
    rintro x y ⟨a,b,hb,ha,hb',ex⟩ ⟨u,v,hv,hu,hv',ey⟩
    refine ⟨a*u,b*v,mul_ne_zero hb hv,ha.mul hu,hb'.mul hv',?_⟩
    simp only [map_mul,←ex,←ey]
    ring
  inv_mem' := by
    rintro x ⟨a,b,hb,ha,hb',ex⟩
    by_cases h : x=0
    · rw [h,inv_zero];exact cm_zero
    have hx : a≠0 := by intro he;exact mul_ne_zero (emb_ne hb) h (by rw [ex,he,map_zero])
    exact ⟨b,a,hx,hb',ha,by rw [←ex,mul_inv_cancel_right₀ h]⟩

def base (s : ℝ) (x : S) := emb x ∈ subK s
theorem base_slow (h : slow s x) : base s x := (ins h).mem
theorem base_poly (h : poly x) : base s x := base_slow (poly_slow h)
theorem base.add (hx : base s x) (hy : base s y) : base s (x+y) := by
  rw [base,map_add];exact (subK s).add_mem hx hy
theorem base.sub (hx : base s x) (hy : base s y) : base s (x-y) := by
  rw [base,map_sub];exact (subK s).sub_mem hx hy
theorem base.mul (hx : base s x) (hy : base s y) : base s (x*y) := by
  rw [base,map_mul];exact (subK s).mul_mem hx hy
theorem base.pow (hx : base s x) (n : ℕ) : base s (x^n) := by
  rw [base,map_pow];exact (subK s).pow_mem hx n
theorem base.cancel (hx : base s x) (hne : x≠0) (h : base s (x*y)) : base s y := by
  rw [base,map_mul] at h
  rw [base,←mul_div_cancel_left₀ (emb y) (emb_ne hne)]
  exact (subK s).div_mem h hx
theorem base_one : base s 1 := base_poly poly_one
theorem base_q : base s q0 := base_poly pq
theorem q_ne : q0≠0 := pow_ne_zero 2 X_ne_zero
theorem base_alpha : base s alpha := by
  have h : (2:S)≠0 := by intro e;rw [←one_add_one_eq_two] at e;have h := congrArg constantCoeff e;rw [map_add,map_one,map_zero] at h;omega
  apply ((base_poly p2).mul (base_q.pow 3)).cancel (mul_ne_zero h (pow_ne_zero _ q_ne))
  rw [show 2*q0^3*alpha=theta-disc by unfold disc;ring]
  exact (base_poly ptheta).sub ins_disc.mem

theorem slow_nice (h : slow s x) : nice s (toQ x) :=
  ⟨x,1,one_ne_zero,poly_slow poly_one,h,by simp⟩
theorem inside.span (h : inside s x) : locSpan s (toQ disc) (toQ x) := by
  obtain ⟨u,v,hu,hv,rfl⟩ := h
  exact ⟨toQ u,toQ v,slow_nice hu,slow_nice hv,by rw [map_add,map_mul]⟩
theorem base.loc (h : base s x) : locAlong s (toQ disc) (toQ x) := by
  obtain ⟨a,b,hb,ha,hb',e⟩ := show contained s (emb x) from h
  rw [←map_mul] at e
  refine locAlong.form ?_ (Q_ne hb) hb'.span ?_
  · rw [←map_pow];exact slow_nice (poly_slow disc_sq)
  · rw [←map_mul,emb_inj e];exact ha.span
end Algebra

end Layers

end
end Avoidance
