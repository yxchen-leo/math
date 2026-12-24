module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Combinatorics.PermutationAvoidance.Layers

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

namespace Layers
open Arithmetic

/- Separate by a linear projection and clear the finitely many denominators. -/

structure Probe (s : ℝ) where
  op : S →+ FieldS
  killed : ∀ x, base s x → op x=0
  detect : ∀ x, op x=0 → base s x
  lin : ∀ a, base s a → ∀ x, op (a*x)=emb a*op x

section Dual
variable {s : ℝ} {P : Probe s} {u u' v v' a : S}

theorem retraction (K : Subfield FieldS) :
    ∃ g : FieldS →ₗ[K] K, ∀ w : K, g (w:FieldS)=w := by
  obtain ⟨g,hg⟩ := (Algebra.linearMap K FieldS).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (show Function.Injective (fun w : K => (w:FieldS)) from Subtype.val_injective))
  exact ⟨g,fun w => DFunLike.congr_fun hg w⟩

theorem get_probe (s : ℝ) [Fintype ι] (y : ι → S) :
    ∃ (P : Probe s) (u : ι → S), ∀ i, P.op (y i)=emb (u i) := by
  let K := subK s
  obtain ⟨g,hg⟩ := retraction K
  let f : S →+ FieldS := emb.toAddMonoidHom - K.subtype.toAddMonoidHom.comp
    (g.toAddMonoidHom.comp emb.toAddMonoidHom)
  have ef (x : S) : f x=emb x-(g (emb x):FieldS) := rfl
  obtain ⟨b,hb⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors S)
    univ (fun i => f (y i))
  have eb : emb b.val≠0 := emb_ne (nonZeroDivisors.coe_ne_zero b)
  let p : S →+ FieldS := (AddMonoidHom.mulLeft (emb b.val)).comp f
  have ep (x : S) : p x=emb b.val*f x := rfl
  have h₁ (x : S) (h : base s x) : p x=0 := by
    rw [ep,ef,hg (⟨emb x,h⟩:K),sub_self,mul_zero]
  have h₂ (x : S) (h : p x=0) : base s x := by
    rw [ep,ef,mul_eq_zero,or_iff_right eb,sub_eq_zero] at h
    rw [base,h]
    exact (g (emb x)).property
  have h₃ (a : S) (ha : base s a) (x : S) : p (a*x)=emb a*p x := by
    have em : (g (emb a*emb x):FieldS)=emb a*(g (emb x):FieldS) :=
      congrArg (fun w : K => (w:FieldS)) (g.map_smul (⟨emb a,ha⟩:K) (emb x))
    rw [ep,ep,ef,ef,map_mul,em]
    ring
  have hd (i : ι) : ∃ z : S, p (y i)=emb z := by
    obtain ⟨z,hz⟩ := hb i (mem_univ i)
    refine ⟨z,?_⟩
    rw [Algebra.smul_def] at hz
    exact hz.symm
  choose v hv using hd
  exact ⟨⟨p,h₁,h₂,h₃⟩,v,hv⟩

def links (P : Probe s) (u u' : S) := P.op u=emb u'
theorem links.add (h : links P u u') (k : links P v v') : links P (u+v) (u'+v') := by
  rw [links,map_add,map_add,h,k]
theorem links.sub (h : links P u u') (k : links P v v') : links P (u-v) (u'-v') := by
  rw [links,map_sub,map_sub,h,k]
theorem links.mul (h : links P u u') (ha : base s a) : links P (a*u) (a*u') := by
  rw [links,P.lin _ ha,map_mul,h]
theorem links.right (h : links P u u') (ha : base s a) : links P (u*a) (u'*a) := by
  rw [mul_comm u,mul_comm u'];exact h.mul ha
theorem links.cancel (ha : base s a) (hn : a≠0)
    (h : links P (a*u) (a*u')) : links P u u' := by
  rw [links,P.lin _ ha,map_mul] at h
  exact mul_left_cancel₀ (emb_ne hn) h
theorem links.cancel_add (h : links P (u+v) (u'+v')) (k : links P v v') :
    links P u u' := by simpa using h.sub k
theorem links.cancel_sub (h : links P (u-v) (u'-v')) (k : links P v v') :
    links P u u' := by simpa using h.add k
theorem links.eq (h : links P u u') (k : links P u v') : u'=v' :=
  emb_inj (Eq.trans (Eq.symm h) k)
theorem links.base (P : Probe s) (ha : base s a) : links P a 0 :=
  (P.killed _ ha).trans (map_zero _).symm
theorem link0 : links P 0 0 := (map_zero _).trans (map_zero _).symm
theorem link_sum (l : Finset ι) {x y : ι → S} (h : ∀ i ∈ l, links P (x i) (y i)) :
    links P (∑ i ∈ l,x i) (∑ i ∈ l,y i) := by
  rw [links,map_sum,map_sum]
  exact sum_congr rfl h
end Dual

/- Polynomial weights described by finite differences. -/

abbrev Row := ℕ → S
def deltaW (w : Row) : Row := fun i => w (i+1)-w i
def height : ℕ → Row → Prop
  | 0, w => ∀ i, w i=0
  | k+1, w => poly (w 0) ∧ height k (deltaW w)
def mark (w : Row) := ∃ k, height k w

section Marks
variable {w v : Row} {j k : ℕ}

theorem height.val (h : height k w) (i : ℕ) : poly (w i) := by
  induction k generalizing w i with
  | zero => rw [show w i=0 from h i];exact poly_zero
  | succ k ih =>
    rw [height] at h
    induction i with
    | zero => exact h.1
    | succ i hi =>
      simpa [deltaW] using (ih h.2 i).add hi
theorem height.zero (k : ℕ) : height k 0 := by
  induction k with
  | zero => exact fun _ => rfl
  | succ k ih => rw [height,show deltaW 0=0 by ext u;simp [deltaW]];exact ⟨poly_zero,ih⟩
theorem height.shift (h : height k w) (a : ℕ) : height k (fun i => w (i+a)) := by
  induction k generalizing w with
  | zero => exact fun _ => h _
  | succ k ih =>
    refine ⟨h.val _,?_⟩
    have e := ih (w:=deltaW w) h.2
    change height k (deltaW _)
    unfold deltaW
    simpa only [deltaW,show ∀ i, i+a+1=i+1+a from fun _ => by omega] using e
theorem height.add (h : height k w) (h' : height k v) :
    height k (fun i => w i+v i) := by
  induction k generalizing w v with
  | zero => intro i;dsimp only;rw [h i,h' i,zero_add]
  | succ k ih =>
    refine ⟨(h.val _).add (h'.val _),?_⟩
    rw [show deltaW (fun i => w i+v i)=(fun i => deltaW w i+deltaW v i) by
      funext i;unfold deltaW;ring]
    exact ih h.2 h'.2

theorem height.mul (h : height j w) (h' : height k v) :
    height (j+k) (fun i => w i*v i) := by
  induction j generalizing w k v with
  | zero =>
    rw [show (fun i => w i*v i)=(0:Row) by funext i;rw [h i,zero_mul];rfl]
    exact height.zero _
  | succ j ih =>
    induction k generalizing v with
    | zero =>
      rw [show (fun i => w i*v i)=(0:Row) by funext i;rw [h' i,mul_zero];rfl]
      exact height.zero _
    | succ k hk =>
      rw [Nat.add_succ]
      refine ⟨(h.val _).mul (h'.val _),?_⟩
      rw [show deltaW (fun i => w i*v i)=(fun i => deltaW w i*v (i+1)+w i*deltaW v i) by
        funext i;unfold deltaW;ring]
      have he := ih h.2 (h'.shift 1)
      rw [show j+(k+1)=j+1+k by omega] at he
      exact he.add (hk h'.2)

theorem mark_binom (j a : ℕ) : mark (fun n => (((n+j).choose a):S)) := by
  induction a with
  | zero =>
    simp only [Nat.choose_zero_right,Nat.cast_one]
    exact ⟨1,poly_one,fun _ => sub_self _⟩
  | succ a ih =>
    obtain ⟨k,h⟩ := ih
    refine ⟨k+1,poly_nat _,?_⟩
    have e : deltaW (fun n => (((n+j).choose (a+1)):S))=(fun n => (((n+j).choose a):S)) := by
      funext i
      rw [deltaW,show i+1+j=i+j+1 by omega,Nat.choose,Nat.cast_add,add_sub_cancel_right]
    rw [e];exact h

theorem mark.mul (h : mark w) (h' : mark v) : mark (fun i => w i*v i) := by
  obtain ⟨j,h⟩ := h
  obtain ⟨k,h'⟩ := h'
  exact ⟨_,h.mul h'⟩

theorem cost_height {r : ℝ} (hr : 0 ≤ r) (hr' : r<1) (h : height k w) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n, cost r (w n) (B*2^n) := by
  induction k generalizing w with
  | zero =>
    exact ⟨0,le_rfl,fun i => by rw [h i,zero_mul];exact cost_zero hr⟩
  | succ k ih =>
    obtain ⟨B,hB,hb⟩ := ih (w:=deltaW w) h.2
    obtain ⟨A,ha⟩ := cost_some hr hr' (poly_slow (h.val 0))
    refine ⟨max A B,hB.trans (le_max_right _ _),fun n => ?_⟩
    induction n with
    | zero => rw [pow_zero,mul_one];exact ha.le (le_max_left _ _)
    | succ n hn =>
      have hs := ((hb n).le (mul_le_mul_of_nonneg_right (le_max_right A B) (by positivity))).add hn
      rw [deltaW,sub_add_cancel] at hs
      exact hs.le (le_of_eq (by ring))
theorem mark_one : mark 1 := ⟨1,poly_one,fun _ => sub_self _⟩
end Marks
def measure (z : S) (w x : Row) : S := ∑' n, z^n*w n*x n

def fast (x : Row) := ∀ n : ℕ, (X:S)^n ∣ x n
theorem fast.sum {x : Row} (h : fast x) : Summable x := by
  apply sum_ord
  intro n
  exact (range (n+1)).finite_toSet.subset (fun i hi => mem_range.mpr (by
    by_contra! hn
    exact hi ((pow_dvd_pow _ hn).trans (h i))))
theorem fast_measure {z : S} (hz : X∣z) (w x : Row) :
    fast fun n => z^n*w n*x n :=
  fun n => dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hz n) _) _

theorem cost_all {r : ℝ} {x : Row} {u : ℕ → ℝ} (hr : 0 ≤ r)
    (h : ∀ n, cost r (x n) (u n)) (l : Finset ℕ) :
    cost r (∑ i ∈ l,x i) (∑ i ∈ l,u i) := by
  induction l using Finset.induction_on with
  | empty => rw [sum_empty,sum_empty];exact cost_zero hr
  | insert i l hi ih => rw [sum_insert hi,sum_insert hi];exact (h i).add ih

theorem cost_inf {r : ℝ} {x : Row} {u : ℕ → ℝ} (hr : 0 ≤ r)
    (h : ∀ n, cost r (x n) (u n)) (hu : Summable u) (hf : fast x) :
    cost r (∑' i,x i) (∑' i,u i) := by
  refine ⟨hr,fun j => ?_⟩
  rw [←hf.sum.sum_add_tsum_nat_add j]
  have hd : (X:S)^j ∣ ∑' n, x (n+j) :=
    dvd_sumInf j (fun n => (pow_dvd_pow _ (by omega : j ≤ n+j)).trans (hf _))
  refine le_trans (le_trans ?_ ((cost_all hr h (range j)).2 j))
    (hu.sum_le_tsum _ (fun n _ => (h n).nn))
  apply sum_le_sum
  intro i hi
  rw [amount,map_add,X_pow_dvd_iff.mp hd i (mem_range.mp hi),add_zero]
  exact le_rfl

theorem small_power {r : ℝ} (hr : 0 ≤ r) (hr' : r<1) {p c : S}
    (hc : poly c) (he : p^2=c*p-q0^3) :
    ∃ (D : ℝ) (u v : Row), 1 ≤ D ∧ ∀ n,
      cost r (u n) (D^n) ∧ cost r (v n) (D^n) ∧ p^n=u n+v n*p := by
  obtain ⟨A,ha⟩ := cost_some hr hr' (poly_slow hc)
  obtain ⟨B,hb⟩ := cost_some hr hr' (poly_slow (pq.pow 3))
  let D := max (1+A) B
  have hD : 1 ≤ D := (le_add_of_nonneg_right ha.nn).trans (le_max_left _ _)
  have hd : 0 ≤ D := by linarith
  have h (n : ℕ) : ∃ u v : S, cost r u (D^n) ∧ cost r v (D^n) ∧ p^n=u+v*p := by
    induction n with
    | zero =>
      rw [pow_zero,pow_zero]
      exact ⟨1,0,cost_one hr,(cost_zero hr).le zero_le_one,by ring⟩
    | succ n ih =>
      obtain ⟨u,v,hu,hv,e⟩ := ih
      refine ⟨-(v*q0^3),u+v*c,?_,?_,?_⟩
      · rw [pow_succ];exact (hv.mul (hb.le (le_max_right _ _))).neg
      · apply (hu.add (hv.mul ha)).le
        rw [pow_succ,←mul_one_add]
        exact mul_le_mul_of_nonneg_left (le_max_left _ _) (pow_nonneg hd _)
      · rw [pow_succ,e]
        linear_combination v*he
  choose u v h using h
  exact ⟨D,u,v,hD,h⟩

theorem slow_measure {r C D : ℝ} {m : ℕ} {w u : Row} {x : Grid} (hr : 0 ≤ r) (hr' : r<1)
    (hw : mark w) (hx : bounded r C x) (hu : ∀ n, cost r (u n) (D^n))
    (hm : m≠0) (hC : 1 ≤ C) (hD : 1 ≤ D) (hc : (r^2)^m*2*D*C<1)
    (a : ℕ) : slow r (measure (q0^m) w (fun n => u n*x n a)) := by
  obtain ⟨k,hk⟩ := hw
  obtain ⟨B,hB,hb⟩ := cost_height hr hr' hk
  have hp : 0 ≤ D := by linarith
  have hp' : 0 ≤ C := by linarith
  have hs := (summable_geometric_of_lt_one (by positivity) hc).mul_left (B*C^a)
  refine (cost_inf hr (u:=fun n => (B*C^a)*((r^2)^m*2*D*C)^n) (fun i => ?_) hs
    (fast_measure (xq.trans (dvd_pow_self _ hm)) _ _)).slow
  exact (((((cost_X hr 2).pow m).pow i).mul (hb i)).mul ((hu i).mul (hx i a))).le
    (le_of_eq (by simp only [mul_pow,pow_add];ring))

theorem base_measure {r C D : ℝ} {m : ℕ} {w u v : Row} {x : Grid} {p : S}
    (hr : 0 ≤ r) (hr' : r<1) (hw : mark w) (hx : bounded r C x)
    (hp : base r p) (hu : ∀ n, cost r (u n) (D^n) ∧ cost r (v n) (D^n) ∧ p^n=u n+v n*p)
    (hm : m≠0) (hC : 1 ≤ C) (hD : 1 ≤ D) (hc : (r^2)^m*2*D*C<1)
    (a : ℕ) : base r (measure (q0^m*p) w (fun n => x n a)) := by
  have h (u : Row) (hu : ∀ n, cost r (u n) (D^n)) :=
    base_slow (slow_measure hr hr' hw hx hu hm hC hD hc a)
  have e : measure (q0^m*p) w (fun n => x n a)=
      measure (q0^m) w (fun n => u n*x n a)+p*measure (q0^m) w (fun n => v n*x n a) := by
    have hf (t : Row) := (fast_measure (xq.trans (dvd_pow_self q0 hm)) w
      (fun n => t n*x n a)).sum
    rw [measure,measure,measure,mul_ts _ (hf v),←(hf u).tsum_add ((hf v).mul_left p)]
    refine tsum_congr (fun n => ?_)
    rw [mul_pow,(hu n).2.2]
    ring
  rw [e]
  exact (h u (fun i => (hu i).1)).add (hp.mul (h v (fun i => (hu i).2.1)))

def Root (z : S) := ∃ c : S, poly c ∧ 1-c*z+q0^3*z^2=0
theorem root_one : Root 1 := ⟨1+q0^3,poly_one.add (pq.pow _),by ring⟩
theorem root_alpha : Root alpha := ⟨theta,ptheta,alpha_eq⟩
theorem Root.ne {z : S} (h : Root z) : z≠0 := by
  rintro rfl
  obtain ⟨c,_,e⟩ := h
  simp at e
theorem batch_measure {r C : ℝ} {z : S} (hr : 0 < r) (hr' : r<1)
    (hz : base r z) (ht : Root z) (hC : 1 ≤ C) :
    ∃ m : ℕ, 0 < m ∧ ∀ (x : Grid), bounded r C x → ∀ (w : Row), mark w →
      ∀ a, base r (measure (q0^m*z) w (fun n => x n a)) := by
  obtain ⟨c,hc,e⟩ := ht
  have hp : (q0^3*z)^2=c*(q0^3*z)-q0^3 := by linear_combination q0^3*e
  obtain ⟨D,u,v,hD,h⟩ := small_power hr.le hr' hc hp
  have hs := (((tendsto_pow_atTop_nhds_zero_of_lt_one
    (show 0 ≤ r^2 by positivity) (by nlinarith)).mul_const 2).mul_const D).mul_const C
  rw [zero_mul,zero_mul,zero_mul] at hs
  obtain ⟨m,hm,hc⟩ := ((Filter.eventually_gt_atTop (0:ℕ)).and
    (hs.eventually (gt_mem_nhds zero_lt_one))).exists
  refine ⟨m+3,by omega,fun x hx w hw a => ?_⟩
  rw [pow_add,mul_assoc]
  exact base_measure hr.le hr' hw hx ((base_q.pow _).mul hz) h hm.ne' hC hD hc a

/- Transport marked evaluation identities from sufficiently small arguments
   back to the two characteristic roots. -/

def passes {s : ℝ} (P : Probe s) (z : S) (x y : Row) :=
  ∀ w, mark w → links P (measure z w x) (measure z w y)
def allPass {s : ℝ} (P : Probe s) (z : S) (x : Grid) :=
  ∀ a, passes P z (fun i => Y i a) (fun i => x i a)

theorem measure_sum {z : S} (hz : X ∣ z) (w : Row) (l : Finset ι) (x : ι → Row) :
    measure z w (fun n => ∑ i ∈ l,x i n)=∑ i ∈ l,measure z w (x i) := by
  simp only [measure,mul_sum]
  exact Summable.tsum_finsetSum (fun i _ => (fast_measure hz w (x i)).sum)
theorem measure_mul {z : S} (hz : X ∣ z) (w x : Row) (b : S) :
    measure z w (fun n => b*x n)=b*measure z w x := by
  rw [measure,measure,mul_ts _ (fast_measure hz w x).sum]
  exact tsum_congr fun n => by ring
theorem measure_mul_mark (z : S) (w x t : Row) :
    measure z w (fun n => t n*x n)=measure z (fun n => w n*t n) x :=
  tsum_congr fun n => by ring
theorem measure_add {z : S} (hz : X ∣ z) (w x y : Row) :
    measure z w (fun n => x n+y n)=measure z w x+measure z w y := by
  simp only [measure,mul_add]
  exact (fast_measure hz w x).sum.tsum_add (fast_measure hz w y).sum
theorem measure_sub {z : S} (hz : X ∣ z) (w x y : Row) :
    measure z w (fun n => x n-y n)=measure z w x-measure z w y := by
  simp only [measure,mul_sub]
  exact (fast_measure hz w x).sum.tsum_sub (fast_measure hz w y).sum
theorem measure_q {z : S} (hz : X ∣ z) (w x : Row) :
    measure z w (fun n => q0^(n+2)*x n)=q0^2*measure (q0*z) w x := by
  rw [measure,measure,mul_ts _ (fast_measure (dvd_mul_of_dvd_right hz q0) w x).sum]
  exact tsum_congr fun n => by rw [mul_pow,pow_add];ring

section Transport
variable {s : ℝ} {P : Probe s} {z : S} {x y x' y' : Row} {b : S}
theorem passes.add (h : passes P z x y) (k : passes P z x' y') (hz : X ∣ z) :
    passes P z (fun n => x n+x' n) (fun n => y n+y' n) := by
  intro w hw
  rw [measure_add hz,measure_add hz];exact (h _ hw).add (k _ hw)
theorem passes.sub (h : passes P z x y) (k : passes P z x' y') (hz : X ∣ z) :
    passes P z (fun n => x n-x' n) (fun n => y n-y' n) := by
  intro w hw
  rw [measure_sub hz,measure_sub hz];exact (h _ hw).sub (k _ hw)
theorem passes.mul (h : passes P z x y) (hz : X ∣ z) (hb : base s b) :
    passes P z (fun n => b*x n) (fun n => b*y n) := by
  intro w hw
  rw [measure_mul hz,measure_mul hz];exact (h _ hw).mul hb
theorem passes.weight (h : passes P z x y) {t : Row} (ht : mark t) :
    passes P z (fun n => t n*x n) (fun n => t n*y n) := by
  intro w hw
  rw [measure_mul_mark,measure_mul_mark];exact h _ (hw.mul ht)
theorem passes.zero : passes P z 0 0 := by
  intro w _
  rw [show measure z w 0=0 by simp [measure]];exact link0
theorem pass_sum {f g : ι → Row} (hz : X ∣ z) (l : Finset ι)
    (h : ∀ i ∈ l, passes P z (f i) (g i)) :
    passes P z (fun n => ∑ i ∈ l,f i n) (fun n => ∑ i ∈ l,g i n) := by
  intro w hw
  rw [measure_sum hz,measure_sum hz]
  exact link_sum l (fun i hi => h i hi _ hw)
end Transport

def stem {s : ℝ} (P : Probe s) (x : Grid) := ∀ i a, links P (Y i a) (x i a)
def starts {s : ℝ} (P : Probe s) (x : Grid) :=
  ∀ z, base s z → Root z → ∃ m : ℕ, 0 < m ∧ allPass P (q0^m*z) x

theorem measure_vec {z : S} (hz : X∣z) [Fintype ι] (w : Row) (u : ι → S)
    (v : ι → Grid) (a : ℕ) :
    measure z w (fun n => ∑ i, u i*v i n a)=∑ i, u i*measure z w (fun n => v i n a) := by
  rw [measure_sum hz w univ (fun i n => u i*v i n a)]
  exact sum_congr rfl (fun i _ => measure_mul hz w (fun n => v i n a) (u i))

theorem probe_exists {s : ℝ} (hs : 0 < s) (hs' : s<1) :
    ∃ (P : Probe s) (x : Grid), stem P x ∧ starts P x := by
  obtain ⟨L,C,v,hC,hv,he⟩ := decomp hs hs'
  obtain ⟨P,u,hu⟩ := get_probe s (basisY (L:=L))
  have hl (i : Cell L) : links P (basisY i) (u i) := hu i
  let x : Grid := fun n a => ∑ i, u i*v i n a
  refine ⟨P,x,?_,?_⟩
  · intro n a
    rw [he n a]
    exact link_sum univ (fun i _ => (hl i).right (base_slow (hv i n a).slow))
  intro z hz ht
  obtain ⟨m,hm,h⟩ := batch_measure hs hs' hz ht hC
  have hd := dvd_mul_of_dvd_left (xq.trans (dvd_pow_self _ hm.ne')) z
  refine ⟨m,hm,fun a w hw => ?_⟩
  rw [show (fun n => Y n a)=(fun n => ∑ i : Cell L, basisY i*v i n a) by
    funext n;exact he n a,measure_vec hd]
  unfold x
  rw [measure_vec hd]
  exact link_sum univ (fun i _ => (hl i).right (h _ (hv i) w hw a))

def look (z : S) (w x : Row) (g : ℕ) := measure z w (fun n => x (n+g))
def offset (z : S) (w x : Row) (g : ℕ) := z^g*look z w x g-measure z w x

theorem look_step {z : S} (hz : X∣z) (w x : Row) (g : ℕ) :
    look z w x g=w 0*x g+z*look z w x (g+1)+z*look z (deltaW w) x (g+1) := by
  let f : Row := fun n => x (n+(g+1))
  have h := (fast_measure hz w (fun n => x (n+g))).sum.sum_add_tsum_nat_add 1
  simp only [sum_range_one,pow_zero,one_mul,zero_add] at h
  rw [look,measure,←h,add_assoc]
  congr 1
  rw [look,look,measure,measure,mul_ts z (fast_measure hz w f).sum,
    mul_ts z (fast_measure hz (deltaW w) f).sum,←((fast_measure hz w f).sum.mul_left z).tsum_add
      ((fast_measure hz (deltaW w) f).sum.mul_left z)]
  refine tsum_congr (fun n => ?_)
  rw [show n+1+g=n+(g+1) by omega,pow_succ]
  unfold deltaW f;ring

theorem offset_step {z : S} (hz : X∣z) (w x : Row) (g : ℕ) :
    offset z w x (g+1)=offset z w x g-z^g*(w 0*x g+z*look z (deltaW w) x (g+1)) := by
  rw [offset,offset,look_step hz w x g,pow_succ];ring

section Move
variable {s : ℝ} {P : Probe s} {z : S} {x y w : Row} {k : ℕ}

def views (P : Probe s) (z : S) (w x y : Row) :=
  ∀ g, links P (look z w x g) (look z w y g)
def offsets (P : Probe s) (z : S) (w x y : Row) :=
  ∀ g, links P (offset z w x g) (offset z w y g)

theorem offsets_of_delta (hz : X∣z) (hb : base s z)
    (hx : ∀ n, links P (x n) (y n)) (hw : poly (w 0)) (hv : views P z (deltaW w) x y) :
    offsets P z w x y := by
  intro g
  induction g with
  | zero =>
    simp only [offset,pow_zero,one_mul,look,add_zero,sub_self];exact link0
  | succ g ih =>
    rw [offset_step hz,offset_step hz]
    exact ih.sub ((((hx g).mul (base_poly hw)).add ((hv _).mul hb)).mul (hb.pow g))

theorem offsets.views_of (h : offsets P z w x y) (hb : base s z) (hn : z≠0)
    (hv : links P (measure z w x) (measure z w y)) : views P z w x y := by
  intro g
  exact links.cancel (hb.pow g) (pow_ne_zero _ hn) ((h g).cancel_sub hv)
theorem views_zero (h : height 0 w) : views P z w x y := by
  intro g
  simp only [look,measure,show ∀ n,w n=0 from h,mul_zero,zero_mul,tsum_zero]
  exact link0
theorem pass_views (hz : X∣z) (hb : base s z) (hn : z≠0)
    (hx : ∀ n, links P (x n) (y n)) (h : passes P z x y) (hw : height k w) :
    views P z w x y := by
  induction k generalizing w with
  | zero => exact views_zero hw
  | succ k ih =>
    exact (offsets_of_delta hz hb hx (hw.val 0) (ih (w:=deltaW w) hw.2)).views_of hb hn
      (h w ⟨_,hw⟩)

theorem passes.shift (h : passes P z x y) (hz : X∣z) (hb : base s z) (hn : z≠0)
    (hx : ∀ n, links P (x n) (y n)) (g : ℕ) :
    passes P z (fun n => x (n+g)) (fun n => y (n+g)) := by
  intro w hw
  obtain ⟨k,hk⟩ := hw
  exact pass_views hz hb hn hx h hk g
end Move

theorem pcmb (N a : ℕ) : poly (comb N a) :=
  ((poly_one.sub (pq.pow _)).mul (poly_nat _)).sub ((pq.pow _).mul (poly_nat _))
theorem pwt (N g : ℕ) : poly (wtG N g) := by
  unfold wtG; split
  · exact pstep _
  · exact poly_zero
theorem pm (n : ℕ) : poly (q0^n) := pq.pow _
theorem pdif : poly (1-q0^2) := poly_one.sub (pm 2)
theorem pprod : poly (q0^2*(1-q0^2)) := (pm 2).mul pdif

section Eqns
variable {s : ℝ} {P : Probe s} {z : S} {x : Grid}
theorem stem.back (h : stem P x) (N a : ℕ) :
    links P (Layers.back Y N a) (Layers.back x N a) := by
  unfold Layers.back;split
  · exact link0
  · exact h _ _
theorem stem.err (h : stem P x) (N a : ℕ) : links P (Layers.err Y N a) (Layers.err x N a) := by
  have hf : links P (flux Y N) (flux x N) := link_sum (range 5)
    (fun g _ => (h _ _).mul (base_poly (pwt _ _)))
  have hm (g : ℕ) : links P (mix Y N a g) (mix x N a g) :=
    (((h _ _).mul (base_poly pdif)).add ((h _ _).mul (base_poly (pc₁ g)))).add
      ((h.back _ _).mul (base_poly (pc₂ g)))
  exact (((hf.mul (base_poly (pcmb _ _))).sub (link_sum (range 5)
    (fun g _ => (hm g).mul (base_poly (pwt _ _))))).add
      ((((h N a).mul (base_poly pdif)).sub ((h.back N a).mul (base_poly (pm 2)))).mul
        (base_poly pprod)))

theorem allPass.moved (h : allPass P z x) (hz : X∣z) (hb : base s z) (hn : z≠0)
    (hx : stem P x) (g a : ℕ) :
    passes P z (fun i => Y (i+g) a) (fun i => x (i+g) a) :=
  (h a).shift hz hb hn (fun i => hx i a) g

theorem allPass.err (h : allPass P z x) (hz : X∣z) (hb : base s z) (hn : z≠0)
    (hx : stem P x) (a : ℕ) :
    passes P z (fun i => Layers.err Y (i+2) a) (fun i => Layers.err x (i+2) a) := by
  have hv := h.moved hz hb hn hx
  have ht (g : ℕ) :
      passes P z (fun i => Layers.back Y (i+g) a) (fun i => Layers.back x (i+g) a) := by
    by_cases ha : a=0
    · simp only [Layers.back,ha,↓reduceIte];exact passes.zero
    · simp only [Layers.back,ite_eq_right ha];exact hv g _
  have hf : passes P z (fun i => flux Y (i+2)) (fun i => flux x (i+2)) := by
    simp only [flux_ge]
    exact pass_sum (f:=fun g i => step g*Y (i+g) 0) (g:=fun g i => step g*x (i+g) 0)
      hz (range 5) (fun g _ => (hv g 0).mul hz (base_poly (pstep _)))
  have hc : passes P z (fun i => comb (i+2) a*flux Y (i+2))
      (fun i => comb (i+2) a*flux x (i+2)) := by
    have e (i : ℕ) (u : S) : comb (i+2) a*u=
        (1-q0^2)*(↑((i+3).choose (a+1))*u)-q0^2*(↑((i+3).choose a)*u) := by
      rw [comb,sub_mul,mul_assoc,mul_assoc]
    simp only [e]
    exact ((hf.weight (mark_binom 3 (a+1))).mul hz (base_poly pdif)).sub
      ((hf.weight (mark_binom 3 a)).mul hz (base_poly (pm 2))) hz
  have hm (g : ℕ) :
      passes P z (fun i => wtG (i+2) g*mix Y (i+2) a g)
        (fun i => wtG (i+2) g*mix x (i+2) a g) := by
    have ht' (i : ℕ) : wtG (i+2) g=step g := ite_eq_left (by omega : 2 ≤ i+2+g)
    simp only [ht',mix,deps,show ∀ i, i+2+g-2=i+g from fun _ => by omega]
    exact ((((hv _ _).mul hz (base_poly pdif)).add
      ((hv _ _).mul hz (base_poly (pc₁ g))) hz).add
        ((ht _).mul hz (base_poly (pc₂ g))) hz).mul hz (base_poly (pstep g))
  have hl := pass_sum (f:=fun g i => wtG (i+2) g*mix Y (i+2) a g)
    (g:=fun g i => wtG (i+2) g*mix x (i+2) a g) hz (range 5) (fun g _ => hm g)
  exact (hc.sub hl hz).add ((((hv 2 a).mul hz (base_poly pdif)).sub
    ((ht 2).mul hz (base_poly (pm 2))) hz).mul hz (base_poly pprod)) hz

theorem stem.flux (h : stem P x) (N : ℕ) : links P (Layers.flux Y N) (Layers.flux x N) :=
  link_sum (range 5) (fun _g _ => (h _ _).mul (base_poly (pwt _ _)))

def freeSrc (x : Grid) (N : ℕ) : S := if N=0 then 0-q0^4*x 0 0 else 0
theorem stem.src (h : stem P x) (N : ℕ) : links P (source N) (freeSrc x N) := by
  unfold source freeSrc
  split
  · have he : W 0=Y 0 0 := by rw [edge_zero];simp [W,size]
    rw [he]
    exact (links.base P (base_poly ((pdif.mul (poly_one.add pq)).mul pq))).sub
      ((h _ _).mul (base_poly (pm _)))
  exact link0

theorem stem.balance (h : stem P x) (N a : ℕ) :
    Den*((1-q0^2)*x N a-q0^2*Layers.back x N a) =
      (if a=0 then Layers.flux x N else 0) +
      ((if a=0 then 1-q0^2 else 0)-(if a=1 then q0^2 else 0))*freeSrc x N +
      q0^N * Layers.err x N a := by
  have hl := (((h N a).mul (base_poly pdif)).sub
    ((h.back N a).mul (base_poly (pm 2)))).mul (base_poly pd)
  have e : links P (if a=0 then Layers.flux Y N else 0) (if a=0 then Layers.flux x N else 0) := by
    split
    · exact h.flux _
    · exact link0
  have p : poly ((if a=0 then 1-q0^2 else 0)-(if a=1 then q0^2 else 0)) := by
    apply poly.sub
    · split <;> first | exact pdif | exact poly_zero
    · split <;> first | exact pm _ | exact poly_zero
  rw [angular] at hl
  exact hl.eq ((e.add ((h.src _).mul (base_poly p))).add ((h.err _ _).mul (base_poly (pm _))))

def weightG (g : ℕ) := (if g=2 then E else 0)-step g
theorem pg (g : ℕ) : poly (weightG g) := by
  apply poly.sub _ (pstep g)
  split
  · exact pe
  · exact poly_zero
def spine (x : Grid) : Row := fun n => x n 0
def loadG (x : Grid) (a : ℕ) : Row := fun n => err x (n+2) a
def bulk (x : Grid) :=
  (∀ n, q0^(n+2)*loadG x 0 n = ∑ g ∈ range 5,weightG g*spine x (n+g)) ∧
  ∀ n a, E*x (n+2) (a+1)=Den*q0^2*x (n+2) a+q0^(n+2)*loadG x (a+1) n

theorem bulk_of (x : Grid) (h : ∀ n a,
    Den*((1-q0^2)*x (n+2) a-q0^2*back x (n+2) a)=
      (if a=0 then flux x (n+2) else 0)+q0^(n+2)*err x (n+2) a) :
    bulk x := by
  constructor
  · intro n
    have e := h n 0
    rw [flux_ge] at e
    simp only [Layers.back,↓reduceIte,mul_zero,sub_zero] at e
    simp only [weightG,spine,loadG,sub_mul,ite_mul,zero_mul,sum_sub_distrib,sum_ite_eq',
      mem_range,show 2<5 by decide,↓reduceIte,E]
    linear_combination -e
  · intro n a
    have e := h n (a+1)
    simp only [Layers.back,Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel,zero_add] at e
    unfold E loadG
    linear_combination e
theorem Y_bulk : bulk Y := by apply bulk_of;intro n a;simpa [source] using angular (n+2) a
theorem stem.bulk (h : stem P x) : Layers.bulk x := by
  apply bulk_of;intro n a;simpa [freeSrc] using h.balance (n+2) a
end Eqns

def symbolG (z : S) := ∑ g ∈ range 5, weightG g*z^(4-g)
theorem symbolG_eq (z : S) : symbolG z =
    -(1-(1+q0^3)*z+q0^3*z^2)*(1-theta*z+q0^3*z^2) := by
  norm_num [symbolG,sum_range_succ,weightG,step,E,Den,theta]
  ring
theorem symbolG_one : symbolG 1=0 := by rw [symbolG_eq];ring
theorem symbolG_alpha : symbolG alpha=0 := by rw [symbolG_eq,alpha_eq,mul_zero]
theorem symbolG_ne {z : S} (hz : X∣z) : symbolG z≠0 := by
  intro e
  rw [symbolG_eq] at e
  have h := congrArg constantCoeff e
  simp [X_dvd_iff.mp hz] at h

section Test
variable {s : ℝ} {P : Probe s} {z : S} {x : Grid} {w : Row}
theorem symbolG_base (hz : base s z) : base s (symbolG z) := by
  rw [symbolG_eq,neg_mul,←zero_sub]
  have h : base s (q0^3*z^2) := (base_poly (pm 3)).mul (hz.pow 2)
  exact (base_poly poly_zero).sub
    (((base_one.sub ((base_poly (poly_one.add (pm 3))).mul hz)).add h).mul
      ((base_one.sub ((base_poly ptheta).mul hz)).add h))

def folded (x : Grid) (z : S) (w : Row) :=
  ∑ g ∈ range 5, weightG g*z^(4-g)*offset z w (spine x) g

theorem bulk.row (h : bulk x) (hz : X∣z) (w : Row) :
    q0^2*measure (q0*z) w (loadG x 0)=∑ g ∈ range 5, weightG g*look z w (spine x) g := by
  rw [←measure_q hz,show (fun n => q0^(n+2)*loadG x 0 n)=
    (fun n => ∑ g ∈ range 5,weightG g*spine x (n+g)) from funext h.1,
    measure_sum hz w _ (fun g n => weightG g*spine x (n+g))]
  exact sum_congr rfl (fun g _ => measure_mul hz _ _ _)

theorem bulk.spine_sum (h : bulk x) (hz : X∣z) (w : Row) :
    symbolG z*measure z w (spine x)=z^4*(q0^2*measure (q0*z) w (loadG x 0))-folded x z w := by
  rw [h.row hz,symbolG,folded,sum_mul,mul_sum,←sum_sub_distrib]
  refine sum_congr rfl (fun g hg => ?_)
  have e : z^(4-g)*z^g=z^4 := by rw [←pow_add,Nat.sub_add_cancel (by have := mem_range.mp hg;omega)]
  unfold offset
  linear_combination weightG g*look z w (spine x) g*e

theorem bulk.up (h : bulk x) (hz : X∣z) (w : Row) (a : ℕ) :
    E*look z w (fun n => x n (a+1)) 2=Den*q0^2*look z w (fun n => x n a) 2+
      q0^2*measure (q0*z) w (loadG x (a+1)) := by
  rw [look,look,←measure_mul hz,←measure_mul hz,←measure_q hz,←measure_add hz]
  exact congrArg (measure z w) (funext (fun n => h.2 n a))

theorem stem.at_load (h : stem P x) (hb : base s z) (hn : z≠0)
    (ht : allPass P (q0*z) x) (a : ℕ) : passes P (q0*z) (loadG Y a) (loadG x a) :=
  ht.err (dvd_mul_of_dvd_left xq _) (base_q.mul hb) (mul_ne_zero q_ne hn) h a

theorem stem.on_spine (h : stem P x) (hz : X∣z) (hb : base s z) (hn : z≠0)
    (ht : allPass P (q0*z) x) (k : ℕ) (hw : height k w) :
    views P z w (spine Y) (spine x) := by
  induction k generalizing w with
  | zero => exact views_zero hw
  | succ k ih =>
    have ho := offsets_of_delta hz hb (fun i => show links P (spine Y i) (spine x i) from h i 0)
      (hw.val _) (ih (w:=deltaW w) hw.2)
    apply ho.views_of hb hn
    apply links.cancel (symbolG_base hb) (symbolG_ne hz)
    rw [Y_bulk.spine_sum hz,h.bulk.spine_sum hz]
    exact (((h.at_load hb hn ht 0 w ⟨_,hw⟩).mul (base_poly (pm _))).mul (hb.pow _)).sub
      (link_sum (range 5) (fun g _ => (ho g).mul ((base_poly (pg _)).mul (hb.pow _))))

theorem stem.descend (h : stem P x) (hz : X∣z) (hb : base s z) (hn : z≠0)
    (ht : allPass P (q0*z) x) : allPass P z x := by
  intro a
  induction a with
  | zero =>
    intro w hw
    obtain ⟨k,hk⟩ := hw
    exact h.on_spine hz hb hn ht _ hk 0
  | succ a ih =>
    have h₂ (w : Row) (hw : mark w) :
        links P (look z w (fun n => Y n (a+1)) 2) (look z w (fun n => x n (a+1)) 2) := by
      apply links.cancel (base_poly pe) en
      rw [Y_bulk.up hz,h.bulk.up hz]
      exact ((ih.shift hz hb hn (fun i => h i a) 2 _ hw).mul
        (base_poly (pd.mul (pm 2)))).add ((h.at_load hb hn ht _ w hw).mul (base_poly (pm 2)))
    suffices hv : ∀ (k : ℕ) (w : Row), height k w →
        views P z w (fun n => Y n (a+1)) (fun n => x n (a+1)) by
      rintro w ⟨k,hk⟩;exact hv _ _ hk 0
    intro k
    induction k with
    | zero => exact fun w hw => views_zero hw
    | succ k hk =>
      intro w hw
      have ho := offsets_of_delta hz hb (x:=fun i => Y i (a+1)) (y:=fun i => x i (a+1))
        (fun i => h i (a+1)) (hw.val _) (hk _ hw.2)
      apply ho.views_of hb hn
      have hv := ((h₂ w ⟨_,hw⟩).mul (hb.pow 2)).sub (ho 2)
      simpa only [offset,sub_sub_cancel] using hv

theorem stem.at_root (h : stem P x) (ht : starts P x) (hb : base s z) (hr : Root z) :
    passes P (q0*z) (loadG Y 0) (loadG x 0) := by
  obtain ⟨m,hm,he⟩ := ht z hb hr
  apply h.at_load hb hr.ne
  suffices hv : ∀ i : ℕ, allPass P (q0^(i+1)*z) x → allPass P (q0*z) x by
    obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    subst m;exact hv i he
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    intro hv
    apply ih
    apply h.descend (dvd_mul_of_dvd_left (xq.trans (dvd_pow_self _ (by omega))) _)
      ((base_q.pow _).mul hb) (mul_ne_zero (pow_ne_zero _ q_ne) hr.ne)
    rw [pow_succ',mul_assoc] at hv
    exact hv
end Test

/- The actual path series can be evaluated at both roots. Two boundary
   identities force the homogeneous image under the projection to vanish. -/

def cutSum (x : Grid) (z : S) (g : ℕ) :=
  ∑ i ∈ range g,z^i*spine x i
def fringe (x : Grid) (z : S) :=
  ∑ g ∈ range 5,weightG g*z^(4-g)*cutSum x z g
def rootTerm (x : Grid) (z : S) :=
  z^4*(q0^2*measure (q0*z) 1 (loadG x 0))+fringe x z

theorem fastY (z : S) (g : ℕ) : fast (fun n => z^n*spine Y (n+g)) :=
  fun n => dvd_mul_of_dvd_right ((pow_dvd_pow _ (by omega : n ≤ 3*(n+g))).trans
    (Y_div (n+g) 0)) _

theorem sum_load (z : S) :
    q0^2*measure (q0*z) 1 (loadG Y 0)=
      ∑ g ∈ range 5,weightG g*∑' n,z^n*spine Y (n+g) := by
  have e (g : ℕ) : weightG g*(∑' n,z^n*spine Y (n+g))=∑' n,weightG g*(z^n*spine Y (n+g)) :=
    mul_ts _ (fastY z g).sum
  simp_rw [e]
  rw [measure,mul_ts _ (fast_measure (dvd_mul_of_dvd_left xq z) 1 (loadG Y 0)).sum,
    ←Summable.tsum_finsetSum (f:=fun g n => weightG g*(z^n*spine Y (n+g)))
      (s:=range 5) (fun g _ => (fastY z g).sum.mul_left (weightG g))]
  refine tsum_congr (fun n => ?_)
  change q0^2*((q0*z)^n*1*loadG Y 0 n)=_
  rw [show q0^2*((q0*z)^n*1*loadG Y 0 n)=z^n*(q0^(n+2)*loadG Y 0 n) by
    rw [pow_add,mul_pow];ring,Y_bulk.1 n,mul_sum]
  exact sum_congr rfl (fun i _ => by ring)

theorem cutSum_id (z : S) (g : ℕ) :
    z^g*(∑' n, z^n*spine Y (n+g))+cutSum Y z g=∑' n,z^n*spine Y n := by
  rw [mul_ts _ (fastY z g).sum,cutSum,add_comm]
  have hs : Summable (fun n => z^n*spine Y n) := (fastY z 0).sum
  rw [←hs.sum_add_tsum_nat_add g]
  congr 1
  exact tsum_congr (fun n => by rw [pow_add];ring)

theorem rootTerm_zero {z : S} (hz : symbolG z=0) : rootTerm Y z=0 := by
  rw [rootTerm,sum_load,fringe,mul_sum,←sum_add_distrib]
  have e : (∑ g ∈ range 5,weightG g*z^(4-g)*(∑' n,z^n*spine Y n))=0 := by
    rw [←sum_mul,←symbolG,hz,zero_mul]
  rw [←e]
  apply sum_congr rfl
  intro g hg
  rw [←cutSum_id z g]
  have h : z^(4-g)*z^g=z^4 := by rw [←pow_add,Nat.sub_add_cancel (by have := mem_range.mp hg;omega)]
  rw [←h]
  ring

theorem stem.fringe {s : ℝ} {P : Probe s} {x : Grid} {z : S}
    (h : stem P x) (hb : base s z) : links P (Layers.fringe Y z) (Layers.fringe x z) := by
  have hc (g : ℕ) : links P (cutSum Y z g) (cutSum x z g) :=
    link_sum (range g) (fun i _ => (h i 0).mul (hb.pow _))
  exact link_sum (range 5) (fun g _ => (hc g).mul ((base_poly (pg g)).mul (hb.pow _)))

theorem stem.root {s : ℝ} {P : Probe s} {x : Grid} {z : S} (h : stem P x)
    (ht : starts P x) (hb : base s z) (hr : Root z) (he : symbolG z=0) : rootTerm x z=0 := by
  have hv : links P (rootTerm Y z) (rootTerm x z) :=
    (((h.at_root ht hb hr 1 mark_one).mul (base_poly (pm 2))).mul (hb.pow 4)).add (h.fringe hb)
  rw [rootTerm_zero he] at hv
  exact hv.eq link0

def balanced (x : Grid) := ∀ N a,
  Den*((1-q0^2)*x N a-q0^2*back x N a) =
    (if a=0 then flux x N else 0) +
    ((if a=0 then 1-q0^2 else 0)-(if a=1 then q0^2 else 0))*freeSrc x N +
    q0^N * err x N a
def rescale (c : S) (x : Grid) : Grid := fun i j => c*x i j
theorem scale_back (c : S) (x : Grid) (j i : ℕ) :
    back (rescale c x) j i=c*back x j i := by
  unfold Layers.back;split <;> simp [rescale]
theorem scale_flux (c : S) (x : Grid) (j : ℕ) :
    flux (rescale c x) j=c*flux x j := by
  simp only [flux,rescale,mul_left_comm (wtG j _) c,mul_sum]
theorem scale_err (c : S) (x : Grid) (j i : ℕ) :
    err (rescale c x) j i=c*err x j i := by
  have m (u v : S) : u*(c*v)=c*(u*v) := mul_left_comm _ _ _
  have hm (j i g : ℕ) : mix (rescale c x) j i g=c*mix x j i g := by
    simp only [mix,scale_back,rescale,m,mul_add]
  simp only [err,scale_flux,hm,scale_back,rescale,m,mul_sub,mul_sum,mul_add]

theorem scale_bal {c : S} (hc : c≠0) {x : Grid} (h : balanced (rescale c x)) : balanced x := by
  intro j i
  apply mul_left_cancel₀ hc
  have m (u v : S) : u*(c*v)=c*(u*v) := mul_left_comm _ _ _
  have he : freeSrc (rescale c x) j=c*freeSrc x j := by
    unfold freeSrc
    split <;> simp [rescale,m]
  simpa only [he,scale_err,scale_flux,scale_back,rescale,m,mul_sub,mul_add,mul_ite,mul_zero] using h j i

theorem scale_root {c : S} (hc : c≠0) {x : Grid} {z : S}
    (h : rootTerm (rescale c x) z=0) : rootTerm x z=0 := by
  have hd := dvd_mul_of_dvd_left xq z
  have he : measure (q0*z) 1 (loadG (rescale c x) 0)=c*measure (q0*z) 1 (loadG x 0) := by
    rw [←measure_mul hd]
    exact congrArg (measure _ _) (funext fun i => scale_err c x (i+2) 0)
  have m (u v : S) : u*(c*v)=c*(u*v) := mul_left_comm _ _ _
  apply mul_left_cancel₀ hc
  simpa only [rootTerm,he,fringe,cutSum,spine,rescale,m,mul_sum,mul_add,mul_zero] using h

theorem cc_q : constantCoeff q0=0 := X_dvd_iff.mp xq
theorem cc_den : constantCoeff Den=1 := by simp [Den,cc_q]
theorem cc_step (g : ℕ) (hg : g<5) : constantCoeff (step g)=if g=4 then 1 else 0 := by
  interval_cases g <;> norm_num [step,cc_q]
theorem cc_wt (N g : ℕ) (hg : g<5) :
    constantCoeff (wtG N g)=if g=4 then 1 else 0 := by
  unfold wtG
  split
  · exact cc_step _ hg
  · rw [map_zero,ite_eq_right (by omega)]
theorem cc_wt_sum (N : ℕ) (f : Row) :
    constantCoeff (∑ g ∈ range 5,wtG N g*f g)=constantCoeff (f 4) := by
  rw [map_sum,sum_eq_single_of_mem 4 (by simp)]
  · rw [map_mul,cc_wt _ _ (by decide),ite_eq_left rfl,one_mul]
  intro g hg h
  rw [map_mul,cc_wt _ _ (mem_range.mp hg),ite_eq_right h,zero_mul]
theorem cc_flux (x : Grid) (N : ℕ) : constantCoeff (flux x N)=constantCoeff (x (N+2) 0) := by
  rw [flux,cc_wt_sum N (fun g => x (deps N g) 0),deps,show N+4-2=N+2 by omega]
theorem cc_pos {x : Grid} (h : balanced x) {N : ℕ} (hn : 0<N) (a : ℕ) :
    constantCoeff (x N a)=if a=0 then constantCoeff (x (N+2) 0) else 0 := by
  have e := congrArg constantCoeff (h N a)
  by_cases ha : a=0 <;> simpa [cc_den,cc_q,zero_pow hn.ne',freeSrc,hn.ne',cc_flux,ha] using e

theorem cc_root {x : Grid} {z : S} (h : rootTerm x z=0) (hz : constantCoeff z^2=1) :
    constantCoeff (x 2 0)+constantCoeff z*constantCoeff (x 3 0)=0 := by
  have e := congrArg constantCoeff h
  have h' : constantCoeff z^3=constantCoeff z := by rw [pow_succ,hz,one_mul]
  norm_num [rootTerm,fringe,cutSum,spine,weightG,E,cc_den,cc_q,sum_range_succ,
    cc_step,step,hz,h'] at e
  linarith

theorem cc_vanish {x : Grid} (h : balanced x) (h₁ : rootTerm x 1=0)
    (h₂ : rootTerm x alpha=0) (N a : ℕ) : constantCoeff (x N a)=0 := by
  have h₃ := cc_root h₁ (by simp)
  have h₄ := cc_root h₂ (by rw [alpha_const];norm_num)
  rw [map_one,one_mul] at h₃
  rw [alpha_const,neg_one_mul] at h₄
  have hn (n : ℕ) (hk : 0<n) : constantCoeff (x n 0)=0 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hi : n ≤ 3
      · interval_cases n
        · have e := cc_pos h (by decide : 0<1) 0
          rw [ite_eq_left rfl] at e
          change constantCoeff (x 1 0)=constantCoeff (x 3 0) at e
          linarith
        · linarith
        · linarith
      · have e := cc_pos h (by omega : 0<n-2) 0
        rw [ite_eq_left rfl,Nat.sub_add_cancel (by omega)] at e
        exact e.symm.trans (ih (n-2) (by omega) (by omega))
  have hp (n i : ℕ) (hk : 0<n) : constantCoeff (x n i)=0 := by
    rw [cc_pos h hk,hn _ (by omega),ite_self]
  by_cases hN : N=0
  · subst N
    have he : constantCoeff (err x 0 a)=0 := by
      rw [err,map_add,map_sub,map_mul,cc_flux,hn _ (by omega),
        cc_wt_sum 0 (fun g => mix x 0 a g)]
      have hm : constantCoeff (mix x 0 a 4)=0 := by
        rw [mix,show deps 0 4=2 by rfl]
        unfold Layers.back
        split <;> simp [hp 2 _ (by decide)]
      simp [hm,cc_q]
    have hf := congrArg constantCoeff (h 0 a)
    have src0 : constantCoeff (freeSrc x 0)=0 := by simp [freeSrc,cc_q]
    simp only [map_add,map_mul,map_sub,cc_den,cc_q,map_pow,map_one,he,src0,mul_zero,add_zero] at hf
    by_cases ha : a=0 <;> simpa [cc_flux,hn 2 (by decide),ha] using hf
  · exact hp _ _ (by omega)

theorem vanish {x : Grid} (h : balanced x) (h₁ : rootTerm x 1=0)
    (h₂ : rootTerm x alpha=0) : x=0 := by
  have hv (k : ℕ) : ∀ i j, (X:S)^k ∣ x i j := by
    induction k with
    | zero => simp
    | succ k ih =>
      choose y hy using ih
      have hx : x=rescale (X^k) y := funext (fun i => funext (hy i))
      rw [hx] at h h₁ h₂ ⊢
      have ht : (X:S)^k ≠ 0 := pow_ne_zero _ X_ne_zero
      intro i j
      rw [pow_succ]
      exact mul_dvd_mul (dvd_refl _) (X_dvd_iff.mpr (cc_vanish (scale_bal ht h)
        (scale_root ht h₁) (scale_root ht h₂) i j))
  funext i j
  exact by_powers (fun k => by simpa using hv k i j)

theorem H_local (s : ℝ) (hs : 0<s) (hs' : s<1) : locAlong s (toQ disc) (toQ Hser) := by
  obtain ⟨P,x,h,ht⟩ := probe_exists hs hs'
  have he := vanish h.balance (h.root ht base_one root_one symbolG_one)
    (h.root ht base_alpha root_alpha symbolG_alpha)
  have hv : base s (V0 (0,0)) := by
    apply P.detect
    have e := h 0 0
    rw [links,he,Pi.zero_apply,Pi.zero_apply,map_zero,edge_zero] at e
    exact e
  apply base.loc
  have hp : 1+q0≠0 := by intro e;simpa [cc_q] using congrArg constantCoeff e
  apply (base_one.add base_q).cancel hp
  rw [q0,H_origin]
  exact ((base_one.add base_q).pow _).add ((base_poly (poly_X.pow 4)).mul hv)
theorem solved : ¬ IsPRecursive seqP := by
  exact via_square (Q_ne disc_ne) (by rw [←map_pow];exact Q_poly disc_sq) (to_along H_local)

end Layers
end
end Avoidance

namespace OMA.S_oeis_a053617

theorem main : ¬ IsPRecursive (fun n => (a n : ℚ)) := by
  exact Avoidance.Layers.solved

end OMA.S_oeis_a053617
