module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Combinatorics.PermutationAvoidance.Encoding

-- Reorganized for Lean 4.35.0. See NOTICE for sources and credits.

@[expose] public section

namespace Avoidance
open OMA.S_oeis_a053617 Finset
variable {n : ℕ}
open scoped Classical
open scoped PowerSeries.WithPiTopology
open PowerSeries
noncomputable section
abbrev S := PowerSeries ℤ
variable {z₀ : S} {ι κ : Type}

theorem ts_reidx {P : ι → Prop} {Q : κ → Prop}
    {f : ι → S} {g : κ → S} (i : ι → κ)
    (hi : ∀ a, P a → Q (i a)) (hinj : ∀ a b, P a → P b → i a = i b → a=b)
    (hs : ∀ b, Q b → ∃ a, P a ∧ i a=b)
    (he : ∀ a, P a → f a = g (i a)) :
    (∑' a, if P a then f a else 0) = ∑' b, if Q b then g b else 0 := by
  symm
  have hp {a : ι} (ha : (if P a then f a else 0) ≠ 0) : P a := by
    by_contra hx
    simp [hx] at ha
  apply tsum_eq_tsum_of_ne_zero_bij (fun a => i a.val)
  · intro a b e
    exact Subtype.ext (hinj _ _ (hp a.property) (hp b.property) e)
  · intro b h
    change (if Q b then g b else 0) ≠ 0 at h
    split_ifs at h with hb
    · obtain ⟨a,ha,rfl⟩ := hs b hb
      exact ⟨⟨a,by change (if P a then f a else 0) ≠ 0;rw [ite_eq_left ha,he _ ha];exact h⟩,rfl⟩
    · contradiction
  · intro a
    have ha := hp a.property
    rw [ite_eq_left ha,ite_eq_left (hi _ ha),he _ ha]

theorem fin_lists (N : ℕ) : Set.Finite {x : L | x.length ≤ N} := by
  let F (p : (i : Fin (N+1)) × Word i.val) := List.ofFn p.2
  apply (Set.finite_range F).subset
  intro x hx
  exact ⟨⟨⟨x.length,Nat.lt_succ_of_le hx⟩,x.get⟩,List.ofFn_get _⟩

theorem fin_pairs (N : ℕ) : Set.Finite {v : Pair | wt v ≤ N} := by
  apply ((fin_lists N).prod (fin_lists N)).subset
  rintro ⟨x,y⟩ h
  change x.length+y.length≤N at h
  exact ⟨show x.length≤N by omega,show y.length≤N by omega⟩

theorem sum_ord {F : ι → S} (h : ∀ n : ℕ, Set.Finite {i | ¬ (X:S)^(n+1) ∣ F i}) :
    Summable F := by
  rw [PowerSeries.WithPiTopology.summable_iff_summable_coeff]
  intro n
  refine summable_of_hasFiniteSupport ((h n).subset ?_)
  intro a ha he
  exact ha (X_pow_dvd_iff.mp he n (Nat.lt_succ_self _))

def GF (z : S) (P : Pair → Prop) :=
  ∑' v, if P v then z^(wt v) else 0

theorem sum_GF (hz : X ∣ z₀) (P : Pair → Prop) :
    Summable (fun v => if P v then z₀^(wt v) else 0) := by
  apply sum_ord
  intro n
  apply (fin_pairs n).subset
  intro v h
  by_contra hn
  apply h
  change ¬wt v ≤ n at hn
  split
  · exact (pow_dvd_pow_of_dvd hz _).trans (pow_dvd_pow _ (Nat.lt_of_not_ge hn))
  · exact dvd_zero _

theorem GF_split (hz : X ∣ z₀) (P Q : Pair → Prop) :
    GF z₀ P = GF z₀ (fun a => P a ∧ Q a) + GF z₀ (fun a => P a ∧ ¬ Q a) := by
  unfold GF
  rw [← (sum_GF hz _).tsum_add (sum_GF hz _)]
  apply tsum_congr
  intro v
  by_cases h : P v <;> by_cases h' : Q v <;> simp [h,h']



def WF (z : S) (h k : ℕ) := GF z (fun v => walk h k v.1 v.2)
def EF (z : S) (h k H K : ℕ) :=
  GF z (fun v => binary v ∧ dst h k H K v ∧ allowed h k v ∧ regular h k v.1 v.2)
def AF (z : S) (h k H K : ℕ) :=
  GF z (fun v => binary v ∧ dst h k H K v)
def BF (z : S) (h k H K : ℕ) :=
  GF z (fun v => binary v ∧ dst h k H K v ∧ ¬ allowed h k v)
def RF (z : S) (h k H K : ℕ) :=
  GF z (fun v => binary v ∧ revDst h k H K v)

theorem GF_eq {P Q : Pair → Prop} (e : ∀ a, P a ↔ Q a) :
    GF z₀ P = GF z₀ Q := by rw [show P=Q by exact funext (fun v => propext (e v))]

theorem reflection_eq (hz : X∣z₀) (h k H K : ℕ) :
    EF z₀ h k H K = AF z₀ h k H K - BF z₀ h k H K - RF z₀ h k H K := by
  let P (v : Pair) := binary v ∧ dst h k H K v ∧ allowed h k v
  let Q (v : Pair) := regular h k v.1 v.2
  have ha : AF z₀ h k H K = GF z₀ P + BF z₀ h k H K := by
    unfold AF
    rw [GF_split hz _ (allowed h k)]
    apply congrArg₂ (·+·)
    · apply GF_eq;intros;unfold P;tauto
    · apply GF_eq;intros;tauto
  have hb : EF z₀ h k H K = GF z₀ (fun v => P v ∧ Q v) := by
    apply GF_eq;intros;unfold P Q;tauto
  have hc (v : Pair) : P v ∧ ¬ Q v ↔ binary v ∧ dst h k H K v ∧ cross h k v.1 v.2 := by
    constructor
    · rintro ⟨⟨h₁,h₂,_⟩,h₃⟩
      exact ⟨h₁,h₂,(cross_iff (by have := h₂.2;omega)).mpr h₃⟩
    · rintro ⟨h₁,h₂,h₃⟩
      refine ⟨⟨h₁,h₂,?_⟩,(cross_iff (by have := h₂.2;omega)).mp h₃⟩
      obtain ⟨p,q,_,hq,hu,_⟩ := h₃
      exact Or.inl ((Nat.le_add_right _ _).trans (hu.le.trans (hq.count_le U)))
  have hd (v : Pair) (hr : revDst h k H K v) : cross h k v.1 v.2 := by
    obtain ⟨hu,hd⟩ := hr
    exact cross_le (by omega) (by omega)
  have he : GF z₀ (fun v => P v ∧ ¬ Q v) = RF z₀ h k H K := by
    rw [GF_eq hc]
    unfold RF GF
    apply ts_reidx (reflect h k)
    · rintro v ⟨hb,he,hc⟩
      obtain ⟨h₁,_,_,_,hh,_⟩ := reflect_spec (H:=H) (K:=K) hb hc
      exact ⟨h₁,hh.mp he⟩
    · rintro v w ⟨hv,_,hvc⟩ ⟨hw,_,hwc⟩ e
      have h₁ := (reflect_spec (H:=H) (K:=K) hv hvc).2.2.1
      have h₂ := (reflect_spec (H:=H) (K:=K) hw hwc).2.2.1
      rwa [e,h₂,eq_comm] at h₁
    · rintro v ⟨hv,he⟩
      obtain ⟨h₁,h₂,h₃,_,_,hh⟩ := reflect_spec (H:=H) (K:=K) hv (hd _ he)
      exact ⟨_,⟨h₁,hh.mp he,h₂⟩,h₃⟩
    · rintro v ⟨hv,_,hc⟩
      rw [(reflect_spec (H:=H) (K:=K) hv hc).2.2.2.1]
  rw [ha,add_sub_cancel_right,GF_split hz P Q,←hb,he,add_sub_cancel_right]


theorem has_reidx {P : ι → Prop} {Q : κ → Prop}
    {f : ι → S} {g : κ → S} (i : ι → κ)
    (hi : ∀ a, P a → Q (i a)) (hinj : ∀ a b, P a → P b → i a = i b → a=b)
    (hs : ∀ b, Q b → ∃ a, P a ∧ i a=b)
    (he : ∀ a, P a → f a = g (i a)) :
    HasSum (fun b => if Q b then g b else 0) z₀ ↔ HasSum (fun a => if P a then f a else 0) z₀ := by
  have hp {a : ι} (ha : (if P a then f a else 0) ≠ 0) : P a := by
    by_contra hx
    simp [hx] at ha
  apply hasSum_iff_hasSum_of_ne_zero_bij (fun a => i a.val)
  · intro a b e
    exact Subtype.ext (hinj _ _ (hp a.property) (hp b.property) e)
  · intro b h
    change (if Q b then g b else 0) ≠ 0 at h
    split_ifs at h with hb
    · obtain ⟨a,ha,rfl⟩ := hs b hb
      exact ⟨⟨a,by change (if P a then f a else 0) ≠ 0;rw [ite_eq_left ha,he _ ha];exact h⟩,rfl⟩
    · contradiction
  · intro a
    have ha := hp a.property
    rw [ite_eq_left ha,ite_eq_left (hi _ ha),he _ ha]


theorem mul_ts (a : S) {f : ι → S} (hf : Summable f) :
    a*(∑' i, f i) = ∑' i, a*f i := (hf.hasSum.mul_left a).tsum_eq.symm
theorem ts_mul (a : S) {f : ι → S} (hf : Summable f) :
    (∑' i, f i)*a = ∑' i, f i*a := (hf.hasSum.mul_right a).tsum_eq.symm

theorem box_sum {f : ι × κ → S} {g : ι → S} (hf : HasSum f z₀)
    (h : ∀ i, (∑' j, f (i,j)) = g i) : HasSum g z₀ := by
  apply hf.prod_fiberwise
  intro i
  rw [←h]
  exact (hf.summable.prod_factor _).hasSum

theorem cut_unique {x y : L} (hp : m p=0) (hq : m q=0) (he : cut p x=cut q y) :
    p=q ∧ x=y := by
  have ha : p <+: cut p x := List.prefix_append _ _
  have hb : q <+: cut p x := he.symm ▸ (List.prefix_append _ _ : q <+: cut q y)
  have hn : p.length=q.length := by
    by_contra h
    rcases List.append_eq_append_iff.mp he with ⟨l,rfl,hl⟩|⟨l,rfl,hl⟩ <;>
      cases l with
      | nil => simp at h
      | cons b l =>
        simp at hl
        simp only [m,List.count_append,List.count_cons] at hp hq
        have he : b = M := by exact hl.1.symm
        subst b
        simp at hp hq
  obtain ⟨h1,h2⟩ := List.append_inj he hn
  exact ⟨h1,(List.cons.inj h2).2⟩



abbrev Idx := ℕ × ℕ
def leg (h k : ℕ) (v : Idx) (a : Pair) :=
  binary a ∧ dst h k (v.1+1) (v.2+1) a ∧ allowed h k a ∧ regular h k a.1 a.2
def jump (v : Idx) (b : Pair) := walk (v.1+1) (v.2+1) b.1 b.2
def flight (h k : ℕ) (a : Idx × Pair × Pair) :=
  leg h k a.1 a.2.1 ∧ jump a.1 a.2.2
def land (a : Idx × Pair × Pair) : Pair :=
  (cut a.2.1.1 a.2.2.1,cut a.2.1.2 a.2.2.2)
def marked (h k : ℕ) (v : Pair) := walk h k v.1 v.2 ∧ ¬ m v.1=0

theorem land_marked (v) (hv : flight h k v) : marked h k (land v) := by
  rcases v with ⟨⟨a,b⟩,⟨p,q⟩,x,y⟩
  rcases hv with ⟨⟨⟨hp,hq⟩,⟨hU,hD⟩,ha,hr⟩,hw⟩
  exact ⟨(walk_cut hp hq hU hD).mpr ⟨by simp,by simp,ha,hr,hw⟩,
    by simp [land]⟩

theorem land_inj (v w) (hv : flight h k v) (hw : flight h k w) (he : land v=land w) :
    v=w := by
  rcases v with ⟨⟨a,b⟩,⟨p,q⟩,x,y⟩
  rcases w with ⟨⟨c,f⟩,⟨r,s⟩,z,t⟩
  obtain ⟨rfl,rfl⟩ := cut_unique hv.1.1.1 hw.1.1.1 (congrArg Prod.fst he)
  obtain ⟨rfl,rfl⟩ := cut_unique hv.1.1.2 hw.1.1.2 (congrArg Prod.snd he)
  have he₁ := hv.1.2.1
  have he₂ := hw.1.2.1
  simp only [dst] at he₁ he₂
  congr 2 <;> omega

theorem land_surj (v) (hv : marked h k v) : ∃ w, flight h k w ∧ land w = v := by
  rcases v with ⟨v,w⟩
  change walk h k v w ∧ ¬ m v=0 at hv
  have hm := hv.1.2.2.1
  obtain ⟨p,x,rfl,hp⟩ := split_first (a:=M) (x:=v) (Nat.pos_of_ne_zero hv.2)
  obtain ⟨q,y,rfl,hq⟩ := split_first (a:=M) (x:=w) (show 0 < m w by have := hv.2;omega)
  change m p=0 at hp
  change m q=0 at hq
  obtain ⟨hu,hd,_⟩ := hv.1.2.2.2.2.1 p q ((mark_cut hp hq).mpr (.inl ⟨rfl,rfl⟩))
  obtain ⟨a,ha⟩ : ∃ a, h+u p=a+1+u q := ⟨h+u p-u q-1,by omega⟩
  obtain ⟨b,hb⟩ : ∃ b, k+d q=b+1+d p := ⟨k+d q-d p-1,by omega⟩
  obtain ⟨_,_,he,hr,hw⟩ := (walk_cut hp hq ha hb).mp hv.1
  exact ⟨((a,b),(p,q),(x,y)),⟨⟨⟨hp,hq⟩,⟨ha,hb⟩,he,hr⟩,hw⟩,rfl⟩



theorem transfer_sum (hz : X∣z₀) (h k : ℕ) :
    HasSum (fun v : Idx => z₀^2 * EF z₀ h k (v.1+1) (v.2+1) *
      WF z₀ (v.1+1) (v.2+1)) (GF z₀ (marked h k)) := by
  have hs : HasSum (fun v => if marked h k v then z₀^(wt v) else 0)
      (GF z₀ (marked h k)) := (sum_GF hz _).hasSum
  have hb := (has_reidx (P:=flight h k) (Q:=marked h k) (f:=fun v => z₀^(wt (land v)))
    (g:=fun v => z₀^(wt v)) land land_marked land_inj land_surj (fun _ _ => rfl)).mp hs
  apply box_sum hb
  intro v
  let A (a : Pair) := if leg h k v a then z₀^(wt a) else 0
  let B (b : Pair) := if jump v b then z₀^(wt b) else 0
  change _ = z₀^2*(∑' a,A a)*(∑' b,B b)
  have hA : Summable A := sum_GF hz (leg h k v)
  have hB : Summable B := sum_GF hz (jump v)
  rw [(hb.summable.prod_factor v).tsum_prod,mul_ts _ hA,ts_mul _ (hA.mul_left _)]
  apply tsum_congr
  intro a
  rw [mul_ts _ hB]
  apply tsum_congr
  intro b
  have he : wt (land (v,a,b)) = 2+wt a+wt b := by simp [land,cut,wt];omega
  by_cases ha : leg h k v a <;> by_cases hb' : jump v b <;>
    simp [flight,A,B,ha,hb',he,pow_add]

theorem terminal (h k : ℕ) (v : Pair) :
    (walk h k v.1 v.2 ∧ m v.1=0) ↔
      (binary v ∧ dst h k 0 0 v ∧ allowed h k v ∧ regular h k v.1 v.2) := by
  rcases v with ⟨x,y⟩
  simp only [binary,dst,allowed,walk,zero_add]
  constructor
  · rintro ⟨⟨hu,hd,hm,hr,_⟩,he⟩
    exact ⟨⟨he,hm.symm.trans he⟩,⟨hu,hd⟩,Or.inl (by omega),hr⟩
  · rintro ⟨⟨hx,hy⟩,⟨hu,hd⟩,_,hr⟩
    have hole (p q) (h : mark x y p q) : False :=
      (show m p < m x from h.1.lt).not_ge (by omega)
    exact ⟨⟨hu,hd,hx.trans hy.symm,hr,fun _ _ ha => (hole _ _ ha).elim,
      fun _ _ _ _ ha => (hole _ _ ha).elim⟩,hx⟩

theorem transfer (hz : X∣z₀) (h k : ℕ) :
    WF z₀ h k = EF z₀ h k 0 0 +
    ∑' v : Idx, z₀^2 * EF z₀ h k (v.1+1) (v.2+1) * WF z₀ (v.1+1) (v.2+1) := by
  unfold WF
  rw [GF_split hz _ (fun v => m v.1=0),GF_eq (terminal h k)]
  exact congrArg (EF z₀ h k 0 0 + ·) (transfer_sum hz h k).tsum_eq.symm



abbrev WP := (n : ℕ) × Word n × Word n
def flat (b : WP) : Pair := (List.ofFn b.2.1,List.ofFn b.2.2)
def legal (b : WP) := valid b.2.1 b.2.2
theorem flat_inj : Function.Injective flat := by
  rintro ⟨n,w,z⟩ ⟨m,x,y⟩ e
  obtain ⟨hw,hz⟩ := Prod.mk.inj e
  have h : n=m := by simpa using congrArg List.length hw
  subst m
  have hw' := List.ofFn_injective hw
  have hz' := List.ofFn_injective hz
  simp only at hw' hz'
  subst x y
  rfl

theorem flat_surj (v : Pair) (hv : walk 0 0 v.1 v.2) : ∃ b, legal b ∧ flat b=v := by
  rcases v with ⟨x,y⟩
  have h : x.length=y.length := by
    rw [len x,len y]
    obtain ⟨hu,hd,hm,_⟩ := hv
    simp only [zero_add] at hu hd
    rw [hu,hd,hm]
  have e : ∃ w : Word x.length, List.ofFn w = y := by
    rw [h]
    exact ⟨_,List.ofFn_get y⟩
  obtain ⟨w,hw⟩ := e
  refine ⟨⟨x.length,x.get,w⟩, (valid_walk x.get w).mpr ?_, ?_⟩
  · rw [List.ofFn_get,hw]
    exact hv
  · simp [flat,hw]

theorem walk_sum (hz : X∣z₀) :
    HasSum (fun j => (OMA.S_oeis_a053617.a j:S) * (z₀^2)^j) (WF z₀ 0 0) := by
  let P (v : Pair) := walk 0 0 v.1 v.2
  have he := (has_reidx (P:=legal) (Q:=P) (z₀:=WF z₀ 0 0)
    (f:=fun b => (z₀^2)^b.1) (g:=fun v => z₀^(wt v)) flat
    (fun b h => (valid_walk _ _).mp h)
    (fun _ _ _ _ h => flat_inj h) flat_surj
    (fun b _ => by simp [flat,wt,← pow_mul,two_mul])).mp (sum_GF hz P).hasSum
  apply he.sigma
  intro j
  have hn := hasSum_fintype (fun v : Word j × Word j =>
    if legal ⟨j,v⟩ then (z₀^2)^j else 0)
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul] at hn
  rw [count_paths]
  exact hn


/- Formal generating series for constrained pairs of paths. -/


theorem GF_null {P : Pair → Prop} (hp : ∀ v, ¬ P v) : GF z₀ P = 0 := by
  simp [GF,hp]

theorem GF_sw (z : S) (P : Pair → Prop) :
    GF z (fun v => P v.swap) = GF z P := by
  unfold GF
  apply ts_reidx Prod.swap (fun _ h => h) (fun _ _ _ _ e => Prod.swap_injective e)
    (fun v h => ⟨v.swap,h,rfl⟩)
  simp [wt,add_comm]

def prepend (a : Hue) (v : Pair) : Pair := (a::v.1,v.2)

theorem GF_pre (hz : X∣z₀) (P : Pair → Prop) (a : Hue) :
    GF z₀ (fun v => P v ∧ v.1.head?=some a) = z₀*GF z₀ (fun v => P (prepend a v)) := by
  unfold GF
  rw [mul_ts _ (sum_GF hz _)]
  symm
  simp only [mul_ite,mul_zero]
  apply ts_reidx (prepend a)
  · exact fun v h => ⟨h,rfl⟩
  · rintro ⟨u,v⟩ ⟨p,q⟩ _ _ e
    simpa [prepend] using e
  · rintro ⟨x,y⟩ ⟨h,hx⟩
    cases x with
    | nil => cases hx
    | cons b l =>
      have e : b=a := Option.some.inj hx
      subst b
      exact ⟨(l,y),h,rfl⟩
  · intro v hv
    simp [wt,prepend,show v.1.length+1+v.2.length=1+(v.1.length+v.2.length) by omega,pow_add]

theorem GF_head (hz : X∣z₀) {P : Pair → Prop} (hp : ∀ v, P v → binary v) :
    GF z₀ P = GF z₀ (fun v => P v ∧ v.1=[]) +
    z₀*(GF z₀ (fun v => P (prepend U v)) + GF z₀ (fun v => P (prepend D v))) := by
  rw [mul_add,← GF_pre hz P U,← GF_pre hz P D, GF_split hz P (fun v => v.1=[])]
  congr 1
  rw [GF_split hz _ (fun v => v.1.head?=some U)]
  apply congrArg₂ (·+·)
  · apply GF_eq
    rintro ⟨x,y⟩
    cases x <;> simp
  · apply GF_eq
    rintro ⟨x,y⟩
    cases x with
    | nil => simp
    | cons b l =>
      by_cases hv : P (b::l,y)
      · have hb := (hp _ hv).1
        rcases hue_cases b with rfl|rfl|rfl <;> simp [hv,U,D,M,m] at hb ⊢
      · simp [hv]

theorem GF_second (hz : X∣z₀) {P : Pair → Prop} (hp : ∀ v, P v → binary v) :
    GF z₀ P = GF z₀ (fun v => P v ∧ v.2=[]) +
    z₀*(GF z₀ (fun v => P (v.1,U::v.2)) + GF z₀ (fun v => P (v.1,D::v.2))) := by
  have hh := GF_head hz (P:=fun v => P v.swap) (fun v hv => And.symm (hp _ hv))
  rw [← GF_sw z₀ P,← GF_sw z₀ (fun x => P x ∧ x.2=[]),
    ← GF_sw z₀ (fun x => P (x.1,U::x.2)),← GF_sw z₀ (fun x => P (x.1,D::x.2))]
  exact hh



def UF (z : S) (h k H K : ℕ) := GF z (fun v => (binary v ∧ dst h k H K v) ∧ v.1=[])

theorem AF_step (hz : X∣z₀) (h k H K : ℕ) :
    AF z₀ h k H K = UF z₀ h k H K + z₀*(AF z₀ (h+1) k H K + AF z₀ h k H (K+1)) := by
  unfold AF
  rw [GF_head hz (hp:=fun _ h => h.1)]
  unfold UF
  congr 2
  apply congrArg₂ (·+·) <;> apply GF_eq <;> rintro ⟨x,y⟩ <;>
    simp [prepend,binary,dst,u,d,m,U,D,M] <;> omega

theorem AF_swap (z : S) (h k H K : ℕ) : AF z h k H K = AF z H K h k := by
  unfold AF
  rw [← GF_sw z (fun v => binary v ∧ dst h k H K v)]
  apply GF_eq
  intro v
  simp only [binary,dst,Prod.fst_swap,Prod.snd_swap]
  tauto

theorem UF_zero (z : S) (ht : h < H ∨ K < k) : UF z h k H K = 0 := by
  apply GF_null
  rintro ⟨x,y⟩ ⟨⟨_,hu,hd⟩,he⟩
  change x=[] at he
  subst x
  simp [u,d] at hu hd
  omega

theorem AF_base_step (hz : X∣z₀) (h k : ℕ) :
    AF z₀ h (k+1) 0 0 = z₀*(AF z₀ (h+1) (k+1) 0 0 + AF z₀ h k 0 0) := by
  rw [AF_step hz h (k+1),UF_zero _ (.inr (by omega)),zero_add]
  congr 2
  apply GF_eq;intro v;simp [dst];omega

theorem AF_side_step (hz : X∣z₀) (h : ℕ) :
    AF z₀ (h+1) 0 0 0 = z₀*(AF z₀ h 0 0 0 + AF z₀ (h+1) 1 0 0) := by
  rw [AF_swap z₀ (h+1) 0, AF_step hz 0,UF_zero _ (.inl (by omega)),zero_add,
    AF_swap z₀ 1 0, AF_swap z₀ 0 0]
  congr 2
  apply GF_eq;intro v;simp [dst];omega



def prev (f : ℕ → S) : ℕ → S
  | 0 => 0
  | i+1 => f i

def δ (h k H K : ℕ) : S := if h=H ∧ k=K then 1 else 0

theorem UF_step (hz : X∣z₀) (h k H K : ℕ) :
    UF z₀ h k H K = δ h k H K + z₀ * (prev (fun i => UF z₀ i k H K) h +
      prev (fun j => UF z₀ h k H j) K) := by
  unfold UF
  rw [GF_second hz (hp:=fun _ h => h.1.1)]
  apply congrArg₂ (·+·)
  · unfold GF
    rw [tsum_eq_single ([],[])]
    · simp [wt,binary,dst,u,d,m,δ]
    · rintro ⟨x,y⟩ h
      split_ifs with hx
      · exact (h (Prod.ext hx.1.2 hx.2)).elim
      · rfl
  · apply congrArg
    apply congrArg₂ (·+·)
    · cases h with
      | zero =>
        rw [prev]
        apply GF_null
        rintro ⟨x,y⟩ ⟨⟨_,hu,_⟩,he⟩
        change x=[] at he;subst x
        simp [u] at hu
      | succ h =>
        rw [prev]
        apply GF_eq
        rintro ⟨x,y⟩
        simp [binary,dst,u,d,m,U,D,M]
        omega
    · cases K with
      | zero =>
        rw [prev]
        apply GF_null
        rintro ⟨x,y⟩ ⟨⟨_,_,hd⟩,he⟩
        change x=[] at he;subst x
        simp [d] at hd
      | succ K =>
        rw [prev]
        apply GF_eq
        rintro ⟨x,y⟩
        simp [binary,dst,u,d,m,U,D,M]
        omega

theorem BF_step (hz : X∣z₀) (h k H K : ℕ) :
    BF z₀ (h+1) (k+1) (H+1) (K+1) = UF z₀ h k H K + z₀ *
      (prev (fun i => BF z₀ (h+1) (k+1) (i+1) (K+1)) H +
       prev (fun j => BF z₀ (h+1) (j+1) (H+1) (K+1)) k) := by
  unfold BF
  rw [GF_head hz (hp:=fun _ h => h.1)]
  apply congrArg₂ (·+·)
  · apply GF_eq
    rintro ⟨x,y⟩
    simp [dst,allowed,d,u]
    by_cases hx : x=[]
    · subst x;simp;omega
    · simp [hx]
  · apply congrArg
    apply congrArg₂ (·+·)
    · cases H with
      | zero =>
        rw [prev]
        apply GF_null
        rintro ⟨x,y⟩ ⟨_,⟨hu,_⟩,hn⟩
        simp [prepend,u,allowed] at hu hn
        omega
      | succ H =>
        rw [prev]
        apply GF_eq
        rintro ⟨x,y⟩
        simp [prepend,binary,dst,allowed,u,d,m,U,D,M]
        omega
    · cases k with
      | zero =>
        rw [prev]
        apply GF_null
        rintro ⟨x,y⟩ ⟨_,_,hn⟩
        simp [prepend,d,allowed] at hn
      | succ k =>
        rw [prev]
        apply GF_eq
        rintro ⟨x,y⟩
        simp [prepend,binary,dst,allowed,u,d,m,U,D,M]
        omega



theorem AF_root_step (hz : X∣z₀) :
    AF z₀ 0 0 0 0 = 1+z₀*(AF z₀ 1 0 0 0 + AF z₀ 0 1 0 0) := by
  rw [AF_step hz,UF_step hz,AF_swap z₀ 0 0 0 1]
  simp [δ,prev]

theorem by_powers {a b : S} (h : ∀ n : ℕ, (X:S)^n ∣ a-b) : a=b := by
  apply sub_eq_zero.mp
  apply PowerSeries.ext
  intro n
  rw [X_pow_dvd_iff.mp (h (n+1)) n (Nat.lt_succ_self _),map_zero]

theorem gain {a b c d : S} (hz : X∣z₀) (ha : (X:S)^n ∣ a-c) (hb : (X:S)^n ∣ b-d) :
    (X:S)^(n+1) ∣ z₀*(a+b) - z₀*(c+d) := by
  rw [←mul_sub,show a+b-(c+d)=a-c+(b-d) by ring,pow_succ']
  exact mul_dvd_mul hz (dvd_add ha hb)

variable {t c₀ : S}
theorem AF_base (hz : X∣z₀) (ht : t=z₀*(1+t^2)) (hc : c₀=1+z₀*(c₀*t+c₀*t)) (h k : ℕ) :
    AF z₀ h k 0 0 = c₀*t^(h+k) := by
  apply by_powers
  intro n
  induction n generalizing h k with
  | zero => simp
  | succ n ih =>
    cases k with
    | succ k =>
      rw [AF_base_step hz]
      have e : c₀*t^(h+(k+1)) = z₀*(c₀*t^(h+1+(k+1)) + c₀*t^(h+k)) := by
        rw [show h+1+(k+1)=h+k+2 by omega,show h+(k+1)=h+k+1 by omega,pow_succ,pow_add t (h+k) 2]
        linear_combination c₀*t^(h+k) * ht
      rw [e]
      exact gain hz (ih _ _) (ih _ _)
    | zero =>
      cases h with
      | zero =>
        rw [AF_root_step hz]
        simpa [← hc] using (show (X:S)^(n+1) ∣
          (1+z₀*(AF z₀ 1 0 0 0 + AF z₀ 0 1 0 0)) - (1+z₀*(c₀*t+c₀*t)) from by
            rw [add_sub_add_left_eq_sub]
            exact gain hz (by simpa using ih 1 0) (by simpa using ih 0 1))
      | succ h =>
        rw [AF_side_step hz]
        have e : c₀*t^(h+1+0) = z₀*(c₀*t^(h+0)+c₀*t^(h+1+1)) := by
          rw [Nat.add_zero,Nat.add_zero,pow_succ t (h+1),pow_succ]
          linear_combination c₀*t^h * ht
        rw [e]
        exact gain hz (ih _ _) (ih _ _)



theorem RF_base (hz : X∣z₀) (ht : t=z₀*(1+t^2)) (hc : c₀=1+z₀*(c₀*t+c₀*t))
    (h k H K : ℕ) : RF z₀ h k H K = c₀*t^(h+k+H+K+2) := by
  rw [show h+k+H+K+2=h+H+(k+K+2) by omega,← AF_base hz ht hc]
  apply GF_eq
  intro v
  apply and_congr_right'
  unfold revDst dst
  omega

theorem BF_base (z₀ : S) (h k H K : ℕ) (hh : h=0 ∨ H=0) : BF z₀ h k H K = 0 := by
  apply GF_null
  intro v hv
  have := hv.2.1.1
  exact hv.2.2 (.inl (by omega))

theorem EF_boundary (hz : X∣z₀) (ht : t=z₀*(1+t^2)) (hc : c₀=1+z₀*(c₀*t+c₀*t))
    (h k H K : ℕ) (he : (h=0 ∧ k=0) ∨ (H=0 ∧ K=0)) :
    EF z₀ h k H K = c₀*(1-t^2)*t^(h+k+H+K) := by
  rw [reflection_eq hz,RF_base hz ht hc,BF_base _ _ _ _ _ (by tauto),sub_zero]
  rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [AF_swap,AF_base hz ht hc];simp only [zero_add];ring
  · rw [AF_base hz ht hc];simp only [Nat.add_zero];ring

def T : S := X
def Z : S := T*invOfUnit (1+T^2) 1
def G : S := (1+T^2)*invOfUnit (1-T^2) 1
theorem tdiv : X∣T := dvd_refl _
theorem zdiv : X∣Z := dvd_mul_of_dvd_left tdiv _
theorem Tg : T=Z*(1+T^2) := by
  unfold Z
  rw [mul_assoc,mul_comm (invOfUnit _ _),mul_invOfUnit (1+T^2) 1 (by simp [T]),mul_one]
theorem Gq : G*(1-T^2)=1+T^2 := by
  unfold G
  rw [mul_assoc,mul_comm (invOfUnit _ _),mul_invOfUnit (1-T^2) 1 (by simp [T]),mul_one]
theorem Gg : G=1+Z*(G*T+G*T) := by
  linear_combination (1-Z*T)*Gq + (G+1)*T*Tg

end
end Avoidance
