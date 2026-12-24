module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Geometry.RecordTriangles.RayData

@[expose] public section
/-! The compression of the initial enumeration. Adapted by the same author
from the Lean contribution to Left to Solve PR 311866. -/
namespace A372916Box

/- Kernel reduction on the primitive recursors. The definitions marked
noncomputable need no compiler support. The only closed calculations
below are checked by kernel conversion. -/
inductive K where
  | tip
  | fork (l : K) (v : ℕ) (r : K)

noncomputable def pushK (x : ℕ) (tree : K) : K :=
  K.rec (motive := fun _ => K) (.fork .tip x .tip)
    (fun l a r il ir => Bool.rec (Bool.rec (.fork l a r) (.fork il a r) (Nat.ble (Nat.succ x) a))
                          (.fork l a ir) (Nat.ble (Nat.succ a) x)) tree

noncomputable def mass (tree : K) : ℕ :=
  K.rec (motive := fun _ => ℕ) 0 (fun _ _ _ bl br => Nat.succ (Nat.add bl br)) tree

def cp (a b : ℕ) := Nat.add (Nat.mul (Nat.add a b) (Nat.add a b)) a

def symK (a b c : ℕ) :=
  cp (cp (Nat.add a (Nat.add b c)) (Nat.add (Nat.mul a b) (Nat.mul (Nat.add a b) c)))
    (Nat.mul a (Nat.mul b c))

-- The added term is a multiple of 1000003, preserving that residue.
def scramble (t : ℕ) : ℕ :=
  Nat.add t (Nat.mul (Nat.mul (Nat.mod t 1000003) 1000003)
    1000000000000000000000000000000000000000000000000000000000000)

def tag (a b c : ℕ) := scramble (symK a b c)

noncomputable def recordK (p q x y : ℕ) (s : K) : K :=
  let a := Nat.add (Nat.mul p p) (Nat.mul q q)
  let b := Nat.add (Nat.mul x x) (Nat.mul y y)
  let t := Nat.sub p x
  let z := Nat.add (Nat.sub q y) (Nat.sub y q)
  let c := Nat.add (Nat.mul t t) (Nat.mul z z)
  pushK (tag a b c) s

noncomputable def visit (p q u v a b : ℕ) (t : K) (g : ℕ) : K :=
  Nat.rec (motive := fun _ => K) t (fun i r =>
    let y := Nat.add b (Nat.mul i v)
    Bool.rec r (recordK p q (Nat.add a (Nat.mul i u)) y r) (Nat.ble y p)) g

noncomputable def block (n p q : ℕ) (s : K) : K :=
  let g := Nat.gcd p q
  let u := Nat.div p g
  let v := Nat.div q g
  let d := Nat.div (Nat.add n n) g
  let a := ((-((d : ℤ) * Nat.gcdB u v)) % (u : ℤ)).toNat
  let b := Nat.div (Nat.add (Nat.mul v a) d) u
  Bool.rec s (visit p q u v a b s g) (Nat.beq (Nat.mod (Nat.add n n) g) 0)

noncomputable def row (n p : ℕ) (s : K) : K :=
  Nat.rec (motive := fun _ => K) s
    (fun q t => block n p q t) p.succ

noncomputable def generateK (n : ℕ) : K :=
  Nat.rec (motive := fun _ => K) K.tip
    (fun i t => row n i.succ t) n

noncomputable def cnt (n : ℕ) := mass (generateK n)

/- A search tree whose membership semantics is a finite set. -/
def keys : K → Finset ℕ
  | .tip => ∅
  | .fork l a r => insert a (keys l ∪ keys r)

def ordered : K → Prop
  | .tip => True
  | .fork l a r => ordered l ∧ ordered r ∧
      (∀ b ∈ keys l, b < a) ∧ (∀ b ∈ keys r, a < b)

lemma mass_eq {t : K} (h : ordered t) : mass t = (keys t).card := by
  induction t with
  | tip => simp [mass, keys]
  | fork l a r il ir =>
    obtain ⟨hl, hr, h₁, h₂⟩ := h
    have ha : a ∉ keys l ∪ keys r := by
      simp only [Finset.mem_union]
      rintro (ha|ha)
      · exact lt_irrefl a (h₁ a ha)
      · exact lt_irrefl a (h₂ a ha)
    have hd : Disjoint (keys l) (keys r) := by
      apply Finset.disjoint_left.mpr
      exact fun b hbl hbr => (h₁ b hbl).asymm (h₂ b hbr)
    change mass l + mass r + 1 = (insert a (keys l ∪ keys r)).card
    rw [il hl, ir hr, Finset.card_insert_of_notMem ha, Finset.card_union_of_disjoint hd]

lemma push_ok (x : ℕ) (t : K) (h : ordered t) :
    ordered (pushK x t) ∧ keys (pushK x t) = insert x (keys t) := by
  induction t with
  | tip =>
    change ordered (.fork .tip x .tip) ∧ keys (.fork .tip x .tip) = _
    simp [ordered, keys]
  | fork l a r il ir =>
    obtain ⟨hl, hr, h₁, h₂⟩ := h
    have hu : pushK x (.fork l a r) =
        Bool.rec (motive := fun _ => K)
          (Bool.rec (motive := fun _ => K) (.fork l a r) (.fork (pushK x l) a r)
            (Nat.ble x.succ a)) (.fork l a (pushK x r)) (Nat.ble a.succ x) := rfl
    rw [hu]
    rcases lt_trichotomy a x with hax | hax | hax
    · have he : Nat.ble a.succ x = true := Nat.ble_eq.mpr hax
      rw [he]
      obtain ⟨hv,hk⟩ := ir hr
      change ordered (.fork l a (pushK x r)) ∧ keys (.fork l a (pushK x r)) = _
      simp only [ordered, keys, hv, hl, hk, true_and]
      refine ⟨⟨h₁, ?_⟩, ?_⟩
      · simp only [Finset.mem_insert]
        rintro b (rfl|hb)
        · exact hax
        · exact h₂ b hb
      ext b
      simp only [Finset.mem_insert, Finset.mem_union]
      tauto
    · subst x
      have he : Nat.ble a.succ a = false := by simp [Bool.eq_false_iff, Nat.ble_eq]
      rw [he]
      change ordered (.fork l a r) ∧ keys (.fork l a r) = _
      exact ⟨⟨hl,hr,h₁,h₂⟩, by simp [keys]⟩
    · have he : Nat.ble a.succ x = false := by simp [Bool.eq_false_iff, Nat.ble_eq]; omega
      have hf : Nat.ble x.succ a = true := Nat.ble_eq.mpr hax
      rw [he,hf]
      obtain ⟨hv,hk⟩ := il hl
      change ordered (.fork (pushK x l) a r) ∧ keys (.fork (pushK x l) a r) = _
      simp only [ordered, keys, hv, hr, hk, true_and]
      refine ⟨⟨?_,h₂⟩, ?_⟩
      · simp only [Finset.mem_insert]
        rintro b (rfl|hb)
        · exact hax
        · exact h₁ b hb
      ext b
      simp only [Finset.mem_insert, Finset.mem_union]
      tauto

/- This key stores all three elementary symmetric functions. The final
residue term changes the search order only, with no identification. -/
lemma cp_lt {a b c d : ℕ} (h : a+b < c+d) : cp a b < cp c d := by
  have hh : (a+b+1)*(a+b+1) ≤ (c+d)*(c+d) := Nat.mul_self_le_mul_self h
  change (a+b)*(a+b)+a < (c+d)*(c+d)+c
  nlinarith

lemma cp_inj {a b c d : ℕ} (he : cp a b = cp c d) : a = c ∧ b = d := by
  have h : a+b = c+d := le_antisymm
    (le_of_not_gt fun h => (cp_lt h).ne he.symm)
    (le_of_not_gt fun h => (cp_lt h).ne he)
  change (a+b)*(a+b)+a = (c+d)*(c+d)+c at he
  rw [h] at he
  omega

lemma scramble_inj : Function.Injective scramble := by
  let M : ℕ := 1000000000000000000000000000000000000000000000000000000000000
  have hu (a : ℕ) : scramble a % 1000003 = a % 1000003 := by
    change (a + a % 1000003 * 1000003 * M) % 1000003 = a % 1000003
    rw [mul_right_comm, Nat.add_mul_mod_self_right]
  intro a b h
  have eq := (hu a).symm.trans ((congrArg (· % 1000003) h).trans (hu b))
  change a + a % 1000003 * 1000003 * M = b + b % 1000003 * 1000003 * M at h
  rw [eq] at h
  exact Nat.add_right_cancel h

lemma tag_eq {a b c d e f : ℕ} :
    tag a b c = tag d e f ↔
    a+b+c = d+e+f ∧ a*b+(a+b)*c = d*e+(d+e)*f ∧ a*(b*c) = d*(e*f) := by
  unfold tag symK
  rw [scramble_inj.eq_iff, add_assoc, add_assoc d e f]
  constructor
  · intro h
    obtain ⟨h₁,h₂⟩ := cp_inj h
    exact ⟨(cp_inj h₁).1, (cp_inj h₁).2, h₂⟩
  · rintro ⟨h₁,h₂,h₃⟩
    change cp (cp (a+(b+c)) (a*b+(a+b)*c)) (a*(b*c)) =
      cp (cp (d+(e+f)) (d*e+(d+e)*f)) (d*(e*f))
    rw [h₁,h₂,h₃]

lemma tag_swap (a b c : ℕ) : tag a b c = tag b a c := by
  rw [tag_eq]
  constructor
  · ring
  constructor <;> ring

lemma tag_last (a b c : ℕ) : tag a b c = tag a c b := by
  rw [tag_eq]
  constructor
  · ring
  constructor <;> ring

lemma tag_tail {a b c e f : ℕ} (h : tag a b c = tag a e f) :
    [a,b,c].Perm [a,e,f] := by
  obtain ⟨s,t,_⟩ := tag_eq.mp h
  have hbc : b+c = e+f := by omega
  have hp : b*c = e*f := by
    have te : a*(b+c)+b*c = a*(e+f)+e*f := by linear_combination t
    rw [hbc] at te
    exact Nat.add_left_cancel te
  have root : ((b : ℤ)-e)*(b-f) = 0 := by
    have hbc' : (b : ℤ)+c = e+(f : ℤ) := by exact_mod_cast hbc
    have hp' : (b : ℤ)*c = e*(f : ℤ) := by exact_mod_cast hp
    linear_combination b * hbc' - hp'
  rcases mul_eq_zero.mp root with he|hf
  · have : b = e := by omega
    have : c = f := by omega
    subst e f
    exact List.Perm.refl _
  · have : b = f := by omega
    have : c = e := by omega
    subst f e
    exact List.Perm.cons a (List.Perm.swap _ _ _)

lemma tag_perm {a b c d e f : ℕ} (h : tag a b c = tag d e f) :
    [a,b,c].Perm [d,e,f] := by
  obtain ⟨s,t,u⟩ := tag_eq.mp h
  have s' : (a : ℤ)+b+c = (d : ℤ)+e+f := by exact_mod_cast s
  have t' : (a : ℤ)*b+(a+b)*c = (d : ℤ)*e+(d+e)*f := by exact_mod_cast t
  have u' : (a : ℤ)*(b*c) = (d : ℤ)*(e*f) := by exact_mod_cast u
  have root : ((a : ℤ)-d)*(a-e)*(a-f) = 0 := by
    linear_combination (a:ℤ)^2 * s' - (a:ℤ) * t' + u'
  simp only [mul_eq_zero, sub_eq_zero, Nat.cast_inj] at root
  rcases root with (rfl|rfl)|rfl
  · exact tag_tail h
  · rw [tag_swap d] at h
    exact (tag_tail h).trans (List.Perm.swap _ _ _)
  · rw [tag_last d, tag_swap d] at h
    exact ((tag_tail h).trans (List.Perm.swap _ _ _)).trans
      (List.Perm.cons _ (List.Perm.swap _ _ _))

def triple (a b c : ℕ) := [a,b,c].insertionSort (· ≤ ·)

def label : List ℕ → ℕ
  | [a,b,c] => tag a b c
  | _ => 0

lemma label_triple (a b c : ℕ) : label (triple a b c) = tag a b c := by
  by_cases h₁ : a ≤ b <;> by_cases h₂ : a ≤ c <;> by_cases h₃ : b ≤ c <;>
    simp [triple, h₁, h₂, h₃, label]
  all_goals rw [tag_eq]; refine ⟨?_,?_,?_⟩ <;> ring

lemma triple_eq {a b c d e f : ℕ} (h : tag a b c = tag d e f) :
    triple a b c = triple d e f := by
  apply List.Perm.eq_of_pairwise' (r := (· ≤ ·))
    (List.pairwise_insertionSort _ _) (List.pairwise_insertionSort _ _)
  exact (List.perm_insertionSort _ _).trans
    ((tag_perm h).trans (List.perm_insertionSort _ _).symm)

def sig (p q x y : ℕ) :=
  tag (p^2+q^2) (x^2+y^2) ((p.dist x)^2+(q.dist y)^2)

-- The next three lemmas reproduce the determinant parametrization of
-- @para1lel, with the last statement expressed in terms of raw.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/297652
lemma line_iff (u v d x y : ℕ) (hu : 0 < u) (hcop : Nat.Coprime u v) :
    let a := ((-((d : ℤ) * Nat.gcdB u v)) % (u : ℤ)).toNat
    let b := (v*a+d) / u
    u*y = v*x+d ↔ ∃ k : ℕ, x = a + k*u ∧ y = b + k*v := by
  intro a b
  have hpos : 0 < (u : ℤ) := by exact_mod_cast hu
  have bez := Nat.gcd_eq_gcd_ab u v
  rw [hcop.gcd_eq_one, Nat.cast_one] at bez
  let z := -((d : ℤ) * Nat.gcdB u v)
  have ha : (a : ℤ) = z % u := Int.toNat_of_nonneg (Int.emod_nonneg z hpos.ne')
  have hb : u*b = v*a+d := by
    apply Nat.mul_div_cancel'
    rw [← Int.natCast_dvd_natCast]
    push_cast
    refine ⟨(d : ℤ) * Nat.gcdA u v - (v : ℤ) * (z / u), ?_⟩
    have hq := Int.emod_add_mul_ediv z u
    rw [← ha] at hq
    change (a : ℤ) + (u : ℤ) * (z / u) = -(↑d * Nat.gcdB u v) at hq
    linear_combination (v : ℤ) * hq + (d : ℤ) * bez
  constructor
  · intro he
    have hmod : x % u = a := by
      apply Int.natCast_inj.mp
      rw [ha, Int.natCast_emod, Int.emod_eq_emod_iff_emod_sub_eq_zero,
        ← Int.dvd_iff_emod_eq_zero]
      refine ⟨(x : ℤ) * Nat.gcdA u v + (y : ℤ) * Nat.gcdB u v, ?_⟩
      have hh : (u : ℤ)*y = v*x+d := by exact_mod_cast he
      unfold z
      linear_combination (x : ℤ) * bez - (Nat.gcdB u v) * hh
    have hx : x = a + x/u*u := by rw [← hmod, mul_comm (x/u), Nat.mod_add_div]
    refine ⟨x/u,hx, Nat.mul_left_cancel hu ?_⟩
    rw [he, mul_add, hb]
    calc
      _ = v * (a + x/u*u) + d := congrArg (fun t => v*t+d) hx
      _ = _ := by ring
  rintro ⟨k,rfl,rfl⟩
  rw [mul_add, hb]
  ring

/-- The full determinant equation implies divisibility by the gcd and
conversely is recovered from the primitive equation. Maximal-coordinate
control bounds the ray length, even along a horizontal edge. -/
lemma ray_iff (p q x y n : ℕ) (hp : 0 < p) :
    let g := Nat.gcd p q
    let u := p/g
    let v := q/g
    let d := 2*n/g
    let a := ((-((d : ℤ) * Nat.gcdB u v)) % (u : ℤ)).toNat
    let b := (v*a+d)/u
    (x ≤ n ∧ y ≤ n ∧ p*y = q*x + 2*n) ↔
    ∃ k : ℕ, k ≤ n / max u v ∧ g ∣ 2*n ∧ x ≤ n ∧ y ≤ n ∧ x = a + k*u ∧ y = b + k*v := by
  intro g u v d a b
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hp
  have hpu : g*u = p := Nat.mul_div_cancel' (Nat.gcd_dvd_left p q)
  have hqv : g*v = q := Nat.mul_div_cancel' (Nat.gcd_dvd_right p q)
  have hu : 0 < u := Nat.pos_of_ne_zero fun he => by rw [he,mul_zero] at hpu; omega
  have hc : Nat.Coprime u v := Nat.coprime_div_gcd_div_gcd hg
  have he (hd : g ∣ 2*n) : p*y = q*x + 2*n ↔ u*y = v*x + d := by
    have hd' : g*d = 2*n := Nat.mul_div_cancel' hd
    have heq : g * (u*y) = g * (v*x+d) ↔ u*y = v*x+d :=
      ⟨Nat.mul_left_cancel hg, congrArg _⟩
    rw [mul_add, ← mul_assoc, ← mul_assoc g v, hpu, hqv, hd'] at heq
    exact heq
  constructor
  · rintro ⟨hx,hy,heq⟩
    have hd : g ∣ 2*n := (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left
      (show g ∣ q from Nat.gcd_dvd_right p q) x)).mpr (heq ▸ dvd_mul_of_dvd_left
        (show g ∣ p from Nat.gcd_dvd_left p q) y)
    obtain ⟨k,h₁,h₂⟩ := (line_iff u v d x y hu hc).mp ((he hd).mp heq)
    refine ⟨k,?_,hd,hx,hy,h₁,h₂⟩
    apply (Nat.le_div_iff_mul_le (hu.trans_le (le_max_left u v))).mpr
    rcases le_total u v with h | h
    · rw [max_eq_right h]
      exact (Nat.le_add_left _ _).trans (h₂ ▸ hy : b + k*v ≤ n)
    rw [max_eq_left h]
    exact (Nat.le_add_left _ _).trans (h₁ ▸ hx : a + k*u ≤ n)
  rintro ⟨k,_,hd,hx,hy,h₁,h₂⟩
  exact ⟨hx,hy,(he hd).mpr ((line_iff u v d x y hu hc).mpr ⟨k,h₁,h₂⟩)⟩

lemma mem_raw {n : ℕ} (l : List ℕ) : l ∈ (raw n).toFinset ↔
    ∃ p q x y : ℕ, 0 < p ∧ p ≤ n ∧ q ≤ n ∧ x ≤ n ∧ y ≤ n ∧ p*y = q*x + 2*n ∧
    l = [p^2+q^2,x^2+y^2,(p.dist x)^2+(q.dist y)^2].insertionSort (· ≤ ·) := by
  simp only [raw, List.mem_toFinset, List.mem_flatMap, List.mem_range,
    List.mem_filterMap, ite_eq_iff, Option.some.injEq, reduceCtorEq,
    and_false, or_false, Nat.lt_succ_iff]
  constructor
  · rintro ⟨i,hi,q,hq,k,hk,⟨hd,hx,hy⟩,hl⟩
    refine ⟨i+1,q,_,_,Nat.succ_pos _,hi,hq,hx,hy,?_,hl.symm⟩
    exact ((ray_iff _ _ _ _ _ (Nat.succ_pos i)).mpr ⟨k,hk,hd,hx,hy,rfl,rfl⟩).2.2
  rintro ⟨_ | i,q,x,y,hp,hi,hq,hx,hy,he,hl⟩
  · omega
  obtain ⟨k,hk,hd,_,_,h₁,h₂⟩ := (ray_iff _ _ _ _ _ hp).mp ⟨hx,hy,he⟩
  subst x y
  exact ⟨i,hi,q,hq,k,hk,⟨hd,hx,hy⟩,hl.symm⟩

/- Maximal horizontal coordinate. For positive determinant we can
reflect across the diagonal and interchange the two rays. If x ≥ p
we pivot at the second endpoint, which makes the inequality strict. -/
def covered (n z : ℕ) : Prop :=
  ∃ p : ℕ, 0 < p ∧ p ≤ n ∧ ∃ q : ℕ, q ≤ p ∧ ∃ x y : ℕ,
    x < p ∧ y ≤ p ∧ p*y = q*x + 2*n ∧ z = sig p q x y

lemma pivot_sig {p q x y : ℕ} (hp : p ≤ x) (hq : q ≤ y) :
    sig p q x y = sig x y (x-p) (y-q) := by
  have ha : p.dist x = x-p := by unfold Nat.dist; omega
  have hb : q.dist y = y-q := by unfold Nat.dist; omega
  have hc : x.dist (x-p) = p := by unfold Nat.dist; omega
  have hd : y.dist (y-q) = q := by unfold Nat.dist; omega
  unfold sig
  rw [ha, hb, hc, hd, tag_swap, tag_last (x^2+y^2)]

lemma forward {n p q x y : ℕ} (_hn : 0 < n) (hp : 0 < p) (hpn : p ≤ n) (hxn : x ≤ n)
    (hwide : max q y ≤ max p x) (hd : p*y = q*x + 2*n) : covered n (sig p q x y) := by
  rcases lt_or_ge x p with hxp | hpx
  · exact ⟨p,hp,hpn,q,by omega,x,y,hxp,by omega,hd,rfl⟩
  have hqy : q ≤ y := by
    by_contra! h
    have e := Nat.mul_le_mul hpx h.le
    rw [mul_comm x q] at e
    omega
  refine ⟨x,by omega,hxn,y,by omega,x-p,y-q,by omega,by omega,?_,pivot_sig hpx hqy⟩
  rw [Nat.mul_sub, Nat.mul_sub, mul_comm y x, mul_comm x q, mul_comm y p]
  have he := Nat.mul_le_mul_left x hqy
  rw [mul_comm x q] at he
  have he' := Nat.mul_le_mul_right y hpx
  omega

lemma orient {n p q x y : ℕ} (hn : 0 < n) (hp : 0 < p)
    (hpn : p ≤ n) (hqn : q ≤ n) (hxn : x ≤ n) (hyn : y ≤ n)
    (hd : p*y = q*x + 2*n) : covered n (sig p q x y) := by
  rcases le_total (max q y) (max p x) with h|h
  · exact forward hn hp hpn hxn h hd
  have hy : 0 < y := by
    by_contra! he
    rw [show y = 0 by omega, mul_zero] at hd
    omega
  have e : sig p q x y = sig y x q p := by
    unfold sig
    rw [add_comm (y^2), add_comm (q^2), Nat.dist_comm y q, Nat.dist_comm x p,
      add_comm ((q.dist y)^2), tag_swap]
  rw [e]
  exact forward hn hy hyn hqn (by omega) (by rw [mul_comm y p, mul_comm x q, hd])

lemma image_raw {n : ℕ} (hn : 0 < n) (z : ℕ) :
    z ∈ (raw n).toFinset.image label ↔ covered n z := by
  rw [Finset.mem_image]
  constructor
  · rintro ⟨l,hl,rfl⟩
    obtain ⟨p,q,x,y,hp,ha,hb,hc,hd,he,rfl⟩ := (mem_raw l).mp hl
    rw [show [p^2+q^2,x^2+y^2,(p.dist x)^2+(q.dist y)^2].insertionSort (· ≤ ·) =
          triple (p^2+q^2) (x^2+y^2) ((p.dist x)^2+(q.dist y)^2) from rfl, label_triple]
    exact orient hn hp ha hb hc hd he
  · rintro ⟨p,hp,ha,q,hb,x,y,hc,hd,he,rfl⟩
    refine ⟨triple (p^2+q^2) (x^2+y^2) ((p.dist x)^2+(q.dist y)^2),?_,label_triple _ _ _⟩
    exact (mem_raw _).mpr ⟨p,q,x,y,hp,ha,by omega,by omega,by omega,he,rfl⟩

lemma label_inj (n : ℕ) : Set.InjOn label ↑(raw n).toFinset := by
  intro l hl m hm eq
  obtain ⟨p,q,x,y,_,_,_,_,_,_,rfl⟩ := (mem_raw l).mp hl
  obtain ⟨p',q',x',y',_,_,_,_,_,_,rfl⟩ := (mem_raw m).mp hm
  apply triple_eq
  exact (label_triple _ _ _).symm.trans (eq.trans (label_triple _ _ _))

/- Compositional semantics of the three bounded loops. -/
def Spec (f : K → K) (P : ℕ → Prop) : Prop :=
  ∀ t, ordered t → ordered (f t) ∧ ∀ z, z ∈ keys (f t) ↔ z ∈ keys t ∨ P z

lemma spec_congr {f : K → K} {P Q : ℕ → Prop}
    (h : Spec f P) (e : ∀ z, P z ↔ Q z) : Spec f Q := by
  intro t ht
  obtain ⟨ho,he⟩ := h t ht
  exact ⟨ho, fun z => (he z).trans (or_congr_right (e z))⟩

lemma spec_loop (m : ℕ) (f : ℕ → K → K) (P : ℕ → ℕ → Prop)
    (h : ∀ i < m, Spec (f i) (P i)) :
    Spec (fun t => Nat.rec (motive := fun _ => K) t f m)
      (fun z => ∃ i < m, P i z) := by
  induction m with
  | zero =>
    intro t ht
    refine ⟨ht, fun z => ?_⟩
    simp
  | succ m ih =>
    intro t ht
    obtain ⟨ht',he⟩ := ih (fun i hi => h i (by omega)) t ht
    obtain ⟨hu,hv⟩ := h m (by omega) _ ht'
    refine ⟨hu, fun z => ?_⟩
    change z ∈ keys (f m (Nat.rec (motive := fun _ => K) t f m)) ↔ _
    rw [hv z, he z]
    constructor
    · rintro ((hz|⟨i,hi,hp⟩)|hz)
      · exact Or.inl hz
      · exact Or.inr ⟨i,by omega,hp⟩
      · exact Or.inr ⟨m,by omega,hz⟩
    · rintro (hz|⟨i,hi,hp⟩)
      · exact Or.inl (Or.inl hz)
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi' | rfl
      · exact Or.inl (Or.inr ⟨i,hi',hp⟩)
      · exact Or.inr hp

lemma spec_test (b : Bool) {f : K → K} {P : ℕ → Prop} (h : Spec f P) :
    Spec (fun t => Bool.rec (motive := fun _ => K) t (f t) b)
      (fun z => b = true ∧ P z) := by
  cases b with
  | true => simpa [Spec] using h
  | false =>
    intro t ht
    refine ⟨ht, fun z => ?_⟩
    simp

def rtag (p q x y : ℕ) :=
  tag (p*p+q*q) (x*x+y*y) ((p-x)*(p-x)+(q-y+(y-q))*(q-y+(y-q)))

lemma spec_record (p q x y : ℕ) :
    Spec (recordK p q x y) (fun z => z = rtag p q x y) := by
  intro t ht
  obtain ⟨h,e⟩ := push_ok (rtag p q x y) t ht
  refine ⟨h, fun z => ?_⟩
  change z ∈ keys (pushK (rtag p q x y) t) ↔ _
  rw [e, Finset.mem_insert, or_comm]

lemma spec_visit (p q u v a b g : ℕ) :
    Spec (fun t => visit p q u v a b t g)
      (fun z => ∃ i < g, b+i*v ≤ p ∧ z = rtag p q (a+i*u) (b+i*v)) := by
  refine spec_loop g (fun i t => Bool.rec (motive := fun _ => K)
      t (recordK p q (a+i*u) (b+i*v) t) (Nat.ble (b+i*v) p))
      (fun i z => b+i*v ≤ p ∧ z = rtag p q (a+i*u) (b+i*v)) ?_
  intro i _
  exact spec_congr (spec_test _ (spec_record _ _ _ _)) (fun z => by rw [Nat.ble_eq])

lemma rtag_eq {p q x y : ℕ} (hx : x < p) :
    rtag p q x y = sig p q x y := by
  have e : Nat.dist p x = p-x := by unfold Nat.dist; omega
  unfold sig
  rw [e]
  simp only [rtag, Nat.dist, pow_two]

lemma spec_block0 (n p q : ℕ) :
    let g := Nat.gcd p q
    let u := p/g
    let v := q/g
    let d := 2*n/g
    let a := ((-((d : ℤ) * Nat.gcdB u v)) % (u : ℤ)).toNat
    let b := (v*a+d)/u
    Spec (block n p q) (fun z => g ∣ 2*n ∧
      ∃ i < g, b+i*v ≤ p ∧ z = rtag p q (a+i*u) (b+i*v)) := by
  rw [two_mul]
  intro g u v d a b
  apply spec_congr (spec_test (Nat.beq ((n+n) % g) 0) (spec_visit p q u v a b g))
  intro z
  rw [Nat.beq_eq, Nat.dvd_iff_mod_eq_zero]

/- In the chosen orientation, 0 ≤ a < u and p = g u imply
a + i u < p precisely for i < g. No overshoot along the first axis. -/
lemma spec_block {n p : ℕ} (hp : 0 < p) (hpn : p ≤ n) (q : ℕ) :
    Spec (block n p q) (fun z => ∃ x y : ℕ,
      x < p ∧ y ≤ p ∧ p*y = q*x + 2*n ∧ z = sig p q x y) := by
  let g := Nat.gcd p q
  let u := p/g
  let v := q/g
  let d := 2*n/g
  let a := ((-((d : ℤ) * Nat.gcdB u v)) % (u : ℤ)).toNat
  let b := (v*a+d)/u
  have hgu : g*u = p := Nat.mul_div_cancel' (Nat.gcd_dvd_left p q)
  have hu : 0 < u := Nat.pos_of_ne_zero fun h => by
    rw [h, mul_zero] at hgu
    exact hp.ne hgu
  have ha : a < u := by
    have hu' : (0:ℤ) < u := by exact_mod_cast hu
    exact (Int.toNat_lt (Int.emod_nonneg _ hu'.ne')).mpr (Int.emod_lt_of_pos _ hu')
  apply spec_congr (spec_block0 n p q)
  intro z
  change (g ∣ 2*n ∧ ∃ i < g, b+i*v ≤ p ∧ z = rtag p q (a+i*u) (b+i*v)) ↔ _
  constructor
  · rintro ⟨hd,i,hi,hy,rfl⟩
    have hx : a+i*u < p := by
      have e := Nat.mul_le_mul_right u hi
      change (i+1)*u ≤ g*u at e
      rw [Nat.add_mul, one_mul, hgu] at e
      omega
    have hk : i ≤ n / max u v := by
      apply (Nat.le_div_iff_mul_le (hu.trans_le (le_max_left u v))).mpr
      rcases le_total u v with h|h
      · rw [max_eq_right h]
        exact (Nat.le_add_left _ _).trans (hy.trans hpn)
      · rw [max_eq_left h]
        exact (Nat.le_add_left _ _).trans (hx.le.trans hpn)
    exact ⟨a+i*u,b+i*v,hx,hy,((ray_iff p q _ _ n hp).mpr
      ⟨i,hk,hd,hx.le.trans hpn,hy.trans hpn,rfl,rfl⟩).2.2,rtag_eq hx⟩
  · rintro ⟨x,y,hx,hy,he,rfl⟩
    obtain ⟨i,_,hd,_,_,ha',hb'⟩ := (ray_iff p q x y n hp).mp ⟨by omega,by omega,he⟩
    change x = a+i*u at ha'
    change y = b+i*v at hb'
    subst x y
    refine ⟨hd,i,?_,hy,(rtag_eq hx).symm⟩
    apply Nat.lt_of_mul_lt_mul_right (a := u)
    rw [hgu]
    omega

lemma spec_row {n p : ℕ} (hp : 0 < p) (hpn : p ≤ n) :
    Spec (row n p) (fun z => ∃ q : ℕ, q ≤ p ∧ ∃ x y : ℕ,
      x < p ∧ y ≤ p ∧ p*y = q*x + 2*n ∧ z = sig p q x y) := by
  refine spec_congr (spec_loop p.succ (block n p)
    (fun q z => ∃ x y : ℕ, x < p ∧ y ≤ p ∧ p*y = q*x + 2*n ∧ z = sig p q x y)
    (fun q _ => spec_block hp hpn q)) ?_
  intro z
  simp only [Nat.lt_succ_iff]

lemma tree_semantics (n : ℕ) : ordered (generateK n) ∧
    ∀ z, z ∈ keys (generateK n) ↔ covered n z := by
  obtain ⟨ho,hk⟩ := spec_loop n (fun i => row n i.succ)
    (fun i z => ∃ q : ℕ, q ≤ i.succ ∧ ∃ x y : ℕ,
      x < i.succ ∧ y ≤ i.succ ∧ i.succ*y = q*x + 2*n ∧ z = sig i.succ q x y)
    (fun i hi => spec_row (Nat.succ_pos i) hi) .tip (by simp [ordered])
  refine ⟨ho, fun z => (hk z).trans ?_⟩
  simp only [keys, Finset.notMem_empty, false_or]
  constructor
  · rintro ⟨i,hi,hw⟩
    exact ⟨i.succ, Nat.succ_pos i, hi, hw⟩
  · rintro ⟨_ | i,hp,hi,hw⟩
    · omega
    exact ⟨i,hi,hw⟩

theorem all_sizes {n : ℕ} (hn : 0 < n) : (raw n).toFinset.card = cnt n := by
  obtain ⟨ho,he⟩ := tree_semantics n
  have hs : (raw n).toFinset.image label = keys (generateK n) := by
    ext z
    exact (image_raw hn z).trans (he z).symm
  rw [← Finset.card_image_iff.mpr (label_inj n), hs]
  exact (mass_eq ho).symm

-- Separate declarations keep the peak reduction cache small.

end A372916Box
