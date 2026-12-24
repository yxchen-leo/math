module

public import Mathlib.Tactic.FieldSimp
public import Math.Library.Combinatorics.CodeSubstitution

@[expose] public section

/-!
# Morphisms onto a binary alphabet

Lift every word of a binary code by a fixed letter map. The cuts lift
because length is preserved. To lift a prefix realization we must use
the same permutation of positions throughout each fiber.
-/

open Finset

namespace AlphabetLift

variable {α : Type}

abbrev Word (α : Type) := List α
abbrev Lang (α : Type) := Finset (Word α)

def IsCode (A : Lang α) : Prop :=
  ∀ u v : List (Word α), (∀ w ∈ u, w ∈ A) → (∀ w ∈ v, w ∈ A) →
    u.flatten = v.flatten → u = v

def IsPrefixCode (A : Lang α) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ¬ x <+: y

def Realizable (A : Lang α) : Prop :=
  ∃ P : Lang α, IsPrefixCode P ∧ ∃ e : A ≃ P, ∀ w : A, (w : Word α).Perm (e w)

variable [DecidableEq α]

def IsMaximalCode (A : Lang α) : Prop :=
  IsCode A ∧ ∀ w : Word α, w ∉ A → ¬ IsCode (insert w A)

section Weight

variable [Fintype α]

def wt (w : Word α) : ℚ := (1 / (Fintype.card α : ℚ)) ^ w.length

def mass (A : Lang α) : ℚ := ∑ w ∈ A, wt w

def prepend (p : α × Word α) := p.1 :: p.2

omit [DecidableEq α] [Fintype α] in
theorem prepend_inj : Function.Injective (prepend (α := α)) := by
  rintro ⟨a,u⟩ ⟨b,v⟩ h
  obtain ⟨rfl,rfl⟩ := List.cons.inj h
  rfl

def ball (α : Type) [DecidableEq α] [Fintype α] : ℕ → Lang α
  | 0 => {[]}
  | n+1 => insert [] ((univ ×ˢ ball α n).image prepend)

theorem mass_ball (α : Type) [DecidableEq α] [Fintype α] [Nonempty α] (n : ℕ) :
    mass (ball α n) = (n : ℚ) + 1 := by
  induction n with
  | zero => simp [mass, ball, wt]
  | succ n ih =>
    have hn : [] ∉ (univ ×ˢ ball α n).image prepend := by simp [prepend]
    have he (a : α) (v : Word α) : wt (prepend (a,v)) = wt v / (Fintype.card α : ℚ) := by
      simp [wt, prepend, pow_succ, div_eq_mul_inv]
    have hp : (Fintype.card α : ℚ) ≠ 0 := by positivity
    rw [ball, mass, sum_insert hn, sum_image prepend_inj.injOn, sum_product]
    unfold mass at ih
    simp only [he, div_eq_mul_inv, ← sum_mul, sum_const, card_univ, nsmul_eq_mul, ih]
    rw [show wt ([] : Word α) = 1 by simp [wt]]
    push_cast
    field_simp
    ring

theorem mem_ball (n : ℕ) (w : Word α) (h : w.length ≤ n) : w ∈ ball α n := by
  induction n generalizing w with
  | zero =>
    rw [List.length_eq_zero_iff.mp (by omega : w.length = 0)]
    simp [ball]
  | succ n ih =>
    cases w with
    | nil => simp [ball]
    | cons e w =>
      rw [ball]
      exact mem_insert_of_mem (mem_image.mpr ⟨(e,w),mem_product.mpr
        ⟨mem_univ _, ih w (by simpa using h)⟩, rfl⟩)

def blocks (A : Lang α) : ℕ → Finset (List (Word α))
  | 0 => {[]}
  | n+1 => (A ×ˢ blocks A n).image fun z => z.1 :: z.2

omit [Fintype α] in
theorem blocks_ok (A : Lang α) (L : ℕ) (h : ∀ x ∈ A, List.length x ≤ L)
    (n : ℕ) (s : List (Word α)) (hs : s ∈ blocks A n) :
    (∀ x ∈ s, x ∈ A) ∧ s.flatten.length ≤ n * L := by
  induction n generalizing s with
  | zero =>
    simp only [blocks, mem_singleton] at hs
    simp [hs]
  | succ n ih =>
    rw [blocks] at hs
    obtain ⟨⟨x,t⟩,hxt,rfl⟩ := mem_image.mp hs
    obtain ⟨hx,ht⟩ := mem_product.mp hxt
    obtain ⟨ht',hl⟩ := ih t ht
    change x ∈ A at hx
    constructor
    · simpa using And.intro hx ht'
    · simp only [List.flatten_cons, List.length_append, Nat.succ_mul]
      have := h x hx
      omega

theorem mass_blocks (A : Lang α) (n : ℕ) :
    ∑ s ∈ blocks A n, wt s.flatten = mass A ^ n := by
  induction n with
  | zero => simp [blocks, wt]
  | succ n ih =>
    rw [blocks, sum_image, sum_product, pow_succ', ← ih]
    · simp only [List.flatten_cons, wt, List.length_append, pow_add, ← mul_sum, ← sum_mul, mass]
    · rintro ⟨x,s⟩ _ ⟨y,t⟩ _ e
      obtain ⟨rfl,rfl⟩ := List.cons.inj e
      rfl

variable [Nonempty α]

theorem block_bound (A : Lang α) (ha : IsCode A) (L : ℕ)
    (hl : ∀ x ∈ A, List.length x ≤ L) (n : ℕ) :
    mass A ^ n ≤ (n : ℚ) * L + 1 := by
  have inj : Set.InjOn List.flatten (↑(blocks A n) : Set (List (Word α))) := by
    intro u hu v hv e
    exact ha u v (blocks_ok A L hl n u hu).1 (blocks_ok A L hl n v hv).1 e
  have sub : (blocks A n).image List.flatten ⊆ ball α (n * L) := by
    intro x hx
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hx
    exact mem_ball _ _ (blocks_ok A L hl n s hs).2
  rw [← mass_blocks A, ← sum_image inj, ← Nat.cast_mul, ← mass_ball α]
  exact sum_le_sum_of_subset_of_nonneg sub fun w _ _ => by unfold wt; positivity

/-- McMillan's inequality, by comparing an exponential with a linear bound. -/
theorem mcmillan (A : Lang α) (ha : IsCode A) : mass A ≤ 1 := by
  by_contra! h
  let x := mass A - 1
  have hx : 0 < x := sub_pos.mpr h
  let L : ℕ := A.sup List.length
  have hl : ∀ w ∈ A, List.length w ≤ L := fun _ hw => le_sup hw
  obtain ⟨k,hk⟩ := exists_nat_gt ((2 * (L : ℚ)) / x^2)
  have hpos : 0 < (k : ℚ) := lt_of_le_of_lt (by positivity) hk
  have strict := mul_lt_mul_of_pos_left ((div_lt_iff₀ (by positivity : 0 < x^2)).mp hk) hpos
  have hpow := pow_le_pow_left₀ (by positivity)
    (one_add_mul_le_pow (by linarith : (-2:ℚ) ≤ x) k) 2
  have he : 1+x = mass A := by unfold x; ring
  rw [he, ← pow_mul] at hpow
  have bound := hpow.trans (block_bound A ha L hl (k * 2))
  push_cast at bound
  nlinarith [mul_pos hpos hx]

theorem maximal_of_mass (A : Lang α) (ha : IsCode A) (hm : mass A = 1) :
    IsMaximalCode A := by
  refine ⟨ha, fun w hw hw' => ?_⟩
  have h := mcmillan _ hw'
  unfold mass at h hm
  rw [sum_insert hw, hm] at h
  have hp : 0 < wt w := by unfold wt; positivity
  linarith

end Weight

section Lifts
variable [Fintype α]

def fiber (σ : α → Bool) (b : Bool) : Finset α := univ.filter fun x => σ x = b

def lifts (σ : α → Bool) : List Bool → Lang α
  | [] => {[]}
  | b :: v => (fiber σ b ×ˢ lifts σ v).image prepend

@[simp] theorem mem_lifts (σ : α → Bool) (v : List Bool) (x : List α) :
    x ∈ lifts σ v ↔ x.map σ = v := by
  induction v generalizing x with
  | nil => simp [lifts]
  | cons b v ih =>
    rw [lifts]
    cases x with
    | nil => simp [prepend]
    | cons a x => simp [prepend, fiber, ih]

def pull (σ : α → Bool) (A : FiniteBinaryCode.Lang) : Lang α := A.biUnion (lifts σ)

@[simp] theorem mem_pull (σ : α → Bool) (A : FiniteBinaryCode.Lang) (x : Word α) :
    x ∈ pull σ A ↔ x.map σ ∈ A := by
  simp [pull]

omit [DecidableEq α] [Fintype α] in
theorem recover_cuts (σ : α → Bool) (u v : List (Word α))
    (h : u.map (List.map σ) = v.map (List.map σ)) (e : u.flatten = v.flatten) : u = v := by
  induction u generalizing v with
  | nil =>
    cases v <;> simp_all
  | cons x u ih =>
    cases v with
    | nil => simp at h
    | cons y v =>
      obtain ⟨hx,ht⟩ := List.cons.inj h
      have hl : x.length = y.length := by simpa using congrArg List.length hx
      have hx' := List.append_inj_left e hl
      have ht' := List.append_inj_right e hl
      rw [hx', ih v ht ht']

theorem pull_code (σ : α → Bool) {A : FiniteBinaryCode.Lang} (ha : FiniteBinaryCode.IsCode A) :
    IsCode (pull σ A) := by
  intro u v hu hv e
  refine recover_cuts σ u v (ha _ _ ?_ ?_ ?_) e
  · intro z hz
    obtain ⟨a,h,rfl⟩ := List.mem_map.mp hz
    exact (mem_pull ..).mp (hu a h)
  · intro z hz
    obtain ⟨a,h,rfl⟩ := List.mem_map.mp hz
    exact (mem_pull ..).mp (hv a h)
  · simpa only [List.map_flatten] using congrArg (List.map σ) e

def bias (σ : α → Bool) (b : Bool) : ℚ :=
  (fiber σ b).card / (Fintype.card α : ℚ)

theorem bias_sum [Nonempty α] (σ : α → Bool) : bias σ false + bias σ true = 1 := by
  have h : (fiber σ false).card + (fiber σ true).card = Fintype.card α := by
    have he : fiber σ false ∪ fiber σ true = univ := by
      ext x
      cases q : σ x <;> simp [fiber, q]
    have hd : Disjoint (fiber σ false) (fiber σ true) := by
      rw [disjoint_left]
      intro x
      cases q : σ x <;> simp [fiber,q]
    rw [← card_union_of_disjoint hd, he, card_univ]
  rw [bias, bias, ← add_div, ← Nat.cast_add, h, div_self (by positivity)]

def weighted (r s : ℚ) (w : List Bool) : ℚ := r ^ w.count false * s ^ w.count true

theorem lift_mass (σ : α → Bool) (v : List Bool) :
    mass (lifts σ v) = weighted (bias σ false) (bias σ true) v := by
  induction v with
  | nil => simp [lifts, wt, weighted, mass]
  | cons b v ih =>
    have he (a : α) (u : Word α) :
        wt (prepend (a,u)) = wt u / (Fintype.card α : ℚ) := by
      simp [wt, prepend, pow_succ, div_eq_mul_inv]
    rw [lifts, mass, sum_image prepend_inj.injOn, sum_product]
    unfold mass at ih
    simp only [he, div_eq_mul_inv, ← sum_mul, sum_const, nsmul_eq_mul, ih]
    cases b <;> simp [weighted, bias, pow_succ] <;> ring

theorem pull_mass (σ : α → Bool) (A : FiniteBinaryCode.Lang) :
    mass (pull σ A) = ∑ v ∈ A, weighted (bias σ false) (bias σ true) v := by
  have hd : Set.PairwiseDisjoint (A : Set (List Bool)) (lifts σ) := by
    intro u _ v _ hne
    rw [Function.onFun, disjoint_left]
    intro z hu hv
    exact hne (((mem_lifts ..).mp hu).symm.trans ((mem_lifts ..).mp hv))
  rw [mass, pull, sum_biUnion hd]
  exact sum_congr rfl fun v _ => lift_mass σ v

end Lifts

section Positions

variable {β : Type}

def front (f : List α → List α) : List α → List α
  | [] => []
  | x :: u => x :: f u

def switch : List α → List α
  | x :: y :: u => y :: x :: u
  | l => l

omit [DecidableEq α] in
theorem switch_inj : Function.Injective (switch (α := α)) := by
  have hi : Function.LeftInverse (switch (α := α)) switch := by
    rintro (_ | ⟨u, _ | ⟨v, w⟩⟩) <;> rfl
  exact hi.injective

/- A permutation of the projected word can be performed consistently on every lift.
Injectivity throughout a fiber is essential when two different lifts occur. -/
omit [DecidableEq α] in
theorem permute_above (σ : α → β) {x y : List β} (p : x.Perm y) :
    ∃ F : List α → List α, Function.Injective F ∧
      ∀ w, w.map σ = x → (F w).map σ = y ∧ w.Perm (F w) := by
  induction p with
  | nil =>
    exact ⟨id, Function.injective_id, fun w hw => ⟨hw, List.Perm.refl w⟩⟩
  | cons b p ih =>
    obtain ⟨f, hf, he⟩ := ih
    refine ⟨front f, ?_, ?_⟩
    · intro u v h
      cases u <;> cases v <;> simp [front, hf.eq_iff] at h ⊢
      exact h
    · rintro (_ | ⟨a,w⟩) hw
      · contradiction
      obtain ⟨h1,h2⟩ := List.cons.inj hw
      obtain ⟨e,hp⟩ := he w h2
      exact ⟨by simp [front, h1, e], hp.cons a⟩
  | swap a b t =>
    refine ⟨switch, switch_inj, ?_⟩
    rintro (_ | ⟨u, _ | ⟨v, w⟩⟩) hw
    · contradiction
    · simp at hw
    · obtain ⟨h1,h2⟩ := List.cons.inj hw
      obtain ⟨h3,h4⟩ := List.cons.inj h2
      exact ⟨by simp [switch,h1,h3,h4], List.Perm.swap v u w⟩
  | trans p q ih il =>
    obtain ⟨f,hf,he⟩ := ih
    obtain ⟨g,hg,hl⟩ := il
    refine ⟨g ∘ f, hg.comp hf, ?_⟩
    intro w hw
    obtain ⟨e,hp⟩ := he w hw
    obtain ⟨e',hq⟩ := hl (f w) e
    exact ⟨e', hp.trans hq⟩

theorem of_map {U : Lang α} (f : U → Word α) (h : ∀ x : U, (x : Word α).Perm (f x))
    (hp : ∀ x y : U, f x <+: f y → x = y) : Realizable U := by
  let Q := univ.image f
  let g : U → Q := fun v => ⟨f v, mem_image.mpr ⟨v,mem_univ _,rfl⟩⟩
  have hg : Function.Bijective g := by
    constructor
    · intro x y e
      have hh : f x = f y := congrArg Subtype.val e
      exact hp x y (by rw [hh])
    · rintro ⟨x,hx⟩
      obtain ⟨v,_,rfl⟩ := mem_image.mp hx
      exact ⟨v,rfl⟩
  refine ⟨Q, ?_, Equiv.ofBijective g hg, h⟩
  intro x hx y hy hne he
  obtain ⟨u,_,rfl⟩ := mem_image.mp hx
  obtain ⟨v,_,rfl⟩ := mem_image.mp hy
  exact hne (congrArg f (hp u v he))

theorem lift_realization (σ : α → Bool) (U : Lang α)
    (hr : PrefixRealization.Realizable (U.image (List.map σ))) : Realizable U := by
  let V := U.image (List.map σ)
  let pi : U → V := fun w => ⟨w.val.map σ,mem_image.mpr ⟨w,w.property,rfl⟩⟩
  obtain ⟨P,hp,e,he⟩ := hr
  have h (v : V) : (v : List Bool).Perm (e v) := by
    apply List.perm_iff_count.mpr
    have hv := Prod.mk.inj (he v)
    intro b
    cases b
    · exact hv.1.symm
    · exact hv.2.symm
  choose F hinj heq using fun v => permute_above σ (h v)
  let g : U → Word α := fun w => F (pi w) w
  have hg (w : U) : (g w).map σ = (e (pi w)).val ∧ w.val.Perm (g w) :=
    heq (pi w) w rfl
  refine of_map g (fun w => (hg w).2) ?_
  intro u v huv
  have hmap := huv.map σ
  rw [(hg u).1, (hg v).1] at hmap
  have e' : e (pi u) = e (pi v) := by
    apply Subtype.ext
    by_contra hne
    exact hp _ (e (pi u)).property _ (e (pi v)).property hne hmap
  have hpi := e.injective e'
  have hl : (g u).length = (g v).length := by
    have el : (g u).map σ = (g v).map σ := (hg u).1.trans ((congrArg Subtype.val e').trans (hg v).1.symm)
    simpa using congrArg List.length el
  have eg : F (pi u) u = F (pi v) v := huv.eq_of_length hl
  rw [hpi] at eg
  exact Subtype.ext (hinj _ eg)

end Positions

theorem binary_iff (A : FiniteBinaryCode.Lang) :
    Realizable A ↔ PrefixRealization.Realizable A := by
  constructor
  · rintro ⟨P,hp,e,h⟩
    exact ⟨P,hp,e,fun w => Prod.ext ((h w).count_eq false).symm ((h w).count_eq true).symm⟩
  · rintro ⟨P,hp,e,h⟩
    refine ⟨P,hp,e,?_⟩
    intro w
    rw [List.perm_iff_count]
    intro b
    have h' := Prod.mk.inj (h w)
    cases b
    · exact h'.1.symm
    · exact h'.2.symm

omit [DecidableEq α] in
theorem retract_word {σ : α → Bool} {ι : Bool → α} (h : Function.LeftInverse σ ι)
    (w : List Bool) {v : List α} (p : (w.map ι).Perm v) :
    (v.map σ).map ι = v := by
  rw [List.map_map]
  calc
    _ = v.map id := List.map_congr_left (by
      intro x hx
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp (p.mem_iff.mpr hx)
      exact congrArg ι (h u))
    _ = v := List.map_id v

theorem retract_realization [Fintype α] {σ : α → Bool} {ι : Bool → α}
    (h : Function.LeftInverse σ ι) (A : FiniteBinaryCode.Lang) (hr : Realizable (pull σ A)) :
    PrefixRealization.Realizable A := by
  obtain ⟨P,hp,e,he⟩ := hr
  have hmap (w : List Bool) : (w.map ι).map σ = w := by
    rw [List.map_map, show σ ∘ ι = id from funext h, List.map_id]
  let r : A → pull σ A := fun w =>
    ⟨w.val.map ι,(mem_pull ..).mpr ((hmap w.val).symm ▸ w.property)⟩
  let f : A → List Bool := fun w => (e (r w)).val.map σ
  have hf (w : A) : w.val.Perm (f w) := by
    have h' : ((w.val.map ι).map σ).Perm (f w) := (he (r w)).map σ
    rw [hmap] at h'
    exact h'
  apply (binary_iff A).mp
  refine of_map f hf ?_
  intro u v huv
  have eq (w : A) : (f w).map ι = (e (r w)).val := retract_word h w.val (he (r w))
  have pref := huv.map ι
  rw [eq,eq] at pref
  have es : e (r u) = e (r v) := by
    apply Subtype.ext
    by_contra hne
    exact hp _ (e (r u)).property _ (e (r v)).property hne pref
  have eu : u.val.map ι = v.val.map ι := congrArg (fun w : pull σ A => w.val) (e.injective es)
  apply Subtype.ext
  simpa only [hmap] using congrArg (List.map σ) eu

theorem small_pull [Fintype α] (σ : α → Bool) {A : FiniteBinaryCode.Lang} {m : ℕ}
    (h : ∀ V : FiniteBinaryCode.Lang, V ⊆ A → V.card ≤ m → PrefixRealization.Realizable V)
    (U : Lang α) (hu : U ⊆ pull σ A) (hsize : U.card ≤ m) : Realizable U := by
  apply lift_realization σ
  apply h _ _ ((card_image_le).trans hsize)
  intro v hv
  obtain ⟨u,hm,rfl⟩ := mem_image.mp hv
  exact (mem_pull ..).mp (hu hm)

end AlphabetLift

/-! ## Biased binary weights on the iterated codes -/

open Finset FiniteBinaryCode PrefixRealization CodeSubstitution
open AlphabetLift (weighted)
namespace CodeSubstitution

def weight (r s : ℚ) (A : Lang) := ∑ x ∈ A, weighted r s x

theorem wt_append (r s : ℚ) (x y : Word) :
    weighted r s (x ++ y) = weighted r s x * weighted r s y := by
  simp only [weighted, List.count_append, pow_add]
  ring

theorem wt_congr {x y : Word} (h : comp x = comp y) (r s : ℚ) :
    weighted r s x = weighted r s y := by
  have e := Prod.mk.inj h
  simp only [weighted, e.1, e.2]

theorem wt_profile (r s : ℚ) {A T : Lang} (h : ∀ f, profile f A = profile f T) :
    weight r s A = weight r s T := by
  obtain ⟨e, he⟩ := equiv_of_profile h
  unfold weight
  rw [← sum_attach A, ← sum_attach T]
  exact Fintype.sum_equiv e _ _ fun x => wt_congr (he x).symm r s

theorem wt_zero (r s : ℚ) (x : Word) :
    weighted r s (false :: x) = r * weighted r s x := by
  simp [weighted, pow_succ]
  ring

theorem wt_one (r s : ℚ) (x : Word) :
    weighted r s (true :: x) = s * weighted r s x := by
  simp [weighted, pow_succ]
  ring

theorem full_weight (r s : ℚ) (hrs : r+s=1)
    (t : Trie) (h : complete t = true) : weight r s t.words = 1 := by
  induction t with
  | leaf => simp [complete] at h
  | node p a b ha hb =>
    cases p with
    | true =>
      cases a <;> cases b <;> simp [complete] at h
      simp [weight, Trie.words, Trie.liftBit, weighted]
    | false =>
      rw [complete, Bool.and_eq_true] at h
      rw [weight, Trie.words, split_sum]
      unfold weight at ha hb
      simp only [Bool.false_eq_true, ↓reduceIte, zero_add, wt_zero, wt_one,
        ← mul_sum, ha h.1, hb h.2, mul_one]
      exact hrs

variable {C P : Lang} {w x y : Word}

theorem initial_weight (r s : ℚ) (hrs : r+s=1)
    (pair : PairOfLeaves C w P x y) (hw : w ∈ C) (hP : weight r s P = 1) :
    weight r s C = 1 := by
  have ne : y ≠ x := by
    intro e
    have h := pair.fst.symm.trans ((congrArg comp e.symm).trans pair.snd)
    simp [comp, List.count_append] at h
  have h1 : y ∈ P.erase x := mem_erase.mpr ⟨ne, pair.right⟩
  have h2 (f : Shape → ℕ) : profile f (C.erase w) = profile f ((P.erase x).erase y) := by
    have a := profile_erase hw f
    have b := profile_erase pair.left f
    have c := profile_erase h1 f
    have d := pair.matchCounts f
    omega
  have a := sum_erase_add C (weighted r s) hw
  have b := sum_erase_add P (weighted r s) pair.left
  have c := sum_erase_add _ (weighted r s) h1
  have e := wt_profile r s h2
  have hx : weighted r s x = weighted r s w * r := by
    rw [wt_congr pair.fst, wt_append]
    simp [weighted]
  have hy : weighted r s y = weighted r s w * s := by
    rw [wt_congr pair.snd, wt_append]
    simp [weighted]
  have q : weighted r s x + weighted r s y = weighted r s w := by
    rw [hx, hy, ← mul_add, hrs, mul_one]
  unfold weight at e hP ⊢
  linarith

theorem iter_weight (r s : ℚ) (hc : IsCode C) (hw : w ∈ C) (h : weight r s C = 1) (n : ℕ) :
    weight r s (iter C w n) = 1 := by
  induction n with
  | zero => exact h
  | succ n ih =>
    have e := graft_code_sum (weighted r s) hc hw (iter_blocks hc hw n)
    simp only [wt_append, ← mul_sum] at e
    unfold weight at h ih ⊢
    rw [h, ih, mul_one] at e
    exact add_right_cancel e

end CodeSubstitution
