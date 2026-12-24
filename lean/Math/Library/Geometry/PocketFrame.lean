module

public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Algebra.Order.Group.Unbundled.Int
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Separating a lattice path from six sides of an enclosing polygon

A shear treats the short sloping edge. A small-component argument
excludes parallel directions along the long primitive sides. Only
the edge leaving (2,3) needs an extra half-plane condition.
The frame coordinates come from the reductions of OEIS A288249 by
minimumnz and Deldor14. See the proof of step R1.H2.R1.H1.R1.H2.
-/

@[expose] public section

namespace PocketFrame

def cr (a b c d : ℤ) : ℤ := a * d - b * c

abbrev Pt := ℤ × ℤ

def diff (p q r s : Pt) : ℤ := cr (q.1-p.1) (q.2-p.2) (s.1-r.1) (s.2-r.2)
def orient (p q r : Pt) : ℤ := cr (q.1-p.1) (q.2-p.2) (r.1-p.1) (r.2-p.2)

def Good (p q r s : Pt) : Prop :=
  diff p q r s ≠ 0 ∧
    (q ≠ r → s ≠ p →
      ¬ (orient p q r * orient p q s ≤ 0 ∧ orient r s p * orient r s q ≤ 0))

def Box (k : ℤ) (p : Pt) : Prop :=
  5 ≤ p.1 ∧ p.1 ≤ k-3 ∧ 5 ≤ p.2 ∧ p.2 ≤ k-3

def Side (k : ℤ) : List (Pt × Pt) :=
  [((4,4),(3,2)), ((3,2),(k-1,1)), ((k-1,1),(k,k-2)),
   ((k,k-2),(k-2,k)), ((k-2,k),(1,k-1)), ((1,k-1),(2,3))]

/-- A primitive long side cannot be parallel to a short integer vector.
Only one component has to satisfy a strict bound. -/
lemma narrow {t x y : ℤ} (h : -t < x) (h' : x < t)
    (nz : x = 0 → y ≠ 0) : x + t*y ≠ 0 := by
  intro e
  have ht : 0 ≤ t := by omega
  rcases lt_trichotomy y 0 with u|u|u
  · have := mul_le_mul_of_nonneg_left (show y ≤ -1 by omega) ht
    linarith
  · subst y
    rw [mul_zero, add_zero] at e
    exact nz e rfl
  · have := mul_le_mul_of_nonneg_left (show 1 ≤ y by omega) ht
    linarith

/-- Two nonproportional vectors with positive horizontal components.
Opposite vertical signs give the same strict orientation from two
different points of the horizontal ray to the left. -/
lemma shear {x y a b : ℤ} (hx : 0 < x) (hy : 0 < y)
    (hne : a ≠ b) (hop : a*b ≤ 0) :
    0 < (y*a-x*b)*((y+1)*a-(x+1)*b) := by
  rcases lt_or_gt_of_ne hne with h|h
  · have ha : a ≤ 0 := le_of_not_gt fun ha => (mul_pos ha (ha.trans h)).not_ge hop
    have hb : 0 ≤ b := le_of_not_gt fun hb => (mul_pos_of_neg_of_neg (h.trans hb) hb).not_ge hop
    have ht : y*a-x*b < 0 := by
      rcases ha.eq_or_lt with h0|hn
      · rw [h0, mul_zero, zero_sub]
        exact neg_neg_of_pos (mul_pos hx (h0 ▸ h))
      · exact sub_neg.mpr ((mul_neg_of_pos_of_neg hy hn).trans_le (mul_nonneg hx.le hb))
    apply mul_pos_of_neg_of_neg ht
    linarith only [ht,h]
  · have hb : b ≤ 0 := le_of_not_gt fun hb => (mul_pos (hb.trans h) hb).not_ge hop
    have ha : 0 ≤ a := le_of_not_gt fun ha => (mul_pos_of_neg_of_neg ha (h.trans ha)).not_ge hop
    have ht : 0 < y*a-x*b := by
      rcases hb.eq_or_lt with h0|hn
      · rw [h0, mul_zero, sub_zero]
        exact mul_pos hy (h0 ▸ h)
      · exact sub_pos.mpr ((mul_neg_of_pos_of_neg hx hn).trans_le (mul_nonneg hy.le ha))
    apply mul_pos ht
    linarith only [ht,h]

lemma short_edge {p q : Pt} (hx : 5 ≤ p.1) (hy : 5 ≤ q.1)
    (hd : q.2-p.2 ≠ 2*(q.1-p.1)) :
    Good p q (4,4) (3,2) := by
  refine ⟨?_, ?_⟩
  · intro e
    apply hd
    dsimp [diff,cr] at e
    linarith only [e]
  rintro _ _ ⟨h₁,h₂⟩
  have hne : orient (4,4) (3,2) p ≠ orient (4,4) (3,2) q := by
    intro e
    apply hd
    dsimp [orient,cr] at e
    linarith only [e]
  have hh := shear (show 0 < p.1-4 by omega) (show 0 < q.1-4 by omega) hne h₂
  apply hh.not_ge
  dsimp only [orient,cr] at h₁ hh
  linarith only [h₁,hh]

/- All pairs of fixed sides, also allowing the uncut base (2,3)--(4,4).
The five sides after the short edge support every other vertex. -/
set_option maxHeartbeats 4500000 in
lemma frame_pairs (k : ℤ) (hk : 6 ≤ k) {p q r s : Pt}
    (h : (p,q) ∈ ((2,3),(4,4)) :: Side k) (v : (r,s) ∈ Side k)
    (hn : p ≠ r) : Good p q r s := by
  have hs := sq_nonneg (k-6)
  simp only [Side,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h v
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    rcases v with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  all_goals try exact (hn rfl).elim
  all_goals
    constructor
    · intro eq
      dsimp only [diff,cr] at eq
      linarith only [hk,hs,eq]
    intro h₁ h₂ h₃
    first
    | exact h₁ rfl
    | exact h₂ rfl
    | apply (not_lt_of_ge h₃.2)
      apply mul_pos <;> dsimp only [orient,cr] <;> linarith only [hk,hs]
    | apply (not_lt_of_ge h₃.1)
      apply mul_pos <;> dsimp only [orient,cr] <;> linarith only [hk,hs]

def Rect (k : ℤ) (p : Pt) : Prop :=
  2 ≤ p.1 ∧ p.1 ≤ k-3 ∧ 3 ≤ p.2 ∧ p.2 ≤ k-3

lemma support (k : ℤ) (hk : 8 ≤ k) (p : Pt) (hp : Rect k p) :
    0 < orient (3,2) (k-1,1) p ∧
    0 < orient (k-1,1) (k,k-2) p ∧
    0 < orient (k,k-2) (k-2,k) p ∧
    0 < orient (k-2,k) (1,k-1) p ∧
    (p ≠ (2,3) → 0 < orient (1,k-1) (2,3) p) := by
  obtain ⟨a,b,c,d⟩ := hp
  have h₁ : 0 ≤ k-4 := by omega
  have h₂ : 0 ≤ k-3 := by omega
  dsimp only [orient,cr]
  refine ⟨?_,?_,?_,?_,?_⟩
  · linarith only [hk,a,mul_nonneg h₁ (sub_nonneg.mpr c)]
  · linarith only [hk,c,mul_nonneg h₂ (sub_nonneg.mpr b)]
  · linarith only [b,d]
  · linarith only [hk,a,mul_nonneg h₂ (sub_nonneg.mpr d)]
  · intro h
    by_cases e : p.1 = 2
    · have hy : 3 < p.2 := lt_of_le_of_ne c (fun he => h (Prod.ext e he.symm))
      rw [e]
      linarith only [hy]
    · have hx : 0 < p.1 - 2 := by omega
      linarith only [c, mul_pos (show 0 < k-4 by omega) hx]

lemma variable_side {k : ℤ} (hk : 8 ≤ k) {p q r s : Pt}
    (h : (r,s) ∈ Side k)
    (hp : p = (2,3) ∨ Box k p) (hq : q = (4,4) ∨ Box k q)
    (he : p = (2,3) → q = (4,4) ∨ q.1+4 < 2*q.2)
    (hd : q.2-p.2 ≠ 2*(q.1-p.1)) (hs : q.2-p.2 ≠ -(q.1-p.1)) :
    Good p q r s := by
  have P : Rect k p := by
    rcases hp with rfl|hb
    · dsimp only [Rect]
      omega
    · unfold Box at hb
      unfold Rect
      omega
  have Q : Rect k q := by
    rcases hq with rfl|hb
    · dsimp only [Rect]
      omega
    · unfold Box at hb
      unfold Rect
      omega
  obtain ⟨p₁,p₂,p₃,p₄,p₅⟩ := support k hk p P
  obtain ⟨q₁,q₂,q₃,q₄,q₅⟩ := support k hk q Q
  have qe : q ≠ (2,3) := by
    rintro rfl
    rcases hq with e|e
    · exact absurd e (by decide)
    · exact absurd e.1 (by decide)
  have nz : q.1 - p.1 = 0 → q.2 - p.2 ≠ 0 := by omega
  have nz' : q.2 - p.2 = 0 → q.1 - p.1 ≠ 0 := by omega
  unfold Rect at P Q
  simp only [Side,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · refine ⟨?_,?_⟩
    · intro e
      apply hd
      dsimp only [diff,cr] at e
      linarith only [e]
    intro ne na v
    have hbox : Box k q := hq.resolve_left ne
    rcases hp with rfl|hh
    · have ht := (he rfl).resolve_left ne
      apply (not_lt_of_ge v.1)
      apply mul_pos_of_neg_of_neg <;> dsimp only [orient,cr] <;>
        linarith only [ht,hbox.1,hbox.2.2.1]
    · exact (short_edge hh.1 hbox.1 hd).2 ne na v
  · refine ⟨?_, fun _ _ v => (mul_pos p₁ q₁).not_ge v.2⟩
    intro e
    apply narrow (t := k-4) (by omega) (by omega) nz
    dsimp only [diff,cr] at e
    linarith only [e]
  · refine ⟨?_, fun _ _ v => (mul_pos p₂ q₂).not_ge v.2⟩
    intro e
    apply narrow (t := k-3) (x := -(q.2 - p.2)) (y := q.1-p.1)
      (by omega) (by omega) (by omega)
    dsimp only [diff,cr] at e
    linarith only [e]
  · refine ⟨?_, fun _ _ v => (mul_pos p₃ q₃).not_ge v.2⟩
    intro e
    apply hs
    dsimp only [diff,cr] at e
    linarith only [e]
  · refine ⟨?_, fun _ _ v => (mul_pos p₄ q₄).not_ge v.2⟩
    intro e
    apply narrow (t := k-3) (x := -(q.1 - p.1)) (y := q.2-p.2)
      (by omega) (by omega) (by omega)
    dsimp only [diff,cr] at e
    linarith only [e]
  · refine ⟨?_, fun _ ne v => (mul_pos (p₅ ne.symm) (q₅ qe)).not_ge v.2⟩
    intro e
    apply narrow (t := k-4) (by omega) (by omega) nz'
    dsimp only [diff,cr] at e
    linarith only [e]

/-- An edge may be horizontal or vertical. Only an edge leading
out of (2,3) is subject to a half-plane condition. -/
theorem boundary (k : ℤ) (hk : 6 ≤ k) (p q r s : Pt)
    (h : (r,s) ∈ Side k) (hn : p ≠ r)
    (mode : (p,q) ∈ Side k ∨ ((p = (2,3) ∨ Box k p) ∧
      (q = (4,4) ∨ Box k q) ∧ (p = (2,3) → q = (4,4) ∨ q.1+4 < 2*q.2) ∧
      q.2-p.2 ≠ 2*(q.1-p.1) ∧ q.2-p.2 ≠ -(q.1-p.1))) :
    Good p q r s := by
  rcases mode with a|⟨hp,hq,he,hd,hs⟩
  · exact frame_pairs k hk (List.mem_cons_of_mem _ a) h hn
  by_cases big : 8 ≤ k
  · exact variable_side big h hp hq he hd hs
  have empty : ∀ z, ¬ Box k z := by
    intro z hz
    unfold Box at hz
    omega
  obtain rfl := hp.resolve_right (empty p)
  obtain rfl := hq.resolve_right (empty q)
  exact frame_pairs k hk List.mem_cons_self h hn

end PocketFrame
