module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Geometry.RecordTriangles.FrameBasics

/-!
# From a longest marked edge to a grid shape

Translating a triangle on the integer grid gives a frame. Conversely
we first reflect axes to place the marked edge in the first quadrant.
The longest-edge theorem bounds both coordinate spans, so translating
the two minima to zero realizes the label on the prescribed grid.
-/

@[expose] public section
namespace LatticeTriangles.Marks
open OMA.S_oeis_a372916
set_option autoImplicit false
variable {n : ℕ} {v w : Vec} {l : Label}

def edge (p q : GridPoint n) : Vec :=
  ((q.1.val:ℤ)-p.1.val,(q.2.val:ℤ)-p.2.val)

theorem edge_box (p q : GridPoint n) : box n (edge p q) := by
  simp only [box,edge,abs_le]
  omega

theorem edge_len (p q : GridPoint n) : len (edge p q) = squaredLength p q := by
  rw [length_comm]
  rfl

theorem edge_key (p q r : GridPoint n) : key (edge p q) (edge p r) =
    (squaredLength p q,squaredLength p r,squaredLength q r) := by
  have h : edge p q - edge p r = edge r q := by
    ext <;> simp [edge]
  rw [key,h,edge_len,edge_len,edge_len,length_comm r q]

theorem available_of_label (hn : 0 < n) (h : l ∈ orientedLabels n) : Available n l := by
  rcases l with ⟨s,t,u⟩
  obtain ⟨⟨p,q,r,ha,rfl,rfl,rfl⟩,ht,hu⟩ := (realized_iff hn).mp h
  exact orient (v := edge p q) (w := edge p r) ha (edge_box p q) (edge_key p q r) ⟨ht,hu⟩ hn

theorem reflect (v w : Vec) :
    ∃ a b : Vec, a = (|v.1|,|v.2|) ∧
      (det a b).natAbs = (det v w).natAbs ∧ key a b = key v w := by
  refine ⟨(|v.1|,|v.2|),(if 0 ≤ v.1 then w.1 else -w.1,
    if 0 ≤ v.2 then w.2 else -w.2),rfl,?_⟩
  rw [key_iff]
  have e (a : ℤ) : |a| = if 0 ≤ a then a else -a := by
    split
    · exact abs_of_nonneg ‹_›
    · exact abs_of_neg (lt_of_not_ge ‹_›)
  by_cases h₁ : 0 ≤ v.1 <;> by_cases h₂ : 0 ≤ v.2 <;> simp [e,h₁,h₂,det,inner,size]
  all_goals omega

theorem translate_axis {a x : ℤ} (ha : 0 ≤ a) (hb : a ≤ n) (hx : a-n ≤ x)
    (hy : x ≤ n) :
    ∃ p q r : Fin (n+1), (q.val:ℤ)-p.val = a ∧ (r.val:ℤ)-p.val = x := by
  let m := max 0 (-x)
  refine ⟨⟨m.toNat,by omega⟩,⟨(a+m).toNat,by omega⟩,⟨(x+m).toNat,by omega⟩,?_⟩
  dsimp [m]
  omega

theorem grid_of_frame (hn : 0 < n) (hd : (det v w).natAbs = 2*n)
    (hb : box n v) (hc : charged (key v w)) : key v w ∈ orientedLabels n := by
  obtain ⟨a,b,ha,he,hh⟩ := reflect v w
  rw [← hh] at hc ⊢
  obtain ⟨h₁,h₂⟩ := charged_iff.mp hc
  have hb' : 0 ≤ a.1 ∧ 0 ≤ a.2 ∧ a.1 ≤ n ∧ a.2 ≤ n := by
    rw [ha]
    exact ⟨abs_nonneg _,abs_nonneg _,hb⟩
  have hl : |det a b| ≤ 2*(n:ℤ) := by rw [abs_le]; omega
  obtain ⟨x₁,x₂,y₁,y₂⟩ := box_of_longest (by omega : 0 < (n:ℤ)) hb'.1 hb'.2.1
    hb'.2.2.1 hb'.2.2.2 hl h₁ h₂.le
  obtain ⟨p₁,q₁,r₁,u₁,v₁⟩ := translate_axis hb'.1 hb'.2.2.1 x₁ x₂
  obtain ⟨p₂,q₂,r₂,u₂,v₂⟩ := translate_axis hb'.2.1 hb'.2.2.2 y₁ y₂
  let p : GridPoint n := (p₁,p₂)
  let q : GridPoint n := (q₁,q₂)
  let r : GridPoint n := (r₁,r₂)
  have hp : edge p q = a := Prod.ext u₁ u₂
  have hq : edge p r = b := Prod.ext v₁ v₂
  have ht : twiceArea p q r = 2*n := by
    change (det (edge p q) (edge p r)).natAbs = _
    rw [hp,hq,he,hd]
  have e := edge_key p q r
  rw [hp,hq] at e
  rw [e] at hc ⊢
  exact (realized_iff hn).mpr ⟨⟨p,q,r,ht,rfl,rfl,rfl⟩,hc⟩

theorem edge_classification (hn : 0 < n) :
    l ∈ orientedLabels n ↔ Available n l ∧ charged l := by
  constructor
  · exact fun h => ⟨available_of_label hn h,(label_iff.mp h).2⟩
  · rintro ⟨⟨v,w,h,hb,rfl⟩,hc⟩
    exact grid_of_frame hn (by rw [h.1,Int.natAbs_natCast]) hb hc

end LatticeTriangles.Marks
end
