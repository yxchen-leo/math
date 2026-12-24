module

public import Math.Geometry.LobeTriangles.Center

/-!
# Strict lower bounds for the three central pivots

The partial elimination keeps the mixed coefficients in the convention
of the paper. The three entries below are the positive diagonal
coefficients left by completing two squares in order.
-/

@[expose] public section
noncomputable section
namespace Lobe.Dual.Center
open Set

def pivots (r : Form) : Prop :=
  let u := r.d.v-r.b.v*r.b.v/(4*r.a.v)
  let v := r.e.v-r.b.v*r.c.v/(2*r.a.v)
  let w := r.f.v-r.c.v*r.c.v/(4*r.a.v)
  5238/10000 < r.a.v ∧ 3853/10000 < u ∧ 107/10000 < w-v*v/(4*u)

def pivotTest (r : Form) : Bool :=
  let u := r.d-r.b*r.b/(4*r.a)
  let v := r.e-r.b*r.c/(2*r.a)
  let w := r.f-r.c*r.c/(4*r.a)
  V.lt (V.num 5238/V.num 10000) r.a &&
  V.lt (V.num 3853/V.num 10000) u &&
  V.lt (V.num 107/V.num 10000) (w-v*v/(4*u))

theorem pivot_sound {r : Form} (h : pivotTest r) : pivots r := by
  simp only [pivotTest,Bool.and_eq_true] at h
  simpa only [pivots,V.num_v,V.div_v,V.sub_v,V.mul_v,V.v4,V.v2,Nat.cast_ofNat]
    using And.intro (V.lt_of h.1.1) (And.intro (V.lt_of h.1.2) (V.lt_of h.2))

open Classical in
def fine (c : V) (x : ℝ) :=
  c.blur 12500000000000000000000000000000000000000000000
    (if |x-c.v| ≤ 1/8000 then x else c.v) (by
      intro _
      split
      · next h =>
        rw [abs_mul,abs_of_pos unitNpos]
        exact (mul_le_mul_of_nonneg_right h unitNpos.le).trans (by norm_num [unitN])
      · simp)

theorem fine_eq {c : V} {x : ℝ} (h : |x-c.v| ≤ 1/8000) : (fine c x).v = x := by
  simp only [fine,V.blur,ite_eq_left h]

def mark (k i : ℕ) := (2*V.num i+1-V.num k)/V.num 8000

theorem mark_eq (k i : ℕ) : (mark k i).v = (2*(i:ℝ)+1-k)/8000 := by
  simp only [mark,V.div_v,V.sub_v,V.add_v,V.mul_v,V.v2,V.one_v,V.num_v,Nat.cast_ofNat]

theorem fine_cover (k : ℕ) (x : ℝ) (hl : -(k:ℝ) ≤ 8000*x) (hr : 8000*x ≤ 16-(k:ℝ)) :
    ∃ i : ℕ, i < 8 ∧ (fine (mark k i) x).v = x := by
  let a := (8000*x+k)/2
  have hn : 0 ≤ a := by unfold a;linarith
  have hm : a ≤ 8 := by unfold a;linarith
  by_cases hc : a < 8
  · refine ⟨⌊a⌋₊, (Nat.floor_lt hn).mpr (by exact_mod_cast hc), fine_eq ?_⟩
    rw [mark_eq,abs_le]
    have he := Nat.floor_le hn
    have hf := Nat.lt_floor_add_one a
    have ha : 2*a = 8000*x+k := by unfold a;ring
    constructor <;> linarith
  refine ⟨7,by decide,fine_eq ?_⟩
  rw [mark_eq,abs_le]
  norm_num
  unfold a at hc
  constructor <;> linarith

def finePoint (u : ℝ × ℝ × ℝ) (i j k : ℕ) : Vec :=
  ⟨fine (mark 8 i) u.1,fine (mark 8 j) u.2.1,fine (mark 0 k) u.2.2⟩

def checkPlane (u : ℝ × ℝ × ℝ) (i : ℕ) :=
  upTo (fun j => upTo (fun k => pivotTest (whole (finePoint u i j k))) 8) 8

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 6000 in
theorem plane0 : ∀ u, checkPlane u 0 = true := by
  apply all_of_hardest
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 6000 in
theorem plane1 : ∀ u, checkPlane u 1 = true := by
  apply all_of_hardest
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 6000 in
theorem plane2 : ∀ u, checkPlane u 2 = true := by
  apply all_of_hardest
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 6000 in
theorem plane3 : ∀ u, checkPlane u 3 = true := by
  apply all_of_hardest
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 6000 in
theorem plane4 : ∀ u, checkPlane u 4 = true := by
  apply all_of_hardest
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 6000 in
theorem plane5 : ∀ u, checkPlane u 5 = true := by
  apply all_of_hardest
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 6000 in
theorem plane6 : ∀ u, checkPlane u 6 = true := by
  apply all_of_hardest
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 6000 in
theorem plane7 : ∀ u, checkPlane u 7 = true := by
  apply all_of_hardest
  decide +kernel

theorem checked_planes (u : ℝ × ℝ × ℝ) (i : ℕ) (hi : i < 8) : checkPlane u i = true := by
  interval_cases i
  · exact plane0 u
  · exact plane1 u
  · exact plane2 u
  · exact plane3 u
  · exact plane4 u
  · exact plane5 u
  · exact plane6 u
  · exact plane7 u

theorem central_pivots (x a y : ℝ) (hx : |x| ≤ 1/1000) (ha : |a| ≤ 1/1000)
    (h₁ : 0 ≤ y) (h₂ : y ≤ 2/1000) :
    ∃ p : Vec, p.x.v = x ∧ p.y.v = a ∧ p.z.v = y ∧ pivots (whole p) := by
  rw [abs_le] at hx ha
  obtain ⟨i,hi,ei⟩ := fine_cover 8 x (by norm_num; linarith) (by norm_num; linarith)
  obtain ⟨j,hj,ej⟩ := fine_cover 8 a (by norm_num; linarith) (by norm_num; linarith)
  obtain ⟨k,hk,ek⟩ := fine_cover 0 y (by norm_num; linarith) (by norm_num; linarith)
  have h := upTo_spec (upTo_spec (checked_planes (x,a,y) i hi) hj) hk
  exact ⟨finePoint (x,a,y) i j k,ei,ej,ek,pivot_sound h⟩

end Lobe.Dual.Center
end
