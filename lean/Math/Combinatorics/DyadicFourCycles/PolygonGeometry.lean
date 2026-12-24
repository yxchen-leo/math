module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Combinatorics.DyadicFourCycles.PolygonWidth
public import Math.Combinatorics.DyadicFourCycles.PolygonThreshold
public import Math.Combinatorics.DyadicFourCycles.LineGeometry

/-!
# A threshold for the geometric objectives

The polygon value uses the distance between actual sites at step r.
Below the threshold it exceeds the objective of every nonconstant
line placement. From the threshold on, a line using exactly the
six equally spaced levels 0, 1/5, …, 1 strictly improves on it.
-/

@[expose] public section
noncomputable section
open scoped CycleComparison.Numerals RealInnerProductSpace
open Real Set MeasureTheory ProbabilityTheory
namespace CycleComparison.Polygon
set_option autoImplicit false
variable {m r : ℕ}

open CycleComparison.Line

/-- Demand minus the cost of m longest admissible steps, per unit Gaussian width. -/
def geometricValue (m r : ℕ) : ℝ :=
  ((∑ i ∈ Finset.range m, ‖vertex m i - vertex m (i+m)‖) -
    m * ‖vertex m r - vertex m 0‖) / gaussianWidth m

theorem geometric_eq (hm : 2 ≤ m) (hr : r ≤ m) :
    geometricValue m r = coefficient m r := by
  obtain ⟨_,_,c,hub,⟨i,j,hij,hjr,hc⟩,he⟩ := normalized_objective hm hr
  have ha : ‖vertex m r - vertex m 0‖ = 2 * Real.sin (r*π/(2*m)) := by
    simpa only [zero_add] using chord hm 0 hr
  have eq : ‖vertex m r - vertex m 0‖ = c :=
    le_antisymm (hub 0 r (Nat.zero_le _) (by omega))
      (hc ▸ ha ▸ (wire_bound hm hr).1 i j hij hjr)
  rw [geometricValue,eq,he]

theorem six_levels (hr : 0 < r) (hm : 8*r < m) :
    Set.range (folded m r 5) = (fun j : ℕ => (j:ℝ)/5) '' Set.Iic 5 := by
  ext y
  constructor
  · rintro ⟨i,rfl⟩
    let j := level r 5 (i%m)
    have hj : j ≤ 5 := min_le_left _ _
    rw [folded]
    split
    · refine ⟨j,hj,?_⟩
      simp only [stair,Nat.cast_ofNat,j]
    · refine ⟨5-j,show 5-j ≤ 5 by omega,?_⟩
      change ((↑(5-j:ℕ):ℝ) / 5) = _
      rw [Nat.cast_sub hj, stair]
      simp only [Nat.cast_ofNat,j]
      ring
  · rintro ⟨j,hj,rfl⟩
    change j ≤ 5 at hj
    have h : j*r < m := lt_of_le_of_lt (Nat.mul_le_mul_right r (by omega)) hm
    have he : level r 5 (j*r) = j := by
      unfold level
      rw [show j*r+r-1=(r-1)+j*r by omega,Nat.add_mul_div_right _ _ hr,
        Nat.div_eq_of_lt (show r-1 < r by omega),zero_add,min_eq_right hj]
    exact ⟨j*r,by simp [folded,Nat.div_eq_of_lt h,Nat.mod_eq_of_lt h,stair,he]⟩

theorem six_line (hr : 0 < r) (hm : 8*r < m) :
    ∃ p : ℕ → ℝ, Placed m r p 0 1 (1/5) ∧ 0 < lineWidth m p ∧
      Set.range p = (fun j : ℕ => (j:ℝ)/5) '' Set.Iic 5 ∧
      (distanceSum m p - m*(1/5))/lineWidth m p = value m r 5 := by
  have hl : allowed m r 5 := by
    unfold allowed
    norm_num
    omega
  obtain ⟨hp,he⟩ := admissible hr (by omega) hl
  have hs : Placed m r (folded m r 5) 0 1 (1/(↑(5:ℕ):ℝ)) :=
    ⟨hp.period,hp.unit,hp.lo,hp.hi,hp.steps,⟨0,1,by omega,by omega,he⟩⟩
  have hw : lineWidth m (folded m r 5) = 1 := by rw [width_eq_range hs,sub_zero]
  refine ⟨_,by simpa using hs,by rw [hw]; norm_num,six_levels hr hm,?_⟩
  rw [hw,div_one]
  simpa using folded_value (k:=2) hr hl

/-- The transition compares Gaussian widths of actual placements on both sides. -/
theorem placement_threshold (hr : 0 < r) :
    ∃! M : ℕ, 8*r < M ∧ M ≤ 9*r ∧
      (∀ m, r < m → m < M → ∀ (p : ℕ → ℝ) (a b c : ℝ),
        Placed m r p a b c → 0 < lineWidth m p →
          (distanceSum m p - m*c) / lineWidth m p < geometricValue m r) ∧
      (∀ m, M ≤ m → ∃ p : ℕ → ℝ,
        Placed m r p 0 1 (1/5) ∧ 0 < lineWidth m p ∧
        Set.range p = (fun j : ℕ => (j:ℝ)/5) '' Set.Iic 5 ∧
        geometricValue m r < (distanceSum m p - m*(1/5)) / lineWidth m p) := by
  obtain ⟨M,⟨lo,hi,hp,hl⟩,_⟩ := threshold hr
  have early (m : ℕ) (hm : r < m) (hM : m < M) (p : ℕ → ℝ) (a b c : ℝ)
      (hx : Placed m r p a b c) (hw : 0 < lineWidth m p) :
      (distanceSum m p - m*c) / lineWidth m p < geometricValue m r := by
    obtain ⟨l,hmem,_,_,hu,_⟩ := line_geometry (show 2 ≤ m by omega) hr hm.le
    rw [geometric_eq (by omega) hm.le]
    exact (hu p a b c hx hw).trans_lt (hp m hm hM l ((allowed_iff hr).mpr hmem))
  have late (m : ℕ) (hM : M ≤ m) : ∃ p : ℕ → ℝ,
      Placed m r p 0 1 (1/5) ∧ 0 < lineWidth m p ∧
      Set.range p = (fun j : ℕ => (j:ℝ)/5) '' Set.Iic 5 ∧
      geometricValue m r < (distanceSum m p - m*(1/5)) / lineWidth m p := by
    obtain ⟨p,h,w,s,v⟩ := six_line hr (show 8*r < m by omega)
    exact ⟨p,h,w,s,by rw [geometric_eq (by omega) (by omega),v]; exact (hl m hM).2⟩
  refine ⟨M,⟨lo,hi,early,late⟩,?_⟩
  rintro N ⟨hn,_,e,l⟩
  rcases lt_trichotomy N M with h|h|h
  · obtain ⟨p,u,v,_,w⟩ := l N le_rfl
    exact False.elim (not_lt_of_ge (early N (by omega) h p 0 1 (1/5) u v).le w)
  · exact h
  · obtain ⟨p,u,v,_,w⟩ := late M le_rfl
    exact False.elim (not_lt_of_ge (e M (by omega) h p 0 1 (1/5) u v).le w)

end CycleComparison.Polygon
end
