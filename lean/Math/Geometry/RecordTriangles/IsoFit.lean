module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Geometry.RecordTriangles.IsoData

/-!
# Fitting the isosceles triangle in its prescribed box

The midpoint of the base is (max (a x) (b y), a y). Translating
by this vector realizes every proper norm divisor of n².
-/

@[expose] public section
namespace LatticeTriangles
open OMA.S_oeis_a372916
set_option autoImplicit false

variable {n i : ℕ}

private theorem span {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (x y : ℕ) :
    a*x+b*y ≤ a*b*(x^2+y^2) := by
  have hx : x ≤ x^2 := by nlinarith
  have hy : y ≤ y^2 := by nlinarith
  rw [mul_add]
  exact Nat.add_le_add
    (Nat.mul_le_mul (by nlinarith) hx)
    (Nat.mul_le_mul (by nlinarith) hy)

private theorem half_span {a b x y : ℕ} (hb : 0 < b) (hj : 1 < b^2*(x^2+y^2)) :
    2*(a*x) ≤ a*b*(x^2+y^2) := by
  suffices h : 2*x ≤ b*(x^2+y^2) by
    simpa only [mul_assoc, mul_left_comm, mul_comm] using Nat.mul_le_mul_left a h
  have h : x^2+y^2 ≤ b*(x^2+y^2) := by
    simpa using Nat.mul_le_mul_right (x^2+y^2) hb
  by_cases hx : x = 1
  · subst x
    by_cases hy : y = 0
    · subst y
      norm_num at hj ⊢
      by_contra! h'
      rw [show b = 1 by omega] at hj
      omega
    have : 0 < y^2 := pow_pos (Nat.pos_of_ne_zero hy) _
    omega
  have : 2*x ≤ x^2 := by
    rcases show x = 0 ∨ 2 ≤ x by omega with h0|h0
    · simp [h0]
    · nlinarith
  omega

private theorem place {a b x y : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hn : n = a*b*(x^2+y^2)) (hj : 1 < b^2*(x^2+y^2)) :
    ∃ p q r : GridPoint n, twiceArea p q r = 2*n ∧
      squaredLength p q = a^2*(x^2+y^2)+b^2*(x^2+y^2) ∧
      squaredLength p r = a^2*(x^2+y^2)+b^2*(x^2+y^2) ∧
      squaredLength q r = 4*(a^2*(x^2+y^2)) := by
  let h := max (a*x) (b*y)
  have hx : 2*(a*x) ≤ n := hn.symm ▸ half_span hb hj
  have hy : 2*(a*y) ≤ n := by
    rw [hn,add_comm (x^2)]
    exact half_span hb (by rw [add_comm (y^2)]; exact hj)
  have h₁ : a*x+b*y ≤ n := hn.symm ▸ span ha hb x y
  have h₂ : a*y+b*x ≤ n := by rw [hn,add_comm (x^2)]; exact span ha hb y x
  have h₃ : a*x ≤ h := le_max_left _ _
  have h₄ : b*y ≤ h := le_max_right _ _
  have hh : h+a*x ≤ n := by unfold h; omega
  let p : GridPoint n := (⟨h-b*y,by omega⟩,⟨a*y+b*x,by omega⟩)
  let q : GridPoint n := (⟨h-a*x,by omega⟩,⟨0,by omega⟩)
  let r : GridPoint n := (⟨h+a*x,by omega⟩,⟨2*(a*y),by omega⟩)
  refine ⟨p,q,r,?_,?_,?_,?_⟩
  · unfold twiceArea
    dsimp only [p,q,r]
    rw [Int.ofNat_sub h₄,Int.ofNat_sub h₃]
    have e : (↑h - ↑(a*x) - (↑h - ↑(b*y))) * ((↑(2*(a*y)) : ℤ) - ↑(a*y+b*x)) -
        ((↑(0:ℕ) : ℤ) - ↑(a*y+b*x)) * (↑(h+a*x) - (↑h - ↑(b*y))) = (↑(2*n) : ℤ) := by
      rw [hn]
      push_cast
      ring
    rw [e, Int.natAbs_natCast]
  all_goals
    apply Int.ofNat_inj.mp
    simp only [squaredLength,p,q,r, Nat.cast_add, Nat.cast_pow, Int.natAbs_sq,
      Int.ofNat_sub h₄,Int.ofNat_sub h₃]
    push_cast
    ring

/-- Every proper divisor of n² that is a sum of two squares admits a realization. -/
theorem realize_norm (hi : i ∈ normDivisors n) (hne : i ≠ n^2) :
    isoSides n i ∈ isosceles n := by
  obtain ⟨a,b,x,y,ha,hb,hi',hn⟩ := split_norm hi
  have hne0 := (Nat.mem_divisors.mp (Finset.mem_filter.mp hi).1).2
  have hp : 0 < n := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hne0
  have hi0 := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp (Finset.mem_filter.mp hi).1).1
    (show 0 < n^2 by positivity)
  have hm : n^2 = i*(b^2*(x^2+y^2)) := by rw [hn,hi']; ring
  have hj : 1 < b^2*(x^2+y^2) := by
    by_contra! h
    rcases show b^2*(x^2+y^2) = 0 ∨ b^2*(x^2+y^2) = 1 by omega with h|h
    · rw [h,mul_zero] at hm
      exact hne0 hm
    · rw [h,mul_one] at hm
      exact hne hm.symm
  obtain ⟨p,q,r,harea,hx,hy,hz⟩ := place ha hb hn hj
  refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(p,q,r),?_,?_⟩,?_⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp,harea⟩
  · change triangleSignature p q r = isoSides n i
    dsimp only [isoSides, triangleSignature]
    rw [Nat.div_eq_of_eq_mul_right hi0 hm,hi',hx,hy,hz]
  · unfold isoSides
    dsimp only
    rw [(List.mergeSort_perm _ _).nodup_iff]
    simp

end LatticeTriangles
