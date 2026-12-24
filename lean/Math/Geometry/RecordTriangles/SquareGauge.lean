module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Geometry.RecordTriangles.WindowArea
public import Mathlib.Analysis.Complex.Isometry
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Unions of any finite collection of rotated squares

An element u of the circle records the frame in which the square is
axis parallel. Thus the square in the original plane is rotated by
the inverse of u.
-/

@[expose] public section
namespace LatticeTriangles.Squares

open Real Finset Primitive
set_option autoImplicit false

noncomputable def embed (x : ℝ × ℝ) : ℂ := Complex.measurableEquivRealProd.symm x

noncomputable def box (z : ℂ) : ℝ := max |z.re| |z.im|

noncomputable def gauge (U : Finset Circle) (x : ℝ × ℝ) : ℝ :=
  if h : U.Nonempty then U.inf' h (fun u => box (rotation u (embed x)))
  else box (embed x)

variable {U : Finset Circle}

theorem box_bounds (z : ℂ) : box z ≤ ‖z‖ ∧ ‖z‖ ≤ √2 * box z := by
  refine ⟨max_le (Complex.abs_re_le_norm _) (Complex.abs_im_le_norm _),?_⟩
  have hn : 0 ≤ box z := le_trans (abs_nonneg _) (le_max_left _ _)
  have h1 : z.re^2 ≤ (box z)^2 := by
    simpa [box] using pow_le_pow_left₀ (abs_nonneg z.re) (le_max_left |z.re| |z.im|) 2
  have h2 : z.im^2 ≤ (box z)^2 := by
    simpa [box] using pow_le_pow_left₀ (abs_nonneg z.im) (le_max_right |z.re| |z.im|) 2
  have hs : ‖z‖^2 ≤ (√2 * box z)^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply,mul_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    nlinarith
  exact le_of_sq_le_sq hs (by positivity)

theorem box_sub (z w : ℂ) : box z - box w ≤ ‖z-w‖ := by
  apply sub_le_iff_le_add.mpr
  refine max_le ?_ ?_
  · have h := abs_sub_abs_le_abs_sub z.re w.re
    have hz := Complex.abs_re_le_norm (z-w)
    rw [Complex.sub_re] at hz
    have hw : |w.re| ≤ box w := le_max_left _ _
    linarith
  · have h := abs_sub_abs_le_abs_sub z.im w.im
    have hz := Complex.abs_im_le_norm (z-w)
    rw [Complex.sub_im] at hz
    have hw : |w.im| ≤ box w := le_max_right _ _
    linarith

theorem attained (h : U.Nonempty) (x : ℝ × ℝ) :
    ∃ u ∈ U, gauge U x = box (rotation u (embed x)) := by
  rw [gauge,dite_eq_left h]
  exact exists_mem_eq_inf' _ _

theorem gauge_le {u : Circle} (hu : u ∈ U) (x : ℝ × ℝ) :
    gauge U x ≤ box (rotation u (embed x)) := by
  rw [gauge,dite_eq_left (show U.Nonempty from ⟨u,hu⟩)]
  exact inf'_le _ hu

theorem bound (h : U.Nonempty) (x : ℝ × ℝ) : ‖embed x‖ ≤ √2 * gauge U x := by
  obtain ⟨u,_,he⟩ := attained h x
  rw [he]
  simpa only [LinearIsometryEquiv.norm_map] using
    (box_bounds (rotation u (embed x))).2

theorem scale (h : U.Nonempty) {t : ℝ} (ht : 0 ≤ t) (x : ℝ × ℝ) :
    gauge U (t*x.1,t*x.2) = t * gauge U x := by
  have he (u : Circle) : box (rotation u (embed (t*x.1,t*x.2))) =
      t * box (rotation u (embed x)) := by
    have h1 : embed (t*x.1,t*x.2) = t • embed x := by
      apply Complex.ext <;> simp [embed]
    rw [h1,map_smul,box,box,Complex.smul_re,Complex.smul_im,smul_eq_mul,smul_eq_mul,
      abs_mul,abs_mul,abs_of_nonneg ht,mul_max_of_nonneg _ _ ht]
  apply le_antisymm
  · obtain ⟨u,hu,hu'⟩ := attained h x
    rw [hu',← he]
    exact gauge_le hu _
  · obtain ⟨u,hu,hu'⟩ := attained h (t*x.1,t*x.2)
    rw [hu',he]
    exact mul_le_mul_of_nonneg_left (gauge_le hu x) ht

theorem valid (h : U.Nonempty) : Gauge (gauge U) := by
  refine ⟨fun x => (box_bounds (embed x)).1.trans (bound h x),
    fun _ ht x => scale h ht x,?_⟩
  intro x y
  obtain ⟨u,hu,he⟩ := attained h y
  rw [he]
  have hx := box_sub (rotation u (embed x)) (rotation u (embed y))
  rw [← map_sub,LinearIsometryEquiv.norm_map] at hx
  refine le_trans (b := ‖embed x - embed y‖) (by linarith only [gauge_le hu x,hx]) ?_
  simpa only [Nat.cast_ofNat,box,embed,Complex.measurableEquivRealProd_symm_apply,Complex.sub_re,Complex.sub_im]
    using (box_bounds (embed x - embed y)).2

end LatticeTriangles.Squares
