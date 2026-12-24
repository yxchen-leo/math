module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Geometry.RecordTriangles.WeightMain
public import Math.Geometry.RecordTriangles.UniformCutoff

/-!
# Lattice points in a homogeneous family of windows

The gauge of a union of squares is the least of the rotated maximum
norms. Only homogeneity and the circumradius bound are needed to
separate the primitive points. We first include the origin, for use
in the tiling argument.
-/

@[expose] public section
namespace LatticeTriangles.Primitive
open Real Finset
set_option autoImplicit false

def point (z : ℤ × ℤ) : ℝ × ℝ := (z.1,z.2)

def Gauge (q : ℝ × ℝ → ℝ) : Prop :=
  (∀ x, max |x.1| |x.2| ≤ √((2:ℕ):ℝ) * q x) ∧
  (∀ t : ℝ, 0 ≤ t → ∀ x : ℝ × ℝ, q (t*x.1,t*x.2) = t * q x) ∧
    ∀ x y, q x - q y ≤ √((2:ℕ):ℝ) * max |x.1 - y.1| |x.2 - y.2|

noncomputable def window (q : ℝ × ℝ → ℝ) (R : ℝ) : Finset (ℤ × ℤ) :=
  let b : ℤ := ⌊√((2:ℕ):ℝ) * R⌋₊
  ((Icc (-b) b) ×ˢ Icc (-b) b).filter fun z => q (point z) ≤ R

noncomputable def nonzeroPoints (q : ℝ × ℝ → ℝ) (R : ℝ) : Finset (ℤ × ℤ) :=
  (window q R).erase (0,0)

noncomputable def latticeCount (q : ℝ × ℝ → ℝ) (R : ℝ) : ℝ :=
  ((nonzeroPoints q R).card:ℝ) / 4

noncomputable def primitiveCount (q : ℝ × ℝ → ℝ) (R : ℝ) : ℝ :=
  (((nonzeroPoints q R).filter fun z => Int.gcd z.1 z.2 = 1).card:ℝ) / 4

variable {q : ℝ × ℝ → ℝ} {R : ℝ} {z : ℤ × ℤ}

theorem at_zero (hq : Gauge q) : q (0,0) = 0 := by
  simpa using hq.2.1 0 le_rfl (0,0)

theorem mem_window (hq : Gauge q) :
    z ∈ window q R ↔ q (point z) ≤ R := by
  unfold window
  rw [mem_filter,and_iff_right_of_imp]
  intro h
  have hb := (hq.1 (point z)).trans (mul_le_mul_of_nonneg_left h (sqrt_nonneg _))
  have inside : ∀ i : ℤ, |(i:ℝ)| ≤ √2 * R →
      i ∈ Icc (-(⌊√2 * R⌋₊:ℤ)) (⌊√2 * R⌋₊:ℤ) := by
    intro i hi
    have hh : i.natAbs ≤ ⌊√2 * R⌋₊ := by
      apply Nat.le_floor
      simpa using hi
    rw [mem_Icc]
    omega
  exact mem_product.mpr ⟨inside _ (le_trans (le_max_left _ _) hb),
    inside _ (le_trans (le_max_right _ _) hb)⟩

theorem mem_nonzero (hq : Gauge q) :
    z ∈ nonzeroPoints q R ↔ z ≠ (0,0) ∧ q (point z) ≤ R := by
  rw [nonzeroPoints,mem_erase,mem_window hq]

theorem gcd_le {z : ℤ × ℤ} {k : ℕ} (hz : z ∈ nonzeroPoints q R) (hk : k ∣ z.1.gcd z.2) :
    k ≤ ⌊√2 * R⌋₊ := by
  rw [nonzeroPoints,mem_erase,window,mem_filter,mem_product,mem_Icc,mem_Icc] at hz
  simp only [Nat.cast_ofNat] at hz
  rcases z with ⟨x,y⟩
  change (x,y) ≠ (0,0) ∧ _ at hz
  have hx : k ∣ x.natAbs := hk.trans (Nat.gcd_dvd_left _ _)
  have hy : k ∣ y.natAbs := hk.trans (Nat.gcd_dvd_right _ _)
  have hxy : ¬ (x = 0 ∧ y = 0) := fun h => hz.1 (Prod.ext h.1 h.2)
  by_cases h : x = 0
  · have h' := Nat.le_of_dvd (show 0 < y.natAbs by omega) hy
    omega
  · have h' := Nat.le_of_dvd (show 0 < x.natAbs by omega) hx
    omega

theorem small_empty (R : ℝ) (h : √2 * R < 1) : latticeCount q R = 0 := by
  have he : nonzeroPoints q R = ∅ := by
    apply eq_empty_of_forall_notMem
    intro z hz
    exact (not_le_of_gt h) (Nat.floor_pos.mp (gcd_le hz (one_dvd _)))
  simp [latticeCount,he]

theorem multiple_count (hq : Gauge q) (R : ℝ) {i : ℕ} (hi : 0 < i) :
    (nonzeroPoints q (R/i)).card =
      ((nonzeroPoints q R).filter fun z => i ∣ z.1.gcd z.2).card := by
  let φ := fun z : ℤ × ℤ => ((i:ℤ)*z.1,(i:ℤ)*z.2)
  have hn : (i:ℤ) ≠ 0 := by positivity
  have hm (z : ℤ × ℤ) : z ∈ nonzeroPoints q (R/i) ↔ φ z ∈ nonzeroPoints q R := by
    rw [mem_nonzero hq,mem_nonzero hq]
    have hqz : q (point (φ z)) = (i:ℝ) * q (point z) := by
      simpa [φ,point] using hq.2.1 i (by positivity) (point z)
    rw [hqz,le_div_iff₀ (by positivity : 0 < (i:ℝ)),mul_comm]
    simp [φ,Prod.ext_iff,hi.ne']
  refine card_bij (fun z _ => φ z) ?_ ?_ ?_
  · intro z hz
    exact mem_filter.mpr ⟨(hm z).mp hz,
      Int.dvd_gcd (dvd_mul_right _ _) (dvd_mul_right _ _)⟩
  · intro z _ w _ h
    apply Prod.ext
    · exact mul_left_cancel₀ hn (congrArg Prod.fst h)
    · exact mul_left_cancel₀ hn (congrArg Prod.snd h)
  · rintro ⟨x,y⟩ hz
    obtain ⟨hz,hg⟩ := mem_filter.mp hz
    have hx : (i:ℤ) ∣ x := Int.natCast_dvd.mpr (hg.trans (Nat.gcd_dvd_left _ _))
    have hy : (i:ℤ) ∣ y := Int.natCast_dvd.mpr (hg.trans (Nat.gcd_dvd_right _ _))
    obtain ⟨s,rfl⟩ := hx
    obtain ⟨t,rfl⟩ := hy
    exact ⟨(s,t),(hm (s,t)).mpr hz,rfl⟩

end LatticeTriangles.Primitive
