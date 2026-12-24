module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Geometry.RecordTriangles.FreeCorrection
public import Math.Geometry.RecordTriangles.EmbeddedWindow

/-!
# Belonging to a square after a Gaussian multiplication

The angle and the change in radius both come from the same multiplier.
This identification is on integer vectors, before passage to area.
-/

@[expose] public section
namespace LatticeTriangles.Marks
open Finset Primitive Real Squares Weight
open scoped Classical
set_option autoImplicit false
variable {a b : GI} {d n f : ℕ} {v : Vec} {r : Frame}

noncomputable def phase (a : GI) := unitDirection (asComplex (xy a))

theorem realize_mul (a b : GI) :
    asComplex (xy (a*b)) = asComplex (xy a) * asComplex (xy b) := by
  rw [← asComplex_mul]
  congr 1
  ext <;> simp [xy,gaussianProd]
  ring

theorem phase_mul (ha : 0 < N a) (hb : 0 < N b) :
    phase (a*b) = phase a * phase b := by
  rw [phase,realize_mul,unitDirection_mul (shell_ne ha (shell_iff.mpr rfl))
    (shell_ne hb (shell_iff.mpr rfl))]
  rfl

theorem realize_stretch (ha : 0 < N a) (v : Vec) :
    asComplex (stretch a v) =
      √(N a:ℝ) • rotation (phase a) (embed (point v)) := by
  have h : xy a ∈ shells (N a) := shell_iff.mpr rfl
  have ht := shell_ne ha h
  have hs : √(N a:ℝ) = ‖asComplex (xy a)‖ := by
    rw [← shell_norm h, Real.sqrt_sq (norm_nonneg _)]
  have he : embed (point v) = asComplex v := rfl
  have hn : (‖asComplex (xy a)‖:ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr ht
  rw [stretch,realize_mul,xy_num,hs,he,rotation_apply,Complex.real_smul]
  have hu : (phase a:ℂ) = asComplex (xy a) / ↑‖asComplex (xy a)‖ := by
    simp [phase,unitDirection,ht]
  rw [hu]
  field_simp

theorem realize_box (n : ℕ) (v : Vec) :
    Marks.box n v ↔ Squares.box (asComplex v) ≤ n := by
  rw [Marks.box,Squares.box,max_le_iff]
  simp only [asComplex]
  norm_cast

theorem stretch_box (ha : 0 < N a) :
    Marks.box n (stretch a v) ↔
      Squares.box (rotation (phase a) (embed (point v))) ≤ (n:ℝ) / √(N a:ℝ) := by
  have hp : 0 < √(N a:ℝ) := by positivity
  rw [realize_box,realize_stretch ha,le_div_iff₀ hp,Squares.box,
    Complex.smul_re,Complex.smul_im,smul_eq_mul,smul_eq_mul,abs_mul,abs_mul,
    abs_of_nonneg hp.le,← mul_max_of_nonneg _ _ hp.le,mul_comm]
  rfl

theorem phase_iff {z : Circle} :
    z ∈ frames f ↔ ∃ a, N a = f ∧ phase a = z := by
  rw [frames,mem_image]
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact ⟨num w,shell_iff.mp hw,rfl⟩
  · rintro ⟨a,ha,rfl⟩
    exact ⟨xy a,shell_iff.mpr ha,rfl⟩

theorem rotated_box (hf : 0 < f) (hs : (frames f).Nonempty) (hb : 0 < N b) :
    gauge (turn (frames f) (phase b)) (point v) ≤ (n:ℝ) / √((f:ℝ)*N b) ↔
      ∃ a, N a = f ∧ Marks.box n (stretch (a*b) v) := by
  have h (a : GI) (ha : N a = f) :
      Marks.box n (stretch (a*b) v) ↔
        Squares.box (rotation (phase a * phase b) (embed (point v))) ≤
          (n:ℝ) / √((f:ℝ)*N b) := by
    have ha' : 0 < N a := by rw [ha]; exact hf
    rw [stretch_box (by rw [N_mul];exact mul_pos ha' hb),phase_mul ha' hb,
      N_mul,ha,Nat.cast_mul]
  constructor
  · intro hx
    obtain ⟨z,hz,he⟩ := attained (turn_nonempty hs (phase b)) (point v)
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
    obtain ⟨a,ha,rfl⟩ := phase_iff.mp hu
    exact ⟨a,ha,(h a ha).mpr (he ▸ hx)⟩
  · rintro ⟨a,ha,hx⟩
    have hu := phase_iff.mpr (show ∃ c, N c = f ∧ phase c = phase a from ⟨a,ha,rfl⟩)
    exact (gauge_le (mem_image_of_mem (fun u => u*phase b) hu) _).trans ((h a ha).mp hx)

end LatticeTriangles.Marks
end
