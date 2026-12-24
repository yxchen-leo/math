module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Geometry.RecordTriangles.NormFrames
public import Math.Geometry.RecordTriangles.MarkedEstimate

/-!
# The windows in the marked-vector estimate

Multiplication by one unit complex number changes the orientation of
each frame together. It does not change the area, even though the
primitive lattice point count at a given radius may change.
-/

@[expose] public section
namespace LatticeTriangles.Squares

open Real Finset Primitive Weight
open scoped Classical
set_option autoImplicit false

variable {U : Finset Circle} {f n : ℕ}

theorem split_of_dvd (hf : f ∣ splitPart n) (hn : 0 < n) : splitPart f = f := by
  have hfp := Nat.pos_of_dvd_of_pos hf (split_pos hn)
  have hc : core f = 1 := by
    by_contra h
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd h
    by_cases e : p % 4 = 1
    · exact hp.coprime_iff_not_dvd.mp ((prime_away hp f).1 e) hd
    · exact hp.coprime_iff_not_dvd.mp ((prime_away hp n).2 e)
        (dvd_trans hd (dvd_trans (core_dvd hfp) hf))
  simpa [hc] using parts hfp

theorem area_of_dvd (hf : f ∣ splitPart n) (hn : 0 < n) :
    splitArea f = area (gauge (frames f)) := by
  rw [splitArea, split_of_dvd hf hn]

noncomputable def turn (U : Finset Circle) (a : Circle) : Finset Circle :=
  U.image (fun u => u*a)

theorem turn_nonempty (hu : U.Nonempty) (a : Circle) : (turn U a).Nonempty :=
  hu.image _

theorem turn_area (hu : U.Nonempty) (a : Circle) :
    area (gauge (turn U a)) = area (gauge U) := by
  have ha := turn_nonempty hu a
  apply le_antisymm
  · apply frame_comparison ha hu a⁻¹
    intro v hv
    obtain ⟨u,h,rfl⟩ := mem_image.mp hv
    simpa using h
  · apply frame_comparison hu ha a
    intro u h
    exact mem_image_of_mem _ h

theorem turned_discrepancy (hf : f ∣ splitPart n) (hn : 0 < n)
    (a : Circle) {R : ℝ} (hr : 0 < R) :
    |primitiveCount (gauge (turn (frames f) a)) R - splitArea f * R^2 / zetaTwo| ≤
      R * (7+3*log (max 1 R)) := by
  have h : (frames f).Nonempty := by
    simpa only [split_of_dvd hf hn] using frames_nonempty f
  rw [area_of_dvd hf hn, ← turn_area h a]
  exact primitive_discrepancy (turn_nonempty h a) hr

end LatticeTriangles.Squares

namespace LatticeTriangles
open Squares OMA.S_oeis_a372916

/-- The area input is now explicit. Three separate comparisons remain. -/
theorem records_of_windows (hM : MarkedEstimate splitArea)
    (hg : DirectionEstimate) (hs : PreciseSieve) : RecordConjectures :=
  records_of_marked splitArea_admissible hM hg hs

end LatticeTriangles
end
