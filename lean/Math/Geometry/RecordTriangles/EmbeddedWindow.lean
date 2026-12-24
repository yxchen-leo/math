module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Geometry.RecordTriangles.EmbeddedMarks
public import Math.Geometry.RecordTriangles.WindowExpansion

/-!
# From embedded frames to the primitive point sum

The factor of four is kept explicit. The decomposition by vector
content counts integral frames before identifying rotations.
-/

@[expose] public section
namespace LatticeTriangles.Marks
open Finset Primitive Real
open scoped Classical
set_option autoImplicit false
variable {q : ℝ × ℝ → ℝ} {R : ℝ} {v : Vec} {g d f n : ℕ}

theorem scale_window (hq : Gauge q) (hg : 0 < g) :
    v ∈ nonzeroPoints q (R/g) ↔ times g v ∈ nonzeroPoints q R := by
  rw [mem_nonzero hq,mem_nonzero hq]
  have he : q (point (times g v)) = g * q (point v) := by
    simpa [times,point] using hq.2.1 g (by positivity) (point v)
  rw [he,le_div_iff₀ (by positivity : (0:ℝ)<g),mul_comm]
  simp [times,Prod.ext_iff,hg.ne']

theorem content_window (hq : Gauge q) (hg : 0 < g) :
    ((nonzeroPoints q R).filter fun v => content v = g).card =
      ((nonzeroPoints q (R/g)).filter fun v => Int.gcd v.1 v.2 = 1).card := by
  symm
  refine card_bij (fun v _ => times g v) ?_ ?_ ?_
  · intro v hv
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hv
    change content v = 1 at h₂
    exact mem_filter.mpr ⟨(scale_window hq hg).mp h₁,
      by rw [content_times,h₂,mul_one]⟩
  · exact fun _ _ _ _ e => times_inj (by positivity : (g:ℤ) ≠ 0) e
  · intro v hv
    obtain ⟨h₁,rfl⟩ := mem_filter.mp hv
    refine ⟨part v,mem_filter.mpr ⟨(scale_window hq hg).mpr ?_,?_⟩,content_part v⟩
    · rwa [content_part]
    · exact part_primitive (mem_nonzero hq |>.mp h₁).1

theorem embedded_window (hq : Gauge q) (R : ℝ) (hd : 0 < d) :
    ((embedded d (nonzeroPoints q R)).card:ℝ) / 4 =
      ∑ g ∈ d.divisors, (g:ℝ) * primitiveCount q (R/g) := by
  rw [embedded_by_content (fun v hv => ((mem_nonzero hq).mp hv).1) hd,
    Nat.cast_sum,sum_div]
  refine sum_congr rfl ?_
  intro g hg
  rw [Nat.cast_mul,content_window hq (Nat.pos_of_mem_divisors hg),primitiveCount,
    mul_div_assoc]

noncomputable def lifted (n f k : ℕ) (a : Circle) (d : ℕ) : Finset Frame :=
  embedded d (nonzeroPoints (Squares.gauge (Squares.turn (Squares.frames f) a))
    ((n:ℝ) / √((f:ℝ)*k)))

theorem lifted_count (hf : f ∣ Weight.splitPart (2*n)) (hn : 0 < n)
    (k : ℕ) (a : Circle) (hd : 0 < d) :
    ((lifted n f k a d).card:ℝ) / 4 =
      ∑ g ∈ d.divisors, Squares.markedBlock n f k g a := by
  have hw : (Squares.frames f).Nonempty := by
    simpa only [Squares.split_of_dvd hf (by omega)] using Squares.frames_nonempty f
  rw [lifted,embedded_window (Squares.valid (Squares.turn_nonempty hw a)) _ hd]
  refine sum_congr rfl ?_
  intro g _
  rw [Squares.markedBlock,Squares.radius]
  congr 2
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

end LatticeTriangles.Marks
end
