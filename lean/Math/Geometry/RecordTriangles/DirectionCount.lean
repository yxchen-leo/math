module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Geometry.RecordTriangles.DirectionQuarter

/-!
# Counting the marked frames above a direction polygon
-/

@[expose] public section
namespace LatticeTriangles.Marks
open Finset OMA.R_oeis_a372916_R1_H2_R1
set_option autoImplicit false
variable {g p n : ℕ} {v : Vec}

theorem primitive_polygon (p n : ℕ) :
    ((polygon p n).filter (fun v => content v = 1)).card = 4 * J p n := by
  have h (i : ℕ) (z : ℕ × ℕ) (hz : 0 < z.1) :
      orientVector i z ∈ (polygon p n).filter (fun v => content v = 1) ↔ z ∈ quarter p n := by
    rw [mem_filter,mem_polygon,oriented_cost,oriented_content,mem_quarter]
    exact ⟨fun e => ⟨hz,e.2,e.1.2⟩,fun e =>
      ⟨⟨primitive_ne (by rw [oriented_content];exact e.2.1),e.2.2⟩,e.2.1⟩⟩
  have he : 4 * J p n = (range 4 ×ˢ quarter p n).card := by rw [card_product,card_range];rfl
  rw [he]
  symm
  refine card_bij (fun e _ => orientVector e.1 e.2) ?_ ?_ ?_
  · intro e he
    have hz := (mem_product.mp he).2
    exact (h _ _ (mem_quarter.mp hz).1).mpr hz
  · intro e he f hf heq
    obtain ⟨hi,hz⟩ := mem_product.mp he
    obtain ⟨hj,hw⟩ := mem_product.mp hf
    have h' := oriented_inj (mem_range.mp hi) (mem_range.mp hj)
      (mem_quarter.mp hz).1 (mem_quarter.mp hw).1 heq
    exact Prod.ext h'.1 h'.2
  · intro v hv
    obtain ⟨i,hi,z,hz,rfl⟩ := oriented_cover (mem_polygon.mp (mem_filter.mp hv).1).1
    exact ⟨(i,z),mem_product.mpr ⟨mem_range.mpr hi,(h _ _ hz).mp hv⟩,rfl⟩

theorem edge_scale (p g : ℕ) (v : Vec) :
    edgeCost p (times g v) = g * edgeCost p v := by
  simp only [edgeCost,times,Int.natAbs_mul,Int.natAbs_natCast,side_mul]

theorem polygon_times (hg : 0 < g) :
    times g v ∈ polygon p n ↔ v ∈ polygon p (n/g) := by
  rw [mem_polygon,mem_polygon,edge_scale,Nat.le_div_iff_mul_le hg,mul_comm]
  simp [times,Prod.ext_iff,hg.ne']

theorem content_polygon (p n : ℕ) (hg : 0 < g) :
    ((polygon p n).filter (fun v => content v = g)).card = 4 * J p (n/g) := by
  rw [← primitive_polygon]
  symm
  refine card_bij (fun v _ => times g v) ?_ ?_ ?_
  · intro v hv
    obtain ⟨hv,he⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨(polygon_times hg).mpr hv,by rw [content_times,he,mul_one]⟩
  · exact fun _ _ _ _ e => times_inj (by positivity : (g:ℤ) ≠ 0) e
  · intro v hv
    obtain ⟨hmem,rfl⟩ := mem_filter.mp hv
    refine ⟨part v,mem_filter.mpr ⟨(polygon_times hg).mp ?_,?_⟩,content_part v⟩
    · rwa [content_part]
    · exact part_primitive (mem_polygon.mp hmem).1

def directed (p n : ℕ) := embedded (2*n/p) (polygon p n)

theorem directed_card (hn : 0 < n) (hp : p ∣ 2*n) : (directed p n).card = 4 * C p n := by
  have hd := quotient_pos (by omega : 0 < 2*n) hp
  rw [directed,embedded_by_content (fun _ hv => (mem_polygon.mp hv).1) hd,C,mul_sum]
  refine sum_congr rfl ?_
  intro g hg
  rw [content_polygon p n (Nat.pos_of_mem_divisors hg)]
  ring

theorem marked_card (hn : 0 < n) : (marked n).card = 4 * C 1 n := by
  have h : polygon 1 n = square n := by
    ext v
    simp only [polygon,mem_filter,and_iff_left_iff_imp]
    intro hv
    have h := (mem_square.mp hv).2
    rw [box,abs_le,abs_le] at h
    simp only [edgeCost,measureSide,ite_true,max_le_iff]
    omega
  simpa only [directed,Nat.div_one,h,marked] using directed_card hn (one_dvd (2*n))

end LatticeTriangles.Marks
end
