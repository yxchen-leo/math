module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Geometry.RecordTriangles.PolygonPeriod

/-!
# Two identities for the primitive polygon count

Partitioning by exact content gives a recurrence on smaller radii.
Testing divisibility of the content gives the Möbius sum.
-/

@[expose] public section
namespace LatticeTriangles.Sieve
open Finset Marks ArithmeticFunction OMA.R_oeis_a372916_R1_H2_R1
open scoped ArithmeticFunction.Moebius
set_option autoImplicit false
variable {p n k : ℕ} {z w : ℕ × ℕ}

def dilate (k : ℕ) (z : ℕ × ℕ) := (k*z.1,k*z.2)
def common (z : ℕ × ℕ) := z.1.gcd z.2

theorem dilation (hk : 0 < k) :
    dilate k z ∈ region p n ↔ z ∈ region p (n/k) := by
  rw [mem_region,mem_region,dilate]
  simp only [side_mul,Nat.mul_pos_iff_of_pos_left hk,Nat.le_div_iff_mul_le hk,mul_comm k
    (measureSide p z.1 z.2)]

theorem gcd_dilate (k : ℕ) (z : ℕ × ℕ) : common (dilate k z) = k*common z :=
  Nat.gcd_mul_left _ _ _

theorem dilate_inj (hk : 0 < k) : Function.Injective (dilate k) := by
  intro v w h
  exact Prod.ext (Nat.eq_of_mul_eq_mul_left hk (Prod.mk.inj h).1)
    (Nat.eq_of_mul_eq_mul_left hk (Prod.mk.inj h).2)

theorem unscale (_hk : 0 < k) (h : k ∣ common z) :
    dilate k (z.1/k,z.2/k) = z :=
  Prod.ext (Nat.mul_div_cancel' (h.trans (Nat.gcd_dvd_left _ _)))
    (Nat.mul_div_cancel' (h.trans (Nat.gcd_dvd_right _ _)))

theorem common_range (h : z ∈ region p n) : common z ∈ Icc 1 n := by
  obtain ⟨hx,hy⟩ := mem_region.mp h
  exact mem_Icc.mpr ⟨Nat.gcd_pos_of_pos_left _ hx,(Nat.le_of_dvd hx
    (Nat.gcd_dvd_left _ _)).trans ((side_bounds p _ _).1.trans hy)⟩

theorem common_count (hk : 0 < k) (p n : ℕ) :
    ((region p n).filter (fun z => common z = k)).card = J p (n/k) := by
  change _ = (quarter p (n/k)).card
  symm
  refine card_bij (fun z _ => dilate k z) ?_ ?_ ?_
  · intro z hz
    obtain ⟨hx,hc,hy⟩ := mem_quarter.mp hz
    have h : common z = 1 := hc
    exact mem_filter.mpr ⟨(dilation hk).mpr (mem_region.mpr ⟨hx,hy⟩),
      by rw [gcd_dilate,h,mul_one]⟩
  · exact fun _ _ _ _ e => dilate_inj hk e
  · intro z hz
    obtain ⟨h,hc⟩ := mem_filter.mp hz
    have he := unscale hk (dvd_of_eq hc.symm)
    have hw := mem_region.mp ((dilation hk).mp (he.symm ▸ h : dilate k (z.1/k,z.2/k) ∈ region p n))
    refine ⟨_,mem_quarter.mpr ⟨hw.1,?_,hw.2⟩,he⟩
    apply Nat.eq_of_mul_eq_mul_left hk
    change k*common _ = _
    rw [← gcd_dilate,he,hc,mul_one]

theorem total_sum (p n : ℕ) : total p n = ∑ i ∈ Icc 1 n, J p (n/i) := by
  have h : Set.MapsTo common ↑(region p n) ↑(Icc 1 n) := fun _ hx => common_range hx
  rw [total,card_eq_sum_card_fiberwise h]
  exact sum_congr rfl fun _ hi => common_count (mem_Icc.mp hi).1 p n

theorem multiple_count (hk : 0 < k) (p n : ℕ) :
    ((region p n).filter (fun z => k ∣ common z)).card = total p (n/k) := by
  symm
  refine card_bij (fun z _ => dilate k z) ?_ ?_ ?_
  · intro z hz
    exact mem_filter.mpr ⟨(dilation hk).mpr hz,by rw [gcd_dilate];exact dvd_mul_right _ _⟩
  · exact fun _ _ _ _ e => dilate_inj hk e
  · intro z hz
    obtain ⟨h,hc⟩ := mem_filter.mp hz
    have he := unscale hk hc
    exact ⟨_,(dilation hk).mp (he.symm ▸ h : dilate k (z.1/k,z.2/k) ∈ region p n),he⟩

theorem primitive_id (hz : z ∈ region p n) :
    (∑ i ∈ Icc 1 n, if i ∣ common z then (μ i:ℝ) else 0) =
      if common z = 1 then 1 else 0 := by
  have h := mem_Icc.mp (common_range hz)
  have he : (Icc 1 n).filter (fun i => i ∣ common z) = (common z).divisors := by
    ext i
    rw [mem_filter,mem_Icc,Nat.mem_divisors]
    exact ⟨fun hi => ⟨hi.2,by omega⟩,fun hi =>
      ⟨⟨Nat.pos_of_dvd_of_pos hi.1 h.1,(Nat.le_of_dvd h.1 hi.1).trans h.2⟩,hi.1⟩⟩
  rw [← sum_filter,he,moebius_total]

theorem primitive_sum (p n : ℕ) :
    (J p n:ℝ) = ∑ i ∈ Icc 1 n, (μ i:ℝ) * total p (n/i) := by
  have he : quarter p n = (region p n).filter (fun z => common z = 1) := by
    ext z
    rw [mem_quarter,mem_filter,mem_region]
    unfold common Nat.Coprime
    tauto
  have h : (J p n:ℝ) = ∑ z ∈ region p n, if common z = 1 then (1:ℝ) else 0 := by
    rw [← sum_filter,← he,sum_const,nsmul_eq_mul,mul_one]
    rfl
  rw [h,sum_congr rfl (fun _ hz => (primitive_id hz).symm),sum_comm]
  refine sum_congr rfl ?_
  intro i hi
  rw [← sum_filter,sum_const,nsmul_eq_mul,multiple_count (mem_Icc.mp hi).1,mul_comm]

end LatticeTriangles.Sieve
end
