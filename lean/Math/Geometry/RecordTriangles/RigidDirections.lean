module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Geometry.RecordTriangles.KeepLabels

/-!
# Rigidity after removing conjugate overlaps

If the index has split part equal to the chosen prime, two equal
labels in the retained set can differ only by a Gaussian unit.
-/

@[expose] public section
namespace LatticeTriangles.Marks
open Finset Weight Inversion OMA.R_oeis_a372916_R1_H2_R1
open scoped Classical
set_option autoImplicit false
variable {p d n : ℕ} {x y a b : GI} {r s t : Frame}

theorem rational_factor_pair (hp : p.Prime) (ha : N a = p) (hx : N x = p) :
    a ∣ x ∨ star a ∣ x := by
  apply factor_norm (prime_of_N (ha.symm ▸ hp))
  rw [hx,← ha,N_val]
  exact dvd_mul_right _ _

theorem opposite_pair (hp : p.Prime) (ha : N a = p)
    (hx : N x = p) (hy : N y = p) (hc : IsCoprime x y) :
    a ∣ x ∧ star a ∣ y ∨ a ∣ y ∧ star a ∣ x := by
  rcases rational_factor_pair hp ha hx with h₁|h₁ <;>
    rcases rational_factor_pair hp ha hy with h₂|h₂
  · exact (hp.ne_one (ha.symm.trans (N_unit.mpr (hc.isUnit_of_dvd' h₁ h₂)))).elim
  · exact Or.inl ⟨h₁,h₂⟩
  · exact Or.inr ⟨h₂,h₁⟩
  · have he := N_unit.mpr (hc.isUnit_of_dvd' h₁ h₂)
    rw [N_star,ha] at he
    exact (hp.ne_one he).elim

theorem equal_factor (ha : 0 < N a) (hx : N x = N a) (hd : a ∣ x) :
    ∃ u, N u = 1 ∧ x = a*u := by
  obtain ⟨u,rfl⟩ := hd
  rw [N_mul] at hx
  exact ⟨u,Nat.eq_of_mul_eq_mul_left ha (hx.trans (mul_one _).symm),rfl⟩

theorem remove_opposite (hn : 0 < n) (ha : 0 < N a)
    (hx : N x = N a) (hy : N y = N a)
    (hd : a ∣ x) (hf : star a ∣ y) (hs : scaleBy y t ∈ marked n) :
    Removable n a (scaleBy x t) := by
  obtain ⟨u,hu,rfl⟩ := equal_factor ha hx hd
  obtain ⟨v,hv,rfl⟩ := equal_factor ((N_star _).symm ▸ ha : 0 < N (star a))
    (hy.trans (N_star _).symm) hf
  refine ⟨scaleBy u t,(scale_mul a u t).symm,?_⟩
  rw [mul_comm,← scale_mul,unit_marked hn hv] at hs
  rw [scale_mul,mul_comm,← scale_mul,unit_marked hn hu]
  exact hs

theorem common_label (hd : 0 < d) (hr : index r = d) (hs : index s = d)
    (he : tag r = tag s) :
    ∃ t x y, r = scaleBy x t ∧ s = scaleBy y t ∧ IsCoprime x y ∧ N x = N y ∧
      N x ∣ splitPart d := by
  have hi : index r ≠ 0 := by rw [hr];omega
  obtain ⟨t,x,y,rfl,rfl,hc⟩ := common_scale hi (ratio (hr.trans hs.symm) he hi)
  have h := index_factors (hr.trans hs.symm) hi
  have hm := divides_index (divides_self x t) hr
  have hu := common_split hc (Nat.pos_of_dvd_of_pos hm hd) h
  exact ⟨t,x,y,rfl,rfl,hc,h,(split_quotient hd hm hu).1⟩

theorem no_split_pair (hn : 0 < n) (hc : splitPart (2*n) = 1)
    (hr : r ∈ marked n) (hs : s ∈ marked n) (he : tag r = tag s) : Rotates r s := by
  obtain ⟨t,x,y,rfl,rfl,_,h,hf⟩ := common_label (by omega : 0 < 2*n)
    ((mem_marked hn).mp hr).2.1 ((mem_marked hn).mp hs).2.1 he
  rw [hc] at hf
  have hx := Nat.eq_one_of_dvd_one hf
  exact rotated_of_units hx (h.symm.trans hx) t

theorem rigid_keep (hn : 0 < n) (hp : Chosen p) (hc : splitPart (2*n) = p)
    (hr : r ∈ keep n (divisorAxis p)) (hs : s ∈ keep n (divisorAxis p))
    (he : tag r = tag s) : Rotates r s := by
  obtain ⟨hr,hr'⟩ := mem_keep.mp hr
  obtain ⟨hs,hs'⟩ := mem_keep.mp hs
  obtain ⟨t,x,y,rfl,rfl,hxy,h,hf⟩ := common_label (by omega : 0 < 2*n)
    ((mem_marked hn).mp hr).2.1 ((mem_marked hn).mp hs).2.1 he
  rw [hc] at hf
  have h₁ := (chosen_prime hp).1
  have ha := axis_norm hp
  rcases (Nat.dvd_prime h₁).mp hf with hx|hx
  · exact rotated_of_units hx (h.symm.trans hx) t
  have hy := h.symm.trans hx
  have hpos : 0 < N (divisorAxis p) := by rw [ha];exact h₁.pos
  rcases opposite_pair h₁ ha hx hy hxy with ⟨hd,hf⟩|⟨hd,hf⟩
  · exact (hr' (remove_opposite hn hpos (hx.trans ha.symm) (hy.trans ha.symm) hd hf hs)).elim
  · exact (hs' (remove_opposite hn hpos (hy.trans ha.symm) (hx.trans ha.symm) hd hf hr)).elim

end LatticeTriangles.Marks
end
