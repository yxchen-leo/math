module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Geometry.RecordTriangles.TriangularBasis

/-!
# Uniqueness of the triangular basis

The horizontal period is the least positive horizontal coordinate.
For this period the reduced coordinate of the second vector is unique.
-/

@[expose] public section
namespace LatticeTriangles.Marks
set_option autoImplicit false
variable {d a b c i j : ℕ} {r t : ℕ × ℕ} {p : Frame}

theorem horizontal_period (hc : 0 < c)
    (h : ((i:ℤ),0) ∈ lattice (triangular a b c)) : a ∣ i := by
  obtain ⟨u,v,h⟩ := h
  have e := congrArg Prod.snd h
  have e' := congrArg Prod.fst h
  simp only [comb,times,triangular,Prod.fst_add,Prod.snd_add,mul_zero,zero_add] at e e'
  have hv := (mul_eq_zero.mp e.symm).resolve_right (by positivity)
  rw [hv,zero_mul,add_zero,mul_comm] at e'
  exact_mod_cast (show (a:ℤ) ∣ i from ⟨u,e'⟩)

theorem height_standard (hr : r ∈ rows d) : 0 < d/r.1 := by
  have h := Nat.mem_divisors.mp (mem_rows.mp hr).1
  exact Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero h.2) h.1)
    (Nat.pos_of_mem_divisors (mem_rows.mp hr).1)

theorem standard_dvd (hr : r ∈ rows d)
    (he : lattice (standard d r) = lattice (standard d t)) :
    r.1 ∣ t.1 := by
  apply horizontal_period (b := r.2) (height_standard hr)
  change (standard d t).1 ∈ lattice (standard d r)
  rw [he]
  exact lattice_left _

theorem same_row (hc : 0 < c) (hb : b < a) (hj : j < a)
    (he : lattice (triangular a b c) = lattice (triangular a j c)) : b = j := by
  have h := lattice_right (triangular a j c)
  rw [← he] at h
  obtain ⟨u,v,h⟩ := h
  have e := congrArg Prod.snd h
  have e' := congrArg Prod.fst h
  simp only [comb,times,triangular,Prod.fst_add,Prod.snd_add,mul_zero,zero_add] at e e'
  have hv : v = 1 := by
    apply mul_right_cancel₀ (by positivity : (c:ℤ) ≠ 0)
    rw [← e,one_mul]
  rw [hv,one_mul] at e'
  have ha : 0 < (a:ℤ) := by omega
  have hu : u = 0 := by
    rcases lt_trichotomy u 0 with hu|hu|hu
    · have := mul_le_mul_of_nonneg_right (show u ≤ -1 by omega) ha.le
      omega
    · exact hu
    · have := mul_le_mul_of_nonneg_right (show 1 ≤ u by omega) ha.le
      omega
  rw [hu,zero_mul] at e'
  omega

theorem standard_unique (hr : r ∈ rows d) (ht : t ∈ rows d)
    (he : lattice (standard d r) = lattice (standard d t)) : r = t := by
  have ha := Nat.dvd_antisymm (standard_dvd hr he) (standard_dvd ht he.symm)
  have h := (mem_rows.mp ht).2
  rw [standard,standard,← ha] at he
  rw [← ha] at h
  exact Prod.ext ha (same_row (height_standard hr) (mem_rows.mp hr).2 h he)

theorem unique_row (hd : 0 < d) (hp : index p = d) :
    ∃! r, r ∈ rows d ∧ lattice (standard d r) = lattice p := by
  obtain ⟨r,hr,he⟩ := triangular_basis hd hp
  exact ⟨r,⟨hr,he⟩,fun t ht => standard_unique ht.1 hr (ht.2.trans he.symm)⟩

end LatticeTriangles.Marks
end
