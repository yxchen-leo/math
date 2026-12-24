module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Geometry.RecordTriangles.ChooseBalanced

/-!
# Comparing two balanced bases

If every entry of the change of basis matrix is nonzero, the sum of
squared lengths strictly increases. Applying this in both directions
forces a common axis. The proof uses the determinant-one identity for
the two columns and the half-open reduction bounds.
-/

@[expose] public section
namespace LatticeTriangles.Marks
set_option autoImplicit false
variable {d : ℕ} {p q : Frame} {a b c e : ℤ}

theorem column_gap {A B C : ℤ} (ha : 2 ≤ A) (hb : 2 ≤ B)
    (hd : A * B = C^2+1) : |C| < A+B-2 := by
  have h : 2*|C| < A+B := by
    by_contra! h'
    have he : (A+B)^2 ≤ (2*|C|)^2 := by
      exact pow_le_pow_left₀ (by omega) h' 2
    rw [mul_pow,sq_abs] at he
    nlinarith only [he,hd,sq_nonneg (A-B)]
  omega

theorem energy_bound {A B C s t r : ℤ}
    (ha : 2 ≤ A) (hb : 2 ≤ B) (hd : A * B = C^2+1)
    (hs : 0 < s) (ht : 0 < t) (hr : 2*|r| ≤ s) (hr' : 2*|r| ≤ t) :
    s+t < A*s + B*t + 2*C*r := by
  have ha' : 0 < A-1 := by omega
  have hb' : 0 < B-1 := by omega
  by_cases hz : r = 0
  · rw [hz]
    nlinarith only [mul_pos ha' hs,mul_pos hb' ht]
  have hc := mul_lt_mul_of_pos_right (column_gap ha hb hd) (abs_pos.mpr hz)
  have h₁ := mul_le_mul_of_nonneg_left hr ha'.le
  have h₂ := mul_le_mul_of_nonneg_left hr' hb'.le
  have h₃ : -(|C| * |r|) ≤ C*r := by rw [← abs_mul]; exact neg_abs_le _
  nlinarith only [hc,h₁,h₂,h₃]

theorem change_energy (hd : 0 < d) (hp : Balanced d p)
    (hu : a*e-b*c = 1) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (he : e ≠ 0) :
    energy p < energy (comb p a b,comb p c e) := by
  have hne : det p.1 p.2 ≠ 0 := by change index p ≠ 0; rw [hp.1]; omega
  have hs := size_pos (left_ne hne)
  have ht := size_pos (right_ne hne)
  have hA : 2 ≤ a^2 + c^2 := by
    have := sq_pos_of_ne_zero ha
    have := sq_pos_of_ne_zero hc
    omega
  have hB : 2 ≤ b^2 + e^2 := by
    have := sq_pos_of_ne_zero hb
    have := sq_pos_of_ne_zero he
    omega
  have hC : (a^2+c^2)*(b^2+e^2) = (a*b+c*e)^2+1 := by
    rw [← show (a*e-b*c)^2 = 1 by rw [hu,one_pow]]
    ring
  have hr : 2 * |inner p.1 p.2| ≤ size p.1 ∧
      2 * |inner p.1 p.2| ≤ size p.2 := by
    unfold Balanced at hp
    rw [abs_eq_max_neg]
    omega
  apply Int.ofNat_lt.mp
  rw [energy_cast,energy_cast]
  change _ < size (comb p a b) + size (comb p c e)
  rw [size_comb,size_comb]
  nlinarith only [energy_bound hA hB hC hs ht hr.1 hr.2]

def axis (p : Frame) (x : Vec) : Prop :=
  x = p.1 ∨ x = p.2 ∨ x = -p.1 ∨ x = -p.2

def Common (p q : Frame) : Prop := ∃ v, axis p v ∧ axis q v

theorem unit_factor {u v : ℤ} (h : u*v = 1 ∨ u*v = -1) :
    u = 1 ∨ u = -1 := by
  have hd : u.natAbs ∣ 1 := by
    have he : (u*v).natAbs = 1 := by omega
    rw [← he,Int.natAbs_mul]
    exact dvd_mul_right _ _
  have := Nat.eq_one_of_dvd_one hd
  omega

theorem axis_comb (hu : a*e-b*c = 1) (hz : a = 0 ∨ b = 0 ∨ c = 0 ∨ e = 0) :
    Common p (comb p a b,comb p c e) := by
  have one (i j : ℤ) (h : i*j = 1 ∨ i*j = -1) (v : Vec) :
      times i v = v ∨ times i v = -v := by
    rcases unit_factor h with h|h <;> rw [h] <;> simp [times]
    exact Or.inr rfl
  have h0 (v : Vec) : times 0 v = 0 := by ext <;> simp [times]
  rcases hz with ha|hb|hc|he
  · subst a
    refine ⟨comb p 0 b,?_,Or.inl rfl⟩
    rw [comb,h0,zero_add]
    unfold axis
    have h := one b c (by right; linarith) p.2
    tauto
  · subst b
    refine ⟨comb p a 0,?_,Or.inl rfl⟩
    rw [comb,h0,add_zero]
    unfold axis
    have h := one a e (by left; linarith) p.1
    tauto
  · subst c
    refine ⟨comb p 0 e,?_,Or.inr (Or.inl rfl)⟩
    rw [comb,h0,zero_add]
    unfold axis
    have h := one e a (by left; linarith) p.2
    tauto
  · subst e
    refine ⟨comb p c 0,?_,Or.inr (Or.inl rfl)⟩
    rw [comb,h0,add_zero]
    unfold axis
    have h := one c b (by right; linarith) p.1
    tauto

theorem common_of_le (hd : 0 < d) (hp : Balanced d p) (hq : Balanced d q)
    (hl : lattice q = lattice p) (he : energy q ≤ energy p) : Common p q := by
  have hx := lattice_left q
  have hy := lattice_right q
  rw [hl] at hx hy
  obtain ⟨a,b,hx⟩ := hx
  obtain ⟨c,e,hy⟩ := hy
  have ht : q = (comb p a b,comb p c e) := Prod.ext hx hy
  subst q
  have hu := unit_det (show index p ≠ 0 by rw [hp.1]; omega) (hq.1.trans hp.1.symm)
  apply axis_comb hu
  by_contra! h
  exact (not_lt.mpr he) (change_energy hd hp hu h.1 h.2.1 h.2.2.1 h.2.2.2)

theorem balanced_common (hd : 0 < d) (hp : Balanced d p) (hq : Balanced d q)
    (hl : lattice q = lattice p) : Common p q := by
  rcases le_total (energy q) (energy p) with h|h
  · exact common_of_le hd hp hq hl h
  · obtain ⟨v,ha,hb⟩ := common_of_le hd hq hp hl.symm h
    exact ⟨v,hb,ha⟩

end LatticeTriangles.Marks
end
