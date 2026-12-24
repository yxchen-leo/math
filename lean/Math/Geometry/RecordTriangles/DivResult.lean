module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Geometry.RecordTriangles.DivLarge
public import Math.Geometry.RecordTriangles.DivTree2
public import Math.Geometry.RecordTriangles.DivTree3
public import Math.Geometry.RecordTriangles.DivTree6

@[expose] public section
namespace LatticeDivisors

private lemma by_class {n b j : ℕ} (hn : 5000000 ≤ n)
    (hclass : (b = 3 ∧ j = 2) ∨ (b = 2 ∧ j = 3) ∨ (b = 1 ∧ j = 6))
    (hd : b ∣ n) (hc : Nat.Coprime j n) (cover : Covers j b (available j)) :
    Witness n := by
  by_cases h : ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ 37 ≤ p
  · obtain ⟨p,hp,hpn,hpl⟩ := h
    have cop : Nat.Coprime b p := by
      exact (hp.coprime_iff_not_dvd.mpr
        (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).symm
    obtain ⟨v,rfl⟩ := cop.mul_dvd_of_dvd_of_dvd hd hpn
    have hv : 0 < v := Nat.pos_of_ne_zero (by intro hv; rw [hv,mul_zero] at hn; omega)
    exact prime_step hp hpl hclass hv hc
  · obtain ⟨v,rfl⟩ := hd
    have hv : 0 < v := Nat.pos_of_ne_zero (by intro hv; rw [hv,mul_zero] at hn; omega)
    apply cover v hv hn hc
    apply available_smooth hc
    intro p hp hpn
    exact lt_of_not_ge fun hbad => h ⟨p,hp,hpn,hbad⟩

theorem replacement (n : ℕ) (hn : 5000000 ≤ n) (hd : ¬ 6 ∣ n) : Witness n := by
  have p2 : Nat.Prime 2 := by decide
  have p3 : Nat.Prime 3 := by decide
  by_cases h2 : 2 ∣ n
  · exact by_class hn (Or.inr (Or.inl ⟨rfl,rfl⟩)) h2
      (p3.coprime_iff_not_dvd.mpr (by omega)) cover3
  have co2 := p2.coprime_iff_not_dvd.mpr h2
  by_cases h3 : 3 ∣ n
  · exact by_class hn (Or.inl ⟨rfl,rfl⟩) h3 co2 cover2
  · have co3 := p3.coprime_iff_not_dvd.mpr h3
    exact by_class hn (Or.inr (Or.inr ⟨rfl,rfl⟩)) (one_dvd _)
      (co2.mul_left co3) cover6

end LatticeDivisors
