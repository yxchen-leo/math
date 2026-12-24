module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Geometry.RecordTriangles.SievePrune

/-!
# The finite division tree

At a node n = b*v, every prime factor of v is at least p. The two
children take out one copy of p or raise the lower bound. The two
closest comparisons at 189 and 315 are handled separately.
-/

@[expose] public section
namespace LatticeTriangles.Sieve
open LatticeDivisors OMA.R_oeis_a372916_R1_H2_R1
set_option autoImplicit false

def Eligible (n : ℕ) : Prop := 106 ≤ n ∧ ¬6 ∣ n ∧ n ≠ 189 ∧ n ≠ 315

def single (L b p v : ℕ) : Bool :=
  let n := b*v
  decide (n < 106 ∨ 6 ∣ n ∨ n = 189 ∨ n = 315 ∨ (v ≠ 1 ∧ v.minFac < p)) ||
    acceptLater n L

def tree (m B L : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _ => false
  | fuel+1, b, p, e, s, c =>
    let lo := m/b
    let hi := B/b
    let s' := s * geometric p e
    let c' := c * (e+1)
    if 6 ∣ b ∨ hi ≤ lo then true
    else if hi < p then (decide (0 < lo) || single L b p 1)
    else if prune m B L b p s' c' then true
    else if hi = lo+1 then single L b p hi
    else (decide (¬ p.Prime) || tree m B L fuel (b*p) p (e+1) s c) &&
      tree m B L fuel b (p+1) 0 s' c'

variable {m B L b p v e s c k : ℕ}

theorem single_sound (h : single L b p v = true)
    (hn : Eligible (b*v)) (hu : b*v ≤ 5000000) (hr : Rough p v) : U (b*v) < L := by
  simp only [single,Bool.or_eq_true,decide_eq_true_eq] at h
  rcases h with (h|h|h|h|h)|h
  · exact (not_lt_of_ge hn.1 h).elim
  · exact (hn.2.1 h).elim
  · exact (hn.2.2.1 h).elim
  · exact (hn.2.2.2 h).elim
  · exact (not_lt_of_ge (hr _ (Nat.minFac_prime h.1) (Nat.minFac_dvd v)) h.2).elim
  · exact later_sound hu h

theorem tree_sound (hB : B ≤ 5000000)
    (h : tree m B L k b p e s c = true) (hpre : Prefix b p e s c)
    (hb : 0 < b) (hp : 1 < p) (hv : 0 < v) (hr : Rough p v)
    (hn : Eligible (b*v)) (hl : m < b*v) (hu : b*v ≤ B) : U (b*v) < L := by
  induction k generalizing b p e s c v with
  | zero => simp [tree] at h
  | succ k ih =>
    have h₁ : m/b < v := (Nat.div_lt_iff_lt_mul hb).mpr (by rw [mul_comm];exact hl)
    have h₂ : v ≤ B/b := (Nat.le_div_iff_mul_le hb).mpr (by rw [mul_comm];exact hu)
    have hd : ¬6 ∣ b := fun hd => hn.2.1 (dvd_mul_of_dvd_left hd _)
    have hx : ¬ (6 ∣ b ∨ B/b ≤ m/b) := not_or.mpr ⟨hd,not_le_of_gt (h₁.trans_le h₂)⟩
    rw [tree] at h
    simp only [ite_eq_right hx] at h
    by_cases hq : B/b < p
    · have he := rough_one hr hv (h₂.trans_lt hq)
      subst v
      have hz : m/b = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h₁)
      simp only [ite_eq_left hq,hz,lt_self_iff_false,decide_false,Bool.false_or] at h
      exact single_sound h hn (hu.trans hB) hr
    rw [ite_eq_right hq] at h
    by_cases hp' : prune m B L b p (s*geometric p e) (c*(e+1)) = true
    · obtain ⟨hs,hc⟩ := prefix_bounds hpre
      exact prune_sound hb hp hv hs hc hr hl hu hB hp'
    rw [ite_eq_right hp'] at h
    by_cases hh : B/b = m/b+1
    · rw [ite_eq_left hh] at h
      have he : B/b = v := by omega
      rw [he] at h
      exact single_sound h hn (hu.trans hB) hr
    rw [ite_eq_right hh,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
    by_cases htake : p.Prime ∧ p ∣ v
    · obtain ⟨w,rfl⟩ := htake.2
      have hw : 0 < w := Nat.pos_of_mul_pos_left hv
      have hr' : Rough p w := fun q hq hdiv => hr _ hq (hdiv.trans (dvd_mul_left _ _))
      rw [← mul_assoc] at hn hl hu ⊢
      exact ih (h.1.resolve_left (not_not.mpr htake.1)) (prefix_take hpre htake.1)
        (mul_pos hb htake.1.pos) hp hw hr' hn hl hu
    · have hr' : Rough (p+1) v := by
        intro q hq hdiv
        exact lt_of_le_of_ne (hr _ hq hdiv) (by rintro rfl;exact htake ⟨hq,hdiv⟩)
      exact ih h.2 (prefix_next hb hpre) hb (by omega) hv hr' hn hl hu

def checkRow (m B L : ℕ) : Bool :=
  acceptEarlier m L && tree m B L 72 1 2 1 1 1

theorem row_sound (h : checkRow m B L = true) (hB : B ≤ 5000000)
    {n : ℕ} (hn : Eligible n) (hl : m < n) (hu : n ≤ B) :
    3 ≤ m ∧ 6 ∣ m ∧ clean (m/D m) ∧ U n + (n^2).divisors.card + H m < U m + H n := by
  rw [checkRow,Bool.and_eq_true] at h
  have he := earlier_sound h.1
  have hv : 0 < n := lt_of_lt_of_le (by decide : 0 < 106) hn.1
  have hq : Rough 2 n := fun _ hp _ => hp.two_le
  have ht := tree_sound hB h.2 prefix_start Nat.one_pos (by decide) hv hq
    (by simpa using hn) (by simpa using hl) (by simpa using hu)
  rw [one_mul] at ht
  have h' := (divisors_square hv).trans (H_lower hv)
  exact ⟨he.1,he.2.1,he.2.2.1,by omega⟩

end LatticeTriangles.Sieve
end
