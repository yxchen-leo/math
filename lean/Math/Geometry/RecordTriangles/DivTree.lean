module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Geometry.RecordTriangles.DivSigma

@[expose] public section
/-! The tree checks multiples of a prefix q subject to a restriction on
prime factors of the remaining quotient. Every split consumes a prime or
deletes that prime from the list. -/

namespace LatticeDivisors

def good (j q b s u k : ℕ) (a c : Factors) : Bool :=
  valid a && valid c && decide (
  product a = 2*(b*u) ∧ product c = 2*(b*s) ∧ q = b*s ∧
  0 < b ∧ 0 < s ∧ 0 < k ∧ k < s ∧
  u ∈ ([2,3,4,6,8,16] : List ℕ) ∧ u ∣ k ∧ u ∣ j^4 ∧
  6 ∣ b*k ∧ 0 < value c ∧ 53*s*u*value c ≤ 50*k^2*value a)

def Smooth (ps : List ℕ) (v : ℕ) : Prop := ∀ p, Nat.Prime p → p ∣ v → p ∈ ps

def Covers (j q : ℕ) (ps : List ℕ) : Prop :=
  ∀ v : ℕ, 0 < v → 5000000 ≤ q*v → Nat.Coprime j (q*v) → Smooth ps v → Witness (q*v)

theorem pass {j q b s u k : ℕ} {a c : Factors} (ps : List ℕ)
    (h : good j q b s u k a c = true) : Covers j q ps := by
  simp only [good,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨ha,hc⟩,hA,hC,hq,hb,hs,hk,hks,hu,huk,huj,hd,hpos,hcost⟩ := h
  intro v hv _ hcop _
  have hleft := S_value hA ha
  have hright := S_value hC hc
  refine ⟨b,s,v,u,k,by rw [hq],hb,hs,hv,hk,hks,hu,huk,
    (hcop.pow_left 4).of_dvd_left huj, dvd_mul_of_dvd_left hd v,?_,?_⟩
  · rwa [hright]
  · rwa [hright,hleft]

theorem terminal {j q : ℕ} (h : q < 5000000) : Covers j q [] := by
  intro v hv hq _ hsm
  have h1 : v ≠ 1 := by
    intro he
    subst v
    simp only [mul_one] at hq
    omega
  have := hsm (Nat.minFac v) (Nat.minFac_prime h1) (Nat.minFac_dvd v)
  simp at this

theorem branch {j q p : ℕ} {ps : List ℕ}
    (yes : Covers j (q*p) (p::ps)) (no : Covers j q ps) :
    Covers j q (p::ps) := by
  intro v hv hq hcop hsm
  by_cases hd : p ∣ v
  · obtain ⟨r,rfl⟩ := hd
    rw [← mul_assoc] at hq hcop ⊢
    have hr : 0 < r := Nat.pos_of_ne_zero (by intro hh; simp [hh] at hv)
    apply yes r hr hq hcop
    intro t ht htr
    exact hsm t ht (dvd_mul_of_dvd_right htr _)
  · apply no v hv hq hcop
    intro t ht htv
    exact (List.mem_cons.mp (hsm t ht htv)).resolve_left (by intro e; exact hd (e ▸ htv))

inductive Certificate where
  | leaf (b s u k : ℕ) (a c : Factors)
  | split (left right : Certificate)
  | done

def verify (j : ℕ) : Certificate → ℕ → List ℕ → Bool
  | .leaf b s u k a c, q, _ => good j q b s u k a c
  | .done, q, ps => ps.isEmpty && decide (q < 5000000)
  | .split l r, q, p::ps => verify j l (q*p) (p::ps) && verify j r q ps
  | .split _ _, _, [] => false

theorem sound (j : ℕ) (c : Certificate) (q : ℕ) (ps : List ℕ)
    (hc : verify j c q ps = true) : Covers j q ps := by
  induction c generalizing q ps with
  | leaf b s u k a d => exact pass ps (show good j q b s u k a d = true from hc)
  | done =>
    cases ps with
    | nil =>
      simp only [verify,List.isEmpty_nil,Bool.true_and,decide_eq_true_eq] at hc
      exact terminal hc
    | cons => simp [verify] at hc
  | split l r ih il =>
    cases ps with
    | nil => simp [verify] at hc
    | cons p ps =>
      rw [verify,Bool.and_eq_true] at hc
      exact branch (ih _ _ hc.1) (il _ _ hc.2)

def smallPrimes : List ℕ := [2,3,5,7,11,13,17,19,23,29,31]
def available (j : ℕ) : List ℕ := smallPrimes.filter fun p => decide (¬ p ∣ j)

private theorem listed : ∀ p : Fin 37, p.val.Prime → p.val ∈ smallPrimes := by
  decide +kernel

theorem available_smooth {j q v : ℕ}
    (hc : Nat.Coprime j (q*v))
    (h : ∀ p, Nat.Prime p → p ∣ q*v → p < 37) :
    Smooth (available j) v := by
  intro p hp hd
  have hv : p ∣ q*v := dvd_mul_of_dvd_right hd _
  have hsmall := h p hp hv
  refine List.mem_filter.mpr ⟨listed ⟨p,hsmall⟩ hp,decide_eq_true ?_⟩
  intro hj
  exact hp.not_dvd_one (hc ▸ Nat.dvd_gcd hj hv)

end LatticeDivisors
