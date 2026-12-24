module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Geometry.RecordTriangles.IsoFit

/-!
# Exact count of isosceles classes

A signature with a repeated squared length gives a unique half-base
parameter. The bound on each coordinate excludes the last divisor.
-/

@[expose] public section
namespace LatticeTriangles
open OMA.S_oeis_a372916
set_option autoImplicit false

variable {n : ℕ}

private theorem sorted {l r : List ℕ} (h : l.Perm r) :
    l.mergeSort (· ≤ ·) = r.mergeSort (· ≤ ·) := by
  have hs (v : List ℕ) : (v.mergeSort (· ≤ ·)).Pairwise (· ≤ ·) := by
    simpa using List.pairwise_mergeSort (le := fun a b : ℕ => decide (a ≤ b))
      (by simp; omega) (by simp; omega) v
  apply List.Perm.eq_of_pairwise' (hs l) (hs r)
  exact (List.mergeSort_perm _ _).trans (h.trans (List.mergeSort_perm _ _).symm)

private theorem length_facts (p q : GridPoint n) :
    squaredLength p q ≤ 2*n^2 ∧ ∃ x y : ℕ, squaredLength p q = x^2+y^2 := by
  unfold squaredLength
  refine ⟨?_,_,_,rfl⟩
  have h₁ : ((p.1.val:ℤ)-q.1.val).natAbs ≤ n := by omega
  have h₂ : ((p.2.val:ℤ)-q.2.val).natAbs ≤ n := by omega
  rw [two_mul]
  exact Nat.add_le_add (Nat.pow_le_pow_left h₁ 2) (Nat.pow_le_pow_left h₂ 2)

private theorem to_divisor {t b : ℕ} (hn : 0 < n) (h : 4*t*b = b^2+16*n^2)
    (hf : b ≤ 2*n^2 ∧ ∃ x y : ℕ, b = x^2+y^2) :
    ∃ i ∈ (normDivisors n).erase (n^2), isoSides n i = [t,t,b].mergeSort (· ≤ ·) := by
  obtain ⟨i,j,hi,_,hij,hb,ht⟩ := iso_factors hn h
  have hd : i ∈ (n^2).divisors := Nat.mem_divisors.mpr ⟨⟨j,hij.symm⟩,by positivity⟩
  have hh : 0 < n^2 := by positivity
  obtain ⟨hb',hs⟩ := hf
  have hnorm : ∃ x y : ℕ, i = x^2+y^2 := by
    apply cancel_square (show 0 < 2 by decide)
    rw [show 2^2*i = b by omega]
    exact hs
  refine ⟨i,Finset.mem_erase.mpr ⟨by omega,Finset.mem_filter.mpr ⟨hd,hnorm⟩⟩,?_⟩
  dsimp only [isoSides]
  rw [Nat.div_eq_of_eq_mul_right hi hij.symm,← hb,← ht]

theorem iso_param {l : List ℕ} (hl : l ∈ isosceles n) :
    ∃ i ∈ (normDivisors n).erase (n^2), isoSides n i = l := by
  obtain ⟨hm,hdup⟩ := Finset.mem_filter.mp hl
  obtain ⟨⟨p,q,r⟩,hp,rfl⟩ := Finset.mem_image.mp hm
  obtain ⟨hn,ha⟩ := (Finset.mem_filter.mp hp).2
  change 0 < n at hn
  change twiceArea p q r = 2*n at ha
  let x := squaredLength p q
  let y := squaredLength p r
  let z := squaredLength q r
  change ¬ ([x,y,z].mergeSort (· ≤ ·)).Nodup at hdup
  rw [(List.mergeSort_perm _ _).nodup_iff] at hdup
  change ∃ i ∈ (normDivisors n).erase (n^2), isoSides n i = [x,y,z].mergeSort (· ≤ ·)
  have h : 2*(x*y+x*z+y*z) = x^2+y^2+z^2+16*n^2 := side_identity ha
  by_cases he : x = y
  · rw [← he] at h ⊢
    exact to_divisor hn (by nlinarith only [h]) (length_facts q r)
  by_cases hf : x = z
  · rw [← hf] at h ⊢
    rw [sorted (List.Perm.cons x (List.Perm.swap x y []))]
    exact to_divisor hn (by nlinarith only [h]) (length_facts p r)
  have hg : y = z := by
    by_contra hne
    exact hdup (by simp [he,hf,hne])
  rw [← hg] at h ⊢
  have hp : [x,y,y].Perm [y,y,x] :=
    (List.Perm.swap y x [y]).trans (List.Perm.cons y (List.Perm.swap y x []))
  rw [sorted hp]
  exact to_divisor hn (by nlinarith only [h]) (length_facts p q)

theorem iso_injective (n : ℕ) : Function.Injective (isoSides n) := by
  intro i j h
  let u := i + n^2/i
  let v := j + n^2/j
  have hp : [u,u,4*i].Perm [v,v,4*j] := by
    apply (List.mergeSort_perm _ _).symm.trans
    rw [show ([u,u,4*i].mergeSort (· ≤ ·)) = [v,v,4*j].mergeSort (· ≤ ·) from h]
    exact List.mergeSort_perm _ _
  have h1 := hp.count_eq u
  have huv : u = v := by
    by_contra hne
    by_cases he : 4*i = u <;> by_cases hf : 4*j = u <;>
      simp [he,hf,Ne.symm hne] at h1
  have h2 := hp.sum_eq
  simp only [List.sum_cons,List.sum_nil] at h2
  omega

/-- The half-base parameter identifies all and only the proper norm divisors. -/
theorem iso_image (n : ℕ) :
    isosceles n = ((normDivisors n).erase (n^2)).image (isoSides n) := by
  ext l
  constructor
  · intro h
    exact Finset.mem_image.mpr (iso_param h)
  · intro h
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hne,hmem⟩ := Finset.mem_erase.mp hi
    exact realize_norm hmem hne

theorem iso_count (hn : 0 < n) : (isosceles n).card + 1 = (normDivisors n).card := by
  have h : n^2 ∈ normDivisors n :=
    Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_refl _,by positivity⟩,n,0,by simp⟩
  rw [iso_image,Finset.card_image_of_injective _ (iso_injective n)]
  exact Finset.card_erase_add_one h

theorem iso_bound (hn : 0 < n) :
    (isosceles n).card + 1 ≤ (n^2).divisors.card ∧ (n^2).divisors.card ≤ 2*n-1 := by
  rw [iso_count hn]
  exact ⟨Finset.card_filter_le _ _, divisor_cap hn⟩

end LatticeTriangles
