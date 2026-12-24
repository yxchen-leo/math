module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Geometry.RecordTriangles.FrameSpan

/-!
# Triangular bases of a fixed positive index

If the vertical coordinates of a basis have gcd c, the horizontal
period is d/c. A second vector of height c is reduced modulo this period.
-/

@[expose] public section
namespace LatticeTriangles.Marks
open Finset
set_option autoImplicit false
variable {p : Frame} {d a b c : ℕ}

def triangular (a : ℕ) (b : ℤ) (c : ℕ) : Frame := ((a,0),(b,c))

theorem triangular_index (a c : ℕ) (b : ℤ) :
    index (triangular a b c) = (↑(a*c):ℤ) := by
  simp [triangular,index,det]

def height (p : Frame) : ℕ := Int.gcd p.1.2 p.2.2

theorem height_pos (hp : index p ≠ 0) : 0 < height p := by
  rw [Nat.pos_iff_ne_zero,height,Ne,Int.gcd_eq_zero_iff]
  rintro ⟨ha,hb⟩
  exact hp (by simp [index,det,ha,hb])

theorem horizontal (hd : 0 < d) (hp : index p = d) :
    ∃ a : ℕ, 0 < a ∧ a*height p = d ∧ ((a:ℤ),0) ∈ lattice p := by
  let g := height p
  have hg : 0 < g := height_pos (by rw [hp]; omega)
  obtain ⟨r,hr⟩ : (g:ℤ) ∣ p.1.2 := Int.gcd_dvd_left _ _
  obtain ⟨s,hs⟩ : (g:ℤ) ∣ p.2.2 := Int.gcd_dvd_right _ _
  let u := s*p.1.1-r*p.2.1
  have he : u * g = (d:ℤ) := by
    rw [← hp,index,det,hr,hs]
    unfold u
    ring
  have hu : 0 < u := by
    apply pos_of_mul_pos_left (b := (g:ℤ)) _ (by positivity)
    rw [he]
    omega
  have hv := Int.toNat_of_nonneg hu.le
  refine ⟨u.toNat,by omega,?_,s,-r,?_⟩
  · have eq : (u.toNat:ℤ)*g = d := by rw [hv,he]
    exact_mod_cast eq
  · ext <;> simp only [comb,times,Prod.fst_add,Prod.snd_add,hr,hs,hv,u] <;> ring

theorem vertical (p : Frame) : ∃ b : ℤ, (b,(height p:ℤ)) ∈ lattice p := by
  let r := Int.gcdA p.1.2 p.2.2
  let s := Int.gcdB p.1.2 p.2.2
  refine ⟨(comb p r s).1,r,s,Prod.ext rfl ?_⟩
  simp only [height,Int.gcd_eq_gcd_ab,comb,times,Prod.snd_add,r,s]
  ring

theorem triangular_reduce (ha : 0 < a) (hc : 0 < c) (u : ℤ) :
    ∃ b : ℕ, b < a ∧ lattice (triangular a b c) = lattice (triangular a u c) := by
  let p := triangular a u c
  have hp : index p ≠ 0 := by rw [triangular_index]; positivity
  have ha' : 0 < (a:ℤ) := by positivity
  have h₁ := Int.emod_nonneg u ha'.ne'
  have h₂ := Int.emod_lt_of_pos u ha'
  refine ⟨(u%a).toNat,by omega,?_⟩
  rw [← shear_lattice p hp (-(u/a))]
  have hv : ((u%a).toNat:ℤ) = u + -(u/a)*(a:ℤ) := by
    rw [Int.toNat_of_nonneg h₁,neg_mul]
    have := Int.emod_add_ediv_mul u a
    omega
  simp [shear,p,triangular,times,hv]

def rows (d : ℕ) : Finset (ℕ × ℕ) :=
  d.divisors.biUnion fun a => (range a).image (Prod.mk a)

def standard (d : ℕ) (r : ℕ × ℕ) : Frame :=
  triangular r.1 r.2 (d/r.1)

theorem mem_rows {r : ℕ × ℕ} :
    r ∈ rows d ↔ r.1 ∈ d.divisors ∧ r.2 < r.1 := by
  rcases r with ⟨a,b⟩
  simp [rows]

theorem card_rows (d : ℕ) : (rows d).card = ∑ i ∈ d.divisors, i := by
  rw [rows,card_biUnion]
  · refine sum_congr rfl ?_
    intro i _
    rw [card_image_of_injective _ (fun x y h => (Prod.mk.inj h).2),card_range]
  · intro i _ j _ hne
    rw [Function.onFun,disjoint_left]
    intro x hi hj
    obtain ⟨_,_,rfl⟩ := mem_image.mp hi
    obtain ⟨_,_,he⟩ := mem_image.mp hj
    exact hne (Prod.mk.inj he).1.symm

theorem standard_index {r : ℕ × ℕ} (hr : r ∈ rows d) :
    index (standard d r) = d := by
  rw [standard,triangular_index,Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors (mem_rows.mp hr).1)]

theorem triangular_basis (hd : 0 < d) (hp : index p = d) :
    ∃ r ∈ rows d, lattice (standard d r) = lattice p := by
  obtain ⟨a,ha,he,hx⟩ := horizontal hd hp
  obtain ⟨u,hy⟩ := vertical p
  have hne : index p ≠ 0 := by omega
  have hi : index (triangular a u (height p)) = index p := by
    rw [triangular_index,he,hp]
  have hl := lattice_eq hne hi hx hy
  obtain ⟨b,hb,hs⟩ := triangular_reduce ha (height_pos hne) u
  refine ⟨(a,b),mem_rows.mpr ⟨Nat.mem_divisors.mpr ⟨⟨height p,he.symm⟩,hd.ne'⟩,hb⟩,?_⟩
  change lattice (triangular a b (d/a)) = _
  rw [← he,Nat.mul_div_cancel_left _ ha,hs,hl]

end LatticeTriangles.Marks
end
