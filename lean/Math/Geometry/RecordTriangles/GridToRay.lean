module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Geometry.RecordTriangles.GridSpec
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Data.Int.ModEq

@[expose] public section
/-!
Adapted from para1lel's reduction, Apache-2.0. The conclusion names the
ray enumeration in RayData and is public here. The proof is the original
coordinate argument. See NOTICE.
Source: https://github.com/lefttosolve2/open-math-agents/pull/297652
-/
namespace OMA.R_oeis_a372916_R1

open OMA.S_oeis_a372916

variable {n : ℕ}

private lemma sort_perm {l r : List ℕ} (h : l.Perm r) :
    l.mergeSort (· ≤ ·) = r.insertionSort (· ≤ ·) := by
  apply List.Perm.eq_of_pairwise' (r := (· ≤ ·)) _ (List.pairwise_insertionSort _ _)
  · exact (List.mergeSort_perm _ _).trans (h.trans (List.perm_insertionSort _ _).symm)
  have hp := List.pairwise_mergeSort (le := fun a b : ℕ => decide (a ≤ b))
    (by simp; omega) (by simp; omega) l
  simpa using hp

private lemma flip_length (a b : GridPoint n) : squaredLength a b = squaredLength b a := by
  unfold squaredLength
  rw [← neg_sub (b.1.val : ℤ) (a.1.val : ℤ), ← neg_sub (b.2.val : ℤ) (a.2.val : ℤ),
    Int.natAbs_neg, Int.natAbs_neg]

private lemma flip (a b c : GridPoint n) :
    twiceArea a b c = twiceArea b a c ∧ triangleSignature a b c = triangleSignature b a c := by
  constructor
  · unfold twiceArea
    rw [← Int.natAbs_neg]
    congr 1
    ring
  · unfold triangleSignature
    rw [flip_length b a, sort_perm (List.Perm.refl _),
        sort_perm (List.Perm.cons _ (List.Perm.swap _ _ []))]

private lemma rotate (a b c : GridPoint n) :
    twiceArea a b c = twiceArea c a b ∧ triangleSignature a b c = triangleSignature c a b := by
  constructor
  · unfold twiceArea
    congr 1
    ring
  · unfold triangleSignature
    rw [flip_length c a, flip_length c b, sort_perm (List.Perm.refl _)]
    exact (sort_perm (List.perm_append_comm (l₁ := [squaredLength a c, squaredLength b c])
        (l₂ := [squaredLength a b]))).symm

private lemma gap (a b : ℕ) : ((a : ℤ) - b).natAbs = a.dist b := by
  rw [Nat.dist]
  omega

/-- Two of the three indices are extreme in each coordinate. Hence at
least one index can be moved to the origin of the positive quadrant by
translation and coordinate reflections. Absolute differences along the
opposite edge are unchanged by this operation. -/
private lemma anchored (a b c : GridPoint n)
    (he : (((a.1.val ≤ b.1.val ∧ a.1.val ≤ c.1.val) ∨
            (b.1.val ≤ a.1.val ∧ c.1.val ≤ a.1.val))) ∧
          (((a.2.val ≤ b.2.val ∧ a.2.val ≤ c.2.val) ∨
            (b.2.val ≤ a.2.val ∧ c.2.val ≤ a.2.val)))) :
    ∃ p q x y : ℕ, p ≤ n ∧ q ≤ n ∧ x ≤ n ∧ y ≤ n ∧
      twiceArea a b c = ((p : ℤ) * y - (q : ℤ) * x).natAbs ∧
      triangleSignature a b c =
        [p^2+q^2,x^2+y^2,(p.dist x)^2+(q.dist y)^2].insertionSort (· ≤ ·) := by
  let p := a.1.val.dist b.1.val
  let q := a.2.val.dist b.2.val
  let x := a.1.val.dist c.1.val
  let y := a.2.val.dist c.2.val
  refine ⟨p,q,x,y,?_,?_,?_,?_,?_,?_⟩
  · unfold p Nat.dist; omega
  · unfold q Nat.dist; omega
  · unfold x Nat.dist; omega
  · unfold y Nat.dist; omega
  · unfold twiceArea
    have hor : (((b.1.val : ℤ) - a.1.val = p ∧ (c.1.val : ℤ) - a.1.val = x) ∨
        ((b.1.val : ℤ) - a.1.val = -(p : ℤ) ∧ (c.1.val : ℤ) - a.1.val = -(x : ℤ))) := by
      unfold p x Nat.dist; omega
    have ver : (((b.2.val : ℤ) - a.2.val = q ∧ (c.2.val : ℤ) - a.2.val = y) ∨
        ((b.2.val : ℤ) - a.2.val = -(q : ℤ) ∧ (c.2.val : ℤ) - a.2.val = -(y : ℤ))) := by
      unfold q y Nat.dist; omega
    rcases hor with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> rcases ver with ⟨h₃,h₄⟩ | ⟨h₃,h₄⟩ <;>
      rw [h₁,h₂,h₃,h₄]
    all_goals first | (rw [← Int.natAbs_neg]; congr 1; ring1) | (congr 1; ring1)
  · have h₁ : b.1.val.dist c.1.val = p.dist x := by unfold p x Nat.dist; omega
    have h₂ : b.2.val.dist c.2.val = q.dist y := by unfold q y Nat.dist; omega
    unfold triangleSignature squaredLength
    simp only [gap,h₁,h₂]
    exact sort_perm (List.Perm.refl _)

private lemma oriented (a b c : GridPoint n) (hn : 0 < n) (ha : twiceArea a b c = 2*n) :
    ∃ p q x y : ℕ, 0 < p ∧ p ≤ n ∧ q ≤ n ∧ x ≤ n ∧ y ≤ n ∧ p*y = q*x + 2*n ∧
      triangleSignature a b c =
        [p^2+q^2,x^2+y^2,(p.dist x)^2+(q.dist y)^2].insertionSort (· ≤ ·) := by
  let extreme (a b c : GridPoint n) :=
    ((a.1.val ≤ b.1.val ∧ a.1.val ≤ c.1.val) ∨ (b.1.val ≤ a.1.val ∧ c.1.val ≤ a.1.val)) ∧
    ((a.2.val ≤ b.2.val ∧ a.2.val ≤ c.2.val) ∨ (b.2.val ≤ a.2.val ∧ c.2.val ≤ a.2.val))
  have pick : ∃ i j k : GridPoint n, extreme i j k ∧ twiceArea i j k = 2*n ∧
      triangleSignature a b c = triangleSignature i j k := by
    have h : extreme a b c ∨ extreme b a c ∨ extreme c a b := by unfold extreme; omega
    rcases h with h | h | h
    · exact ⟨a,b,c,h,ha,rfl⟩
    · exact ⟨b,a,c,h,(flip a b c).1.symm.trans ha, (flip a b c).2⟩
    exact ⟨c,a,b,h,(rotate a b c).1.symm.trans ha, (rotate a b c).2⟩
  obtain ⟨i,j,k,h,ha',hs⟩ := pick
  obtain ⟨p,q,x,y,hp,hq,hx,hy,he,hs'⟩ := anchored i j k h
  rw [he, Int.natAbs_eq_iff] at ha'
  rcases ha' with hpos | hneg
  · have eq : p*y = q*x+2*n := by exact_mod_cast (sub_eq_iff_eq_add'.mp hpos)
    exact ⟨p,q,x,y,Nat.pos_of_ne_zero (by intro h; rw [h,zero_mul] at eq; omega),
      hp,hq,hx,hy,eq,hs.trans hs'⟩
  have eq : x*q = y*p+2*n := by
    have h : (q : ℤ)*x = p*y + ↑(2*n) := by linarith
    rw [mul_comm x, mul_comm y]
    exact_mod_cast h
  refine ⟨x,y,p,q,Nat.pos_of_ne_zero (by intro h; rw [h,zero_mul] at eq; omega),
    hx,hy,hp,hq,eq,?_⟩
  rw [hs,hs',Nat.dist_comm x p,Nat.dist_comm y q]
  exact (sort_perm (List.Perm.refl _)).symm.trans (sort_perm (List.Perm.swap _ _ _))

/-- A primitive determinant equation has one solution per period. The
solution with least nonnegative first coordinate starts the full ray. -/
private lemma line_iff (u v d x y : ℕ) (hu : 0 < u) (hcop : Nat.Coprime u v) :
    let a := ((-((d : ℤ) * Nat.gcdB u v)) % (u : ℤ)).toNat
    let b := (v*a+d) / u
    u*y = v*x+d ↔ ∃ k : ℕ, x = a + k*u ∧ y = b + k*v := by
  intro a b
  have hpos : 0 < (u : ℤ) := by exact_mod_cast hu
  have bez := Nat.gcd_eq_gcd_ab u v
  rw [hcop.gcd_eq_one, Nat.cast_one] at bez
  let z := -((d : ℤ) * Nat.gcdB u v)
  have ha : (a : ℤ) = z % u := Int.toNat_of_nonneg (Int.emod_nonneg z hpos.ne')
  have hb : u*b = v*a+d := by
    apply Nat.mul_div_cancel'
    rw [← Int.natCast_dvd_natCast]
    push_cast
    refine ⟨(d : ℤ) * Nat.gcdA u v - (v : ℤ) * (z / u), ?_⟩
    have hq := Int.emod_add_mul_ediv z u
    rw [← ha] at hq
    change (a : ℤ) + (u : ℤ) * (z / u) = -(↑d * Nat.gcdB u v) at hq
    linear_combination (v : ℤ) * hq + (d : ℤ) * bez
  constructor
  · intro he
    have hmod : x % u = a := by
      apply Int.natCast_inj.mp
      rw [ha, Int.natCast_emod, Int.emod_eq_emod_iff_emod_sub_eq_zero,
        ← Int.dvd_iff_emod_eq_zero]
      refine ⟨(x : ℤ) * Nat.gcdA u v + (y : ℤ) * Nat.gcdB u v, ?_⟩
      have hh : (u : ℤ)*y = v*x+d := by exact_mod_cast he
      unfold z
      linear_combination (x : ℤ) * bez - (Nat.gcdB u v) * hh
    have hx : x = a + x/u*u := by rw [← hmod, mul_comm (x/u), Nat.mod_add_div]
    refine ⟨x/u,hx, Nat.mul_left_cancel hu ?_⟩
    rw [he, mul_add, hb]
    calc
      _ = v * (a + x/u*u) + d := congrArg (fun t => v*t+d) hx
      _ = _ := by ring
  rintro ⟨k,rfl,rfl⟩
  rw [mul_add, hb]
  ring

/-- The full determinant equation implies divisibility by the gcd and
conversely is recovered from the primitive equation. Maximal-coordinate
control bounds the ray length, even along a horizontal edge. -/
private lemma ray_iff (p q x y n : ℕ) (hp : 0 < p) :
    let g := Nat.gcd p q
    let u := p/g
    let v := q/g
    let d := 2*n/g
    let a := ((-((d : ℤ) * Nat.gcdB u v)) % (u : ℤ)).toNat
    let b := (v*a+d)/u
    (x ≤ n ∧ y ≤ n ∧ p*y = q*x + 2*n) ↔
    ∃ k : ℕ, k ≤ n / max u v ∧ g ∣ 2*n ∧ x ≤ n ∧ y ≤ n ∧ x = a + k*u ∧ y = b + k*v := by
  intro g u v d a b
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hp
  have hpu : g*u = p := Nat.mul_div_cancel' (Nat.gcd_dvd_left p q)
  have hqv : g*v = q := Nat.mul_div_cancel' (Nat.gcd_dvd_right p q)
  have hu : 0 < u := Nat.pos_of_ne_zero fun he => by rw [he,mul_zero] at hpu; omega
  have hc : Nat.Coprime u v := Nat.coprime_div_gcd_div_gcd hg
  have he (hd : g ∣ 2*n) : p*y = q*x + 2*n ↔ u*y = v*x + d := by
    have hd' : g*d = 2*n := Nat.mul_div_cancel' hd
    have heq : g * (u*y) = g * (v*x+d) ↔ u*y = v*x+d :=
      ⟨Nat.mul_left_cancel hg, congrArg _⟩
    rw [mul_add, ← mul_assoc, ← mul_assoc g v, hpu, hqv, hd'] at heq
    exact heq
  constructor
  · rintro ⟨hx,hy,heq⟩
    have hd : g ∣ 2*n := (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left
      (show g ∣ q from Nat.gcd_dvd_right p q) x)).mpr (heq ▸ dvd_mul_of_dvd_left
        (show g ∣ p from Nat.gcd_dvd_left p q) y)
    obtain ⟨k,h₁,h₂⟩ := (line_iff u v d x y hu hc).mp ((he hd).mp heq)
    refine ⟨k,?_,hd,hx,hy,h₁,h₂⟩
    apply (Nat.le_div_iff_mul_le (hu.trans_le (le_max_left u v))).mpr
    rcases le_total u v with h | h
    · rw [max_eq_right h]
      exact (Nat.le_add_left _ _).trans (h₂ ▸ hy : b + k*v ≤ n)
    rw [max_eq_left h]
    exact (Nat.le_add_left _ _).trans (h₁ ▸ hx : a + k*u ≤ n)
  rintro ⟨k,_,hd,hx,hy,h₁,h₂⟩
  exact ⟨hx,hy,(he hd).mpr ((line_iff u v d x y hu hc).mpr ⟨k,h₁,h₂⟩)⟩

/-- Enumerate the arithmetic signatures, removing repetitions only once,
after the ray enumeration. The positive determinant forces `1 ≤ p ≤ n`.
Thus this requires two loops of length at most `n+1` and for each pair
at most `1 + n / max u v` ray positions. -/
private def signatures : ℕ → Finset (List ℕ) := fun n : ℕ =>
    (((List.range n).flatMap fun i =>
      let p := i + 1
      (List.range (n+1)).flatMap fun q =>
        let g := Nat.gcd p q
        let u := p / g
        let v := q / g
        let d := 2*n / g
        let a := ((-((d : ℤ) * Nat.gcdB u v)) % (u : ℤ)).toNat
        let b := (v*a+d) / u
        (List.range (n / max u v + 1)).filterMap fun k =>
          let x := a + k*u
          let y := b + k*v
          if g ∣ 2*n ∧ x ≤ n ∧ y ≤ n then
            some ([p^2+q^2,x^2+y^2,(p.dist x)^2+(q.dist y)^2].insertionSort (· ≤ ·))
          else none).toFinset : Finset (List ℕ))

private lemma mem_signatures (l : List ℕ) : l ∈ signatures n ↔
    ∃ p q x y : ℕ, 0 < p ∧ p ≤ n ∧ q ≤ n ∧ x ≤ n ∧ y ≤ n ∧ p*y = q*x + 2*n ∧
    l = [p^2+q^2,x^2+y^2,(p.dist x)^2+(q.dist y)^2].insertionSort (· ≤ ·) := by
  simp only [signatures, List.mem_toFinset, List.mem_flatMap, List.mem_range,
    List.mem_filterMap, ite_eq_iff, Option.some.injEq, reduceCtorEq,
    and_false, or_false, Nat.lt_succ_iff]
  constructor
  · rintro ⟨i,hi,q,hq,k,hk,⟨hd,hx,hy⟩,hl⟩
    refine ⟨i+1,q,_,_,Nat.succ_pos _,hi,hq,hx,hy,?_,hl.symm⟩
    exact ((ray_iff _ _ _ _ _ (Nat.succ_pos i)).mpr ⟨k,hk,hd,hx,hy,rfl,rfl⟩).2.2
  rintro ⟨_ | i,q,x,y,hp,hi,hq,hx,hy,he,hl⟩
  · omega
  obtain ⟨k,hk,hd,_,_,h₁,h₂⟩ := (ray_iff _ _ _ _ _ hp).mp ⟨hx,hy,he⟩
  subst x y
  exact ⟨i,hi,q,hq,k,hk,⟨hd,hx,hy⟩,hl.symm⟩

/-- No geometric overcount: equality of sorted squared-length triples
removes all duplications, even rotations not preserving the lattice. -/
theorem grid_eq_ray (n : ℕ) : triangleCount n = A372916Box.rayCount n := by
  change triangleCount n = (signatures n).card
  apply congrArg Finset.card
  ext l
  rw [mem_signatures]
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨a,b,c⟩,⟨hn,ha⟩,rfl⟩
    exact oriented a b c hn ha
  rintro ⟨p,q,x,y,hp,hpn,hqn,hxn,hyn,he,rfl⟩
  let a : GridPoint n := (0,0)
  let b : GridPoint n := (⟨p,by omega⟩,⟨q,by omega⟩)
  let c : GridPoint n := (⟨x,by omega⟩,⟨y,by omega⟩)
  refine ⟨(a,b,c),⟨by omega,?_⟩,?_⟩
  · simp only [a,b,c,twiceArea,Fin.val_zero,Nat.cast_zero,sub_zero]
    apply Int.natAbs_eq_iff.mpr
    left
    apply sub_eq_iff_eq_add'.mpr
    exact_mod_cast he
  · simp only [a,b,c,triangleSignature,squaredLength,Fin.val_zero,Nat.cast_zero,zero_sub,
      Int.natAbs_neg,Int.natAbs_natCast,gap]
    exact sort_perm (List.Perm.refl _)


end OMA.R_oeis_a372916_R1
