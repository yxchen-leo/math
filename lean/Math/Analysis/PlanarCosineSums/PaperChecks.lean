module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Analysis.PlanarCosineSums.Main

/-!
# Further checks for the planar cosine paper

This file imports the published solution. No compared declaration uses this file.
The independent statements and all nineteen project modules are unchanged.
-/

@[expose] public section
noncomputable section

namespace PlanarAudit
open Real HexWave

/-- Reduction of an arbitrary phase preserves both the summand and its squared weight. -/
theorem phase (a φ : ℝ) :
    ∃ b ψ : ℝ, ψ ∈ Set.Ico 0 π ∧ b^2 = a^2 ∧
      ∀ t : ℝ, b * cos (t + ψ) = a * cos (t + φ) := by
  obtain ⟨n, hn, _⟩ := existsUnique_sub_zsmul_mem_Ico (show (0:ℝ) < 2*π by positivity) φ 0
  rw [zero_add, zsmul_eq_mul] at hn
  let β := φ - (n:ℝ)*(2*π)
  have hβ : ∀ t : ℝ, cos (t + β) = cos (t + φ) := by
    intro t
    rw [← cos_add_int_mul_two_pi (t + β) n, show t+β+(n:ℝ)*(2*π) = t + φ by dsimp [β]; ring]
  change β ∈ Set.Ico 0 (2*π) at hn
  by_cases h : β < π
  · exact ⟨a, β, ⟨hn.1,h⟩, rfl, fun t => by rw [hβ]⟩
  refine ⟨-a, β - π, ⟨by linarith, by linarith [hn.2]⟩, neg_sq a, ?_⟩
  intro t
  rw [← add_sub_assoc, Real.cos_sub_pi, hβ, neg_mul_neg]

theorem reduce_phases {N : ℕ} (a θ φ : Fin N → ℝ) :
    ∃ b ψ : Fin N → ℝ, (∀ i, ψ i ∈ Set.Ico 0 π) ∧
      (∑ i, b i ^ 2) = (∑ i, a i ^ 2) ∧
      PlanarCosineSumsClaim.wave b θ ψ = PlanarCosineSumsClaim.wave a θ φ := by
  choose b ψ hψ h2 hw using fun i => phase (a i) (φ i)
  refine ⟨b, ψ, hψ, Finset.sum_congr rfl (fun i _ => h2 i), ?_⟩
  funext z
  exact Finset.sum_congr rfl (fun i _ => hw i _)

/-- The two periods in Section 1 have a nonzero determinant. -/
theorem independent_periods :
    (∀ z : ℝ × ℝ, PlanarCosineSumsClaim.hex (z + (2*π,2*π/√3)) =
        PlanarCosineSumsClaim.hex z ∧
      PlanarCosineSumsClaim.hex (z + (-2*π,2*π/√3)) =
        PlanarCosineSumsClaim.hex z) ∧
    (2*π)*(2*π/√3) - (-2*π)*(2*π/√3) ≠ 0 := by
  refine ⟨HexWave.hex_periods, ?_⟩
  rw [neg_mul, neg_mul, sub_neg_eq_add]
  positivity

/-- Section 5 excludes the endpoint as well as every larger value.
The main proof only uses the weak inequality. -/
theorem class_large_strict {a b c x w : ℝ}
    (ha : 1 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hab : b ≤ a) (hac : c ≤ a)
    (h : a^2+b^2+c^2 = 3) (hw : 3*w = a+b+c) (hx : 0 < x) (h1 : x ≤ 1)
    (hi : ∀ z : ℝ, 0 ≤ z → z ≤ 1 →
      x*(a*z + Real.sqrt (b^2+c^2-2*b*c*z)) < 3/2*(1-9/20*(1-x^2)))
    (cor : 13/60*(1-x^2) ≤ (1-x*w)*(1-193/200*(x*w))) : x < 4/5 := by
  have hu := class_large ha hb hc hab hac h hw hx h1 hi cor
  by_contra! hbad
  have W := big_spread ha hb hc h hw hbad h1 hi
  obtain ⟨_, w1, _⟩ := lBound (show 0 ≤ a by linarith) hb hc h hw
  have hp : 3/4 ≤ x*w := by nlinarith
  have hpx : x*w ≤ 1 := by nlinarith
  have bound := mul_le_mul (show 1-x*w ≤ 1-(3:ℝ)/4 by linarith)
    (show 1-193/200*(x*w) ≤ 1-193/200*(3:ℝ)/4 by linarith) (by linarith) (by norm_num)
  nlinarith [show x = 4/5 from le_antisymm hu hbad]

/-- Endpoint comparison for the majorant of the contribution in Section 6. -/
theorem strict_majorant {x l w : ℝ}
    (hx : 0 ≤ x) (hs : x ≤ 4/5) (hw : w ≤ 1) (hl : l ≤ 1)
    (hcases : l ≤ 2/3 ∨ l ≤ 4*w-3)
    (cor : 13/60*(1-x^2) ≤ (1-x*w)*(1-193/200*(x*w))) :
    2/3*x^2+4/9*x*(7/3-x)*l < 159/200 := by
  have hy : 0 ≤ 7/3-x := by linarith
  by_cases hal : x ≤ 2/3
  · have h1 := mul_nonneg (sub_nonneg.mpr hl) (mul_nonneg hx hy)
    have h2 := mul_nonneg (sub_nonneg.mpr hal) hx
    have : 2/3*x^2+4/9*x*(7/3-x)*l ≤ 64/81 := by linarith only [h1,h2,hal]
    exact this.trans_lt (by norm_num)
  rcases hcases with small | big
  · have h1 := mul_nonneg (sub_nonneg.mpr small) (mul_nonneg hx hy)
    have h2 := mul_nonneg (sub_nonneg.mpr hs) hx
    have : 2/3*x^2+4/9*x*(7/3-x)*l ≤ 64/81 := by linarith only [h1,h2,hs]
    exact this.trans_lt (by norm_num)
  have hmid := mul_nonneg (show 0 ≤ x-2/3 by linarith) (sub_nonneg.mpr hs)
  have hline : x*w < 101/200*x + 33/100 := by
    have p1 : x*w ≤ 1 := by nlinarith
    by_contra! hbad
    have hh := mul_le_mul (show 1-x*w ≤ 1-(101/200*x+33/100) by linarith)
      (show 1-193/200*(x*w) ≤ 1-193/200*(101/200*x+33/100) by linarith)
      (by linarith) (by linarith)
    linarith only [cor,hh,hmid,hal,hs]
  have hc : x*l ≤ 4*(101/200*x+33/100)-3*x := by
    linarith only [mul_le_mul_of_nonneg_left big hx,hline]
  linarith only [mul_le_mul_of_nonneg_left hc hy,hmid,hal,hs]

/-- Strict version of the final scalar comparison, retaining the rational 159/200. -/
theorem class_small_strict {a b c x w : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : a^2+b^2+c^2 = 3) (hw : 3*w = a+b+c) (hx : 0 ≤ x) (hs : x ≤ 4/5)
    (cor : 13/60*(1-x^2) ≤ (1-x*w)*(1-193/200*(x*w))) :
    2/3*x^2*((a^4+b^4+c^4)/9) + 28/27*x*(a*b*c) < 159/200 := by
  obtain ⟨_,w1,L,hl,P⟩ := lBound ha hb hc h hw
  have e := mul_le_mul_of_nonneg_left P (sq_nonneg x)
  linarith only [e, strict_majorant hx hs w1 L hl cor]

/-- Numerator coefficients in ascending powers. The positive denominator is shared. -/
structure Data where
  num : List ℤ
  den : ℕ

noncomputable def expand (r : Data) (t : ℝ) : ℝ :=
  r.num.foldr (fun (c : ℤ) u => (c : ℝ) + t * u) 0 / r.den

def rowQ : Data := ⟨[671655,29803,-11489,5400,-1818,267],1000000⟩

theorem rowQ_eq (t : ℝ) : expand rowQ t = q t := by
  simp only [expand, rowQ, List.foldr, q]
  push_cast
  ring

def rowD : Data :=
  ⟨[57430416700,4004440290,-264036674968,154404414572,412168996041,-536639531472,
    228511165900,-35087203200,1698983649,-694090014,181855782,-28432296,1996092], 4000000000000⟩

set_option maxHeartbeats 1000000 in
theorem rowD_eq (t : ℝ) : expand rowD t = (t+gp t)*(2*t+gp t)-(2+gpp t)*major t := by
  simp only [expand, rowD, List.foldr, gp, gpp, major, q]
  push_cast
  ring

def rowH : Data :=
  ⟨[31358,-113085,104787,-5574,1205], 100000⟩

theorem rowH_eq (t : ℝ) : expand rowH t = hp t := by
  simp only [expand, rowH, List.foldr, hp]
  push_cast
  ring

def rowGap : Data :=
  ⟨[5073637650,937330605,-8858088771,-1939704058,20270600214,-5415985713,
    -9872324367,6991062141,-1934225565,295996473,-24969303,1930410], 600000000000⟩

set_option maxHeartbeats 1000000 in
theorem rowGap_eq (t : ℝ) : expand rowGap t = tgt t-major t*hp t+t*hpInt t := by
  simp only [expand, rowGap, List.foldr, tgt, hp, hpInt, major, q]
  push_cast
  ring

def rowBound : Data :=
  ⟨[41725,94295,117051,-49978,19890,-4971,534], 2000000⟩

theorem rowBound_eq (t : ℝ) : expand rowBound t = 9/4-11/20*(1+t)-(5/2-t)*q t := by
  simp only [expand, rowBound, List.foldr, q]
  push_cast
  ring

def rowCubic : Data :=
  ⟨[5284718494769082753,-1591826344467747147,270600740354304936,
    -35413038705058576], 1871100000000000000⟩

theorem rowCubic_eq (t : ℝ) : expand rowCubic t = cubic t := by
  simp only [expand, rowCubic, List.foldr, cubic]
  push_cast
  ring

/-- Form one new row in the Bernstein basis by Horner's rule.
Here A/d, B/d are the two ends of the subinterval. At degree n the
common multiplier of all the Bernstein coefficients is den · d^n · n!. -/
def hornerRow (A B : ℤ) (d : ℕ) : List ℤ → List ℤ
  | [] => []
  | [c] => [c]
  | c :: q :: cs =>
      let prev := hornerRow A B d (q :: cs)
      let n := cs.length + 1
      let scale := d ^ n * n.factorial
      (List.range (n+1)).map fun k =>
        c * (scale : ℤ) + ((n-k : ℕ) : ℤ)*A*prev[k]?.getD 0 +
          (k : ℤ)*B*(0 :: prev)[k]?.getD 0

def floors (r : Data) (m d : ℕ) (x step : ℤ) : List ℤ :=
  let n := r.num.length - 1
  let scale := r.den * d ^ n * n.factorial
  (List.range m).flatMap fun (j : ℕ) =>
    let A := x + step * (j : ℤ)
    (hornerRow A (A+step) d r.num).map fun k => (1000000*k) / (scale : ℤ)

def floorCheck (r : Data) (m d : ℕ) (x step v : ℤ) : Bool :=
  let vs := floors r m d x step
  vs.length == m * r.num.length && vs.all (v ≤ ·) && vs.contains v

def gridCheck (r : Data) (v : ℤ) : Bool := floorCheck r 64 128 (-128) 7 v

theorem cubic_floor : floorCheck rowCubic 1 1 0 1 2099342 = true := by
  decide +kernel

set_option maxHeartbeats 4400000 in
theorem q_floor : gridCheck rowQ 622878 = true := by
  decide +kernel

set_option maxHeartbeats 7500000 in
theorem contact_floor : gridCheck rowD 3930 = true := by
  decide +kernel

set_option maxHeartbeats 7500000 in
theorem h_floor : gridCheck rowH 72 = true := by
  decide +kernel

set_option maxHeartbeats 7500000 in
theorem gap_floor : gridCheck rowGap 6306 = true := by
  decide +kernel

set_option maxHeartbeats 7500000 in
theorem bnd_floor : gridCheck rowBound 12687 = true := by
  decide +kernel

/-- The Bernstein basis used to interpret the integer computation. -/
def weight (n k : ℕ) (z : ℝ) : ℝ :=
  (n.choose k : ℝ)*z^k*(1-z)^(n-k)

lemma weight_sum (n : ℕ) (z : ℝ) :
    ∑ k ∈ Finset.range (n+1), weight n k z = 1 := by
  have h := add_pow z (1-z) n
  rw [show z+(1-z) = 1 by ring, one_pow] at h
  rw [h]
  refine Finset.sum_congr rfl ?_
  intro k _
  unfold weight
  ring

lemma weight_left {n k : ℕ} (h : k ≤ n) (z : ℝ) :
    ((n+1-k : ℕ) : ℝ)*weight (n+1) k z =
      ((n:ℝ)+1)*(1-z)*weight n k z := by
  have e := congrArg (fun v : ℕ => (v:ℝ)) (Nat.choose_mul_succ_eq n k)
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] at e
  unfold weight
  rw [show n+1-k = n-k+1 by omega, pow_succ]
  rw [show n+1-k = n-k+1 by omega] at e
  linear_combination -z^k * (1-z)^(n-k) * (1-z) * e

lemma weight_right (n k : ℕ) (z : ℝ) :
    ((k:ℝ)+1)*weight (n+1) (k+1) z = ((n:ℝ)+1)*z*weight n k z := by
  have e := congrArg (fun v : ℕ => (v:ℝ)) (Nat.add_one_mul_choose_eq n k)
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] at e
  unfold weight
  rw [show n+1-(k+1) = n-k by omega, pow_succ]
  linear_combination -z^k*z*(1-z)^(n-k)*e

def value (n : ℕ) (v : List ℤ) (z : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n+1), weight n k z * ((v[k]?.getD 0 : ℤ) : ℝ)

lemma left_value (n : ℕ) (v : List ℤ) (z : ℝ) :
    (∑ k ∈ Finset.range (n+2), weight (n+1) k z *
      (((n+1-k : ℕ) : ℝ) * ((v[k]?.getD 0 : ℤ) : ℝ))) =
    ((n:ℝ)+1)*(1-z)*value n v z := by
  rw [Finset.sum_range_succ, Nat.sub_self, Nat.cast_zero, zero_mul, mul_zero, add_zero]
  unfold value
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro k hk
  have h := weight_left (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) z
  rw [mul_left_comm, ← mul_assoc, h, mul_assoc]

lemma right_value (n : ℕ) (v : List ℤ) (z : ℝ) :
    (∑ k ∈ Finset.range (n+2), weight (n+1) k z *
      ((k:ℝ) * (((0::v)[k]?.getD 0 : ℤ) : ℝ))) =
    ((n:ℝ)+1)*z*value n v z := by
  rw [Finset.sum_range_succ', Nat.cast_zero, zero_mul, mul_zero, add_zero]
  unfold value
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro k _
  rw [Nat.cast_succ, List.getElem?_cons_succ, mul_left_comm, ← mul_assoc, weight_right, mul_assoc]

lemma value_step (n : ℕ) (c A B : ℤ) (v : List ℤ) (z : ℝ) :
    value (n+1) ((List.range (n+2)).map fun k =>
        c + ((n+1-k : ℕ) : ℤ)*A*v[k]?.getD 0 +
          (k : ℤ)*B*(0 :: v)[k]?.getD 0) z =
      c + ((n:ℝ)+1)*((A:ℝ)*(1-z)+B*z)*value n v z := by
  let l := ∑ k ∈ Finset.range (n+2), weight (n+1) k z *
    (((n+1-k : ℕ) : ℝ) * ((v[k]?.getD 0 : ℤ) : ℝ))
  let r := ∑ k ∈ Finset.range (n+2), weight (n+1) k z *
    ((k:ℝ) * (((0::v)[k]?.getD 0 : ℤ) : ℝ))
  calc
    _ = (∑ k ∈ Finset.range (n+2), weight (n+1) k z)*(c:ℝ) + A*l + B*r := by
      unfold value l r
      rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_
      intro k hk
      rw [List.getElem?_map, List.getElem?_range (Finset.mem_range.mp hk)]
      simp only [Option.map_some, Option.getD_some]
      push_cast
      ring
    _ = _ := by
      unfold l r
      rw [weight_sum, left_value, right_value]
      ring

/-- The integer recurrence represents the original polynomial on the given interval.
The identity is valid for arbitrary integer coefficients and every positive scale. -/
theorem horner_correct (A B : ℤ) (d : ℕ) (hd : 0 < d) (z : ℝ) (c : ℤ) (cs : List ℤ) :
    value cs.length (hornerRow A B d (c :: cs)) z =
      ((d ^ cs.length * cs.length.factorial : ℕ) : ℝ) *
      (c :: cs).foldr (fun (q : ℤ) u => (q:ℝ) + ((A:ℝ)*(1-z)+B*z) / d * u) 0 := by
  induction cs generalizing c with
  | nil => simp [hornerRow, value, weight]
  | cons q cs ih =>
    rw [List.length_cons, hornerRow]
    rw [value_step, ih]
    simp only [List.foldr_cons, Nat.factorial_succ, pow_succ]
    push_cast
    field_simp

/-- A positive result identifies the exact least integer part across all the
subintervals and all indices, with the expected number of entries. -/
theorem least_floor {r : Data} {m d : ℕ} {x step v : ℤ}
    (pass : floorCheck r m d x step v = true) :
    (floors r m d x step).length = m * r.num.length ∧
    IsLeast {u : ℤ | u ∈ floors r m d x step} v := by
  simp only [floorCheck, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    decide_eq_true_eq, List.contains_iff_mem] at pass
  exact ⟨pass.1.1,pass.2,fun _ hu => pass.1.2 _ hu⟩

/-- The reported value v bounds every scaled coefficient from below. At least
one of them lies strictly below the next integer v+1. -/
theorem floor_bounds {r : Data} {m d : ℕ} {x step v : ℤ}
    (pass : floorCheck r m d x step v = true) (hd : 0 < d) (hr : 0 < r.den) :
    let n := r.num.length - 1
    let s : ℤ := ↑(r.den * d ^ n * n.factorial)
    let rows := fun j : ℕ => hornerRow (x + step * j) (x + step * j + step) d r.num
    (∀ j < m, ∀ t ∈ rows j, v*s ≤ 1000000*t) ∧
      ∃ j < m, ∃ t ∈ rows j, 1000000*t < (v+1)*s := by
  intro n s rows
  have hs : 0 < s := by unfold s; exact_mod_cast Nat.mul_pos (Nat.mul_pos hr (pow_pos hd _)) (Nat.factorial_pos _)
  obtain ⟨hmem,hlo⟩ := (least_floor pass).2
  change v ∈ floors r m d x step at hmem
  simp only [floors, List.mem_flatMap, List.mem_map, List.mem_range] at hmem
  constructor
  · intro j hj t ht
    apply (Int.le_ediv_iff_mul_le hs).mp
    apply hlo
    exact List.mem_flatMap.mpr ⟨j,List.mem_range.mpr hj,List.mem_map.mpr ⟨t,ht,rfl⟩⟩
  obtain ⟨j,hj,t,ht,eq⟩ := hmem
  refine ⟨j,hj,t,ht, (Int.ediv_lt_iff_lt_mul hs).mp ?_⟩
  change 1000000*t / s = v at eq
  rw [eq]
  exact lt_add_one v

/-- Divide by the same integer as in floors to obtain the polynomial value. -/
theorem interval_correct (A B : ℤ) (d : ℕ) (hd : 0 < d) (z : ℝ)
    (c : ℤ) (cs : List ℤ) (den : ℕ) :
    value cs.length (hornerRow A B d (c :: cs)) z /
      ((den*d^cs.length*cs.length.factorial : ℕ) : ℝ) =
      expand ⟨c::cs,den⟩ (((A:ℝ)*(1-z)+B*z)/d) := by
  rw [horner_correct A B d hd]
  have h : ((d^cs.length*cs.length.factorial : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.mul_pos (pow_pos hd _) (Nat.factorial_pos _)).ne'
  rw [mul_assoc den, Nat.cast_mul den, mul_comm (den:ℝ), mul_div_mul_left _ _ h]
  rfl

end PlanarAudit
end
