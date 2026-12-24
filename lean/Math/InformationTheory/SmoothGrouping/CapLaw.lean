module

public import Math.InformationTheory.SmoothGrouping.CapLimits

/-!
# The finite-alphabet asymptotic

The quotient below uses the sum of the two scales in its denominator.
It does not assert an error smaller than the smaller term. In particular,
both coefficients survive at d = 2.
-/

@[expose] public section
noncomputable section
open Finset Filter Topology
namespace EntropyGrouping.FiniteCap

variable {B n N : ℕ} {s d a x y : ℝ}


variable {ε ρ : ℝ}

theorem near_one (L T r : ℝ) (he : 0 < ε) :
    ∃ c : ℝ, 1 < c ∧ L*c < L+ε ∧ T*c^r < T+ε := by
  have h : Tendsto (fun x : ℝ => x) (𝓝[>] 1) (𝓝 1) := tendsto_nhdsWithin_of_tendsto_nhds
    tendsto_id
  have h₁ := h.const_mul L
  have h₂ := (h.rpow_const (p := r) (Or.inl one_ne_zero)).const_mul T
  rw [mul_one] at h₁
  rw [Real.one_rpow,mul_one] at h₂
  have h₃ : ∀ᶠ x : ℝ in 𝓝[>] 1, 1 < x := self_mem_nhdsWithin
  exact (h₃.and ((h₁.eventually_lt_const (lt_add_of_pos_right _ he)).and
    (h₂.eventually_lt_const (lt_add_of_pos_right _ he)))).exists

theorem upper_with_tolerance (hB : 1 < B) (hd : 1 < d) (hs : 0 < s) (hs1 : s ≤ 1)
    (he : 0 < ε) :
    ∀ᶠ i in atTop, limitValue B d - optimum B d s i <
      (slope B d+ε) * scale B d s i + (1-peak B d+ε)*scale B d s i^(d-1) := by
  obtain ⟨c,hc,hℓ,ht⟩ := near_one (slope B d) (1-peak B d) (d-1) he
  obtain ⟨x,hx,_,hh⟩ := matching_family hB hd hs hs1 hc
  have hl := (hx.const_mul (slope B d)).eventually_lt_const hℓ
  have hz := ((hx.rpow_const (Or.inr (sub_nonneg.mpr hd.le))).const_mul (1-peak B d)
    ).eventually_lt_const ht
  filter_upwards [hl,hz,hh,eventually_gt_atTop 0] with i h1 h2 hi hn
  have hv := scale_pos hB hd hs hs1 hn
  rw [← mul_div_assoc,div_lt_iff₀ hv] at h1
  rw [Real.div_rpow hi.1.le hv.le,← mul_div_assoc,
    div_lt_iff₀ (Real.rpow_pos_of_pos hv _)] at h2
  exact hi.2.trans_lt (add_lt_add h1 h2)

theorem lower_with_tolerance (hB : 1 < B) (hd : 1 < d) (hs : 0 < s) (hs1 : s ≤ 1)
    (he : 0 < ε) :
    ∀ᶠ i in atTop, (slope B d-ε) * scale B d s i + (1-peak B d-ε)*scale B d s i^(d-1) <
      limitValue B d - optimum B d s i := by
  obtain ⟨L,T,hL,hT,h⟩ := lower_coefficients hB hd hs hs1
  filter_upwards [h,hL.eventually_const_lt (sub_lt_self _ he),
    hT.eventually_const_lt (sub_lt_self _ he),eventually_gt_atTop 0] with i hi hl ht hn
  have hv := scale_pos hB hd hs hs1 hn
  exact (add_lt_add (mul_lt_mul_of_pos_right hl hv)
    (mul_lt_mul_of_pos_right ht (Real.rpow_pos_of_pos hv _))).trans_le hi

/-- Theorem 3.1, equation (3.2), with d = 1 + ρ and s = 1 - ε. -/
theorem loss_asymptotic (hB : 1 < B) (hd : 1 < d) (hs : 0 < s) (hs1 : s ≤ 1) :
    Tendsto (fun i : ℕ =>
      (limitValue B d - optimum B d s i -
        (slope B d*scale B d s i + (1-peak B d)*scale B d s i^(d-1))) /
        (scale B d s i + scale B d s i^(d-1))) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro δ hδ
  filter_upwards [upper_with_tolerance hB hd hs hs1 hδ,
    lower_with_tolerance hB hd hs hs1 hδ,eventually_gt_atTop 0] with i h₁ h₂ hn
  have hv := scale_pos hB hd hs hs1 hn
  have hv' := add_pos hv (Real.rpow_pos_of_pos hv (d-1))
  rw [Real.dist_eq,sub_zero,abs_lt,lt_div_iff₀ hv',div_lt_iff₀ hv']
  constructor
  · linarith only [h₂]
  · linarith only [h₁]

/-- Original variables and both branches of the scale. The maximization
is over all sources of size at most N, before truncating the probabilities. -/
theorem finite_alphabet_asymptotic (B : ℕ) (ρ ε : ℝ) (hB : 1 < B)
    (hr : 0 < ρ) (he : 0 ≤ ε) (he1 : ε < 1) :
    let d := 1+ρ
    let s := 1-ε
    let a := peak B d
    let v (N : ℕ) := if ε = 0 then (1-a)/N else a*(ε/(s*N))^(1/d)
    Tendsto (fun N : ℕ =>
      (constantOf d (factor B d) - optimum B d s N -
        (d*top B d^ρ*cost B d*v N + (1-a)*v N^ρ)) /
          (v N + v N^ρ)) atTop (𝓝 0) := by
  intro d s a v
  have hd : 1 < d := lt_add_of_pos_right _ hr
  have hs : 0 < s := sub_pos.mpr he1
  have hs1 : s ≤ 1 := sub_le_self _ he
  have e : scale B d s = v := by
    funext i
    have h : s = 1 ↔ ε = 0 := by unfold s; constructor <;> intro <;> linarith
    simp only [scale,v,h,show 1-s = ε by unfold s;ring]
    rfl
  have h := loss_asymptotic hB hd hs hs1
  unfold slope limitValue at h
  rw [e,show d-1=ρ by unfold d;ring] at h
  exact h

end EntropyGrouping.FiniteCap
