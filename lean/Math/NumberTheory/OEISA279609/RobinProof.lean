module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.NumberTheory.OEISA279609.Oscillation
public import Math.NumberTheory.OEISA279609.Finite
public import Math.NumberTheory.OEISA279609.ForwardCore
public import Math.NumberTheory.OEISA279609.PaperLemmas
public import Math.NumberTheory.OEISA279609.RobinRows
public import Math.NumberTheory.OEISA279609.Startup

@[expose] public section

/-!
# The two analytic statements used in Section 3

Equation (4) uses the short startup check, the CA ledger, the upper
envelope on adjacent CA numbers, and Robin1984 at large heights.
Equation (5) follows from Proposition 5 and a lower bound for B.
Neither proof imports a declaration asserting the Riemann hypothesis.
-/
namespace A279609Robin
open Real Filter Set OMA.S_oeis_a279609 A279609Converse A279609Enumeration
open A279609Product A279609Finite
open ArithmeticFunction (sigma)

/-- The CA number used to bracket integers in the middle range. -/
theorem anchor : IsCA 55440 := by
  have hu := start_two maximizers (below order steps)
  have ho := order
  have hs := steps
  rw [show multipliers = 3::2::5::2::3::7::2::11::multipliers.drop 8 from rfl] at ho hs
  have a := (advance_reached maximizers hu ho hs).2
  have b := (advance_reached maximizers a ho.2 hs.2.2).2
  have c := (advance_reached maximizers b ho.2.2 hs.2.2.2.2).2
  have d := (advance_reached maximizers c ho.2.2.2 hs.2.2.2.2.2.2).2
  have e := (advance_reached maximizers d ho.2.2.2.2 hs.2.2.2.2.2.2.2.2).2
  have f := (advance_reached maximizers e ho.2.2.2.2.2 hs.2.2.2.2.2.2.2.2.2.2).2
  have g := (advance_reached maximizers f ho.2.2.2.2.2.2 hs.2.2.2.2.2.2.2.2.2.2.2.2).2
  exact (advance_reached maximizers g ho.2.2.2.2.2.2.2 hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2).2.ca

theorem good_of_native {n : ℕ} (hn : 0 < n) (h : Robin1984.Core.NativeRobinInequality n) :
    Good n := by
  unfold Good
  apply (div_le_iff₀ (Nat.cast_pos.mpr hn)).mpr
  rw [mul_right_comm]
  exact h.le

theorem good_on_CA (rh : RiemannHypothesis) {n : ℕ} (hn : 5040 < n) (hc : IsCA n) :
    Good n := by
  rcases le_or_gt n A279609Extended.v with h | h
  · exact good_CA hn hc (A279609Forward.twelve_dvd hc hn) h
  apply good_of_native (by omega)
  exact Robin1984.nativeRobinInequality_of_RH_large_log rh
    (A279609Extended.v_log.trans (log_le_log (Nat.cast_pos.mpr A279609Extended.v_pos)
      (Nat.cast_le.mpr h.le)))

/-- Equation (4), including the entire finite range above 5040. -/
theorem equation4 (rh : RiemannHypothesis) : OMA.R_oeis_a279609_R1.H3 := by
  intro k hk
  by_cases hsmall : k < 720720
  · exact good_of_native (by omega) (A279609Startup.initial_robin hk hsmall)
  by_cases hc : IsCA k
  · exact good_on_CA rh hk hc
  obtain ⟨m,n,hm,hmk,hkn,hcm,hcn,hgap⟩ :=
    bracket maximizers anchor (by omega : 55440 ≤ k) hc
  let q : ℝ → ℝ := fun x => exp eulerMascheroniConstant * log x
  have hq : ConcaveOn ℝ (Ioi 0) q :=
    strictConcaveOn_log_Ioi.concaveOn.smul (exp_pos _).le
  have hpos : 0 < log m := log_pos (by exact_mod_cast hcm.1)
  exact A279609PaperReview.lemma3_integer hcm hcn (hmk.trans hkn) hgap
    (hq.subset (fun _ hx => hpos.trans_le hx.1) (convex_Icc _ _))
    (good_on_CA rh (by omega) hcm) (good_on_CA rh (by omega) hcn) k hmk.le hkn.le

/-- Equation (5), expressed as an infinite set of positive integers. -/
theorem equation5 (h : ¬ RiemannHypothesis) :
    ∃ c β : ℝ, 0 < c ∧ 0 < β ∧ β < 1/2 ∧
      Set.Infinite {k : ℕ | 3 ≤ k ∧
        exp eulerMascheroniConstant * log (log k) + c * log (log k) / (log k)^β ≤
          (sigma 1 k:ℝ) / k} := by
  obtain ⟨b,β,hb,hβ,hhalf,hinf⟩ := proposition5 h
  refine ⟨b,β,hb,hβ,hhalf,Nat.frequently_atTop_iff_infinite.mp ?_⟩
  have hfr := Nat.frequently_atTop_iff_infinite.mpr hinf
  apply (hfr.and_eventually (eventually_ge_atTop 3)).mono
  rintro n ⟨⟨_,hd⟩,hn⟩
  have hpos : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  have H : (0:ℝ) < harmonic n := Rat.cast_pos.mpr (harmonic_pos (by omega))
  refine ⟨hn,(le_div_iff₀ hpos).mpr ?_⟩
  unfold D B at hd
  simp only [div_eq_mul_inv] at hd ⊢
  linarith only [H, hd, Robin1984.robinBound_le_exp_harmonic_mul_log_harmonic hn]

end A279609Robin

#print axioms A279609Robin.equation4
#print axioms A279609Robin.equation5
