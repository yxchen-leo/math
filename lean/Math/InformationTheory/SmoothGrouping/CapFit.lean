module

public import Math.InformationTheory.SmoothGrouping.CapScale

/-!
# Admissibility and the matching upper bound

At positive error, comparison after multiplication by N leaves the
strict factor c^d. This gives (3.4) and also M < N. Neither conclusion
is inferred from a rounded numerical comparison.
-/

@[expose] public section
noncomputable section
open Finset Filter Topology
namespace EntropyGrouping.FiniteCap

variable {B n N : ℕ} {s d a x y : ℝ}


variable {c : ℝ}

theorem capacity (hB : 1 < B) (hd : 1 < d) (hs : 0 < s) (hs1 : s ≤ 1)
    (hc : 1 < c) (M : ℕ → ℕ) (x : ℕ → ℝ)
    (hm : Tendsto (fun i => (M i:ℝ) * scale B d s i) atTop (𝓝 ((1-peak B d)/c)))
    (hx : Tendsto (fun i => x i/scale B d s i) atTop (𝓝 c))
    (hz : Tendsto x atTop (𝓝 0))
    (he : ∀ᶠ i in atTop, 0 < x i ∧ ((M i:ℝ)-1)*x i = 1-peak B d) :
    ∀ᶠ i in atTop, M i < i ∧
      (1-s)*(peak B d ^ d + (1-peak B d)*x i^(d-1)) ≤ ((i:ℝ)-M i)*s*x i^d := by
  let a := peak B d
  let b := 1-a
  let v := scale B d s
  have ha : 0 < a := (peak_range hB hd).1
  have hb : 0 < b := sub_pos.mpr (peak_range hB hd).2
  have hd' := zero_lt_one.trans hd
  have hc' := zero_lt_one.trans hc
  rcases hs1.eq_or_lt with rfl | hsl
  · have ht : b/c < b := (div_lt_iff₀ hc').mpr (by nlinarith)
    filter_upwards [hm.eventually_lt_const ht,eventually_gt_atTop 0,he] with i hi hi' hi''
    have hv := scale_pos hB hd hs le_rfl hi'
    have heq : (i:ℝ)*scale B d 1 i = b := by
      rw [scale,ite_eq_left rfl,mul_div_cancel₀ _ (by positivity)]
    have hmi : (M i:ℝ) < i := lt_of_mul_lt_mul_right (hi.trans_eq heq.symm) hv.le
    refine ⟨by exact_mod_cast hmi,?_⟩
    rw [sub_self,zero_mul]
    exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hmi.le) hs.le) (Real.rpow_nonneg hi''.1.le _)
  · let w := (1-s)*a^d
    have hw : 0 < w := mul_pos (sub_pos.mpr hsl) (Real.rpow_pos_of_pos ha _)
    have lim0 := power_zero (sub_pos.mpr hd) hz
    have lim1 : Tendsto (fun i => (1-s)*(a^d+b*x i^(d-1))+
        ((b+x i)*s)*x i^(d-1)) atTop (𝓝 w) := by
      have h := ((tendsto_const_nhds (x := a^d)).add (lim0.const_mul b)).const_mul (1-s)
      simpa only [mul_zero,add_zero] using h.add (((hz.const_add b).mul_const s).mul lim0)
    have lim2 : Tendsto (fun i => w*(x i / v i)^d) atTop (𝓝 (w*c^d)) :=
      (hx.rpow_const (Or.inl hc'.ne')).const_mul w
    have hlt : w < w*c^d := lt_mul_of_one_lt_right hw (Real.one_lt_rpow hc hd')
    filter_upwards [smaller_eventually lim1 lim2 hlt,he,eventually_gt_atTop 0] with i hi hi' hn
    have hv : 0 < v i := scale_pos hB hd hs hsl.le hn
    have hpow : w * (x i / v i)^d = (i:ℝ)*s*x i^d := by
      have ht : (i:ℝ)*s*v i^d = w := scale_power hB hd hs hsl hn
      rw [← ht,Real.div_rpow hi'.1.le hv.le]
      have hv' := Real.rpow_pos_of_pos hv d
      field_simp
    have hx' : (M i:ℝ) * x i = b + x i := by
      have h : ((M i:ℝ)-1)*x i = b := hi'.2
      linarith only [h]
    have heq : ((b+x i)*s)*x i^(d-1) = (M i:ℝ)*s*x i^d := by
      rw [← hx',← power_mul hd hi'.1.le]
      ring
    rw [hpow,heq] at hi
    have hineq : (1-s)*(a^d+b*x i^(d-1)) < ((i:ℝ)-M i)*s*x i^d := by
      linarith only [hi]
    have h0 : 0 < (1-s)*(a^d+b*x i^(d-1)) :=
      mul_pos (sub_pos.mpr hsl) (add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos ha _)
        (mul_nonneg hb.le (Real.rpow_nonneg hi'.1.le _)))
    have hmi : (M i:ℝ) < i :=
      sub_pos.mp (pos_of_mul_pos_left (pos_of_mul_pos_left
        (h0.trans hineq) (Real.rpow_nonneg hi'.1.le _)) hs.le)
    exact ⟨by exact_mod_cast hmi,hineq.le⟩

theorem matching_family (hB : 1 < B) (hd : 1 < d) (hs : 0 < s) (hs1 : s ≤ 1)
    (hc : 1 < c) :
    ∃ x : ℕ → ℝ, Tendsto (fun i => x i/scale B d s i) atTop (𝓝 c) ∧
      Tendsto x atTop (𝓝 0) ∧ ∀ᶠ i in atTop, 0 < x i ∧
        limitValue B d - optimum B d s i ≤ slope B d*x i + (1-peak B d)*x i^(d-1) := by
  obtain ⟨l,_,hl,hg⟩ := gain_witness hB hd
  let v := scale B d s
  let b := 1-peak B d
  let M := lengthAt B l b c v
  let x := height B l b c v
  have hb : 0 < b := sub_pos.mpr (peak_range hB hd).2
  have hv : ∀ᶠ i in atTop, 0 < v i :=
    (eventually_gt_atTop 0).mono fun _ i => scale_pos hB hd hs hs1 i
  obtain ⟨hm,hx,hz,he⟩ := rounding (Nat.zero_lt_of_lt hB) l hb
    (zero_lt_one.trans hc) (scale_limit B hd s) hv
  have hfit := capacity hB hd hs hs1 hc M x hm hx hz (he.mono fun _ i => i.2)
  refine ⟨x,hx,hz,?_⟩
  filter_upwards [he,hfit,hz.eventually_lt_const (peak_range hB hd).1] with i h1 h2 h3
  exact ⟨h1.2.1,flat_bound hB hd hs hs1 h1.1 hl rfl h2.1 h1.2.1.le h3.le h1.2.2 hg h2.2⟩

theorem optimum_limit (hB : 1 < B) (hd : 1 < d) (hs : 0 < s) (hs1 : s ≤ 1) :
    Tendsto (optimum B d s) atTop (𝓝 (limitValue B d)) := by
  obtain ⟨x,_,hz,he⟩ := matching_family hB hd hs hs1 (by norm_num : (1:ℝ) < 2)
  have h := (hz.const_mul (slope B d)).add ((power_zero (sub_pos.mpr hd) hz).const_mul
    (1-peak B d))
  have ht := (tendsto_const_nhds (x := limitValue B d)).sub h
  simp only [mul_zero,add_zero,sub_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds ?_ ?_
  · filter_upwards [he] with i hi
    exact sub_le_comm.mp hi.2
  · filter_upwards [eventually_gt_atTop 0] with i hi
    exact optimum_upper (Nat.zero_lt_of_lt hB) hd hs hs1 hi

end EntropyGrouping.FiniteCap
