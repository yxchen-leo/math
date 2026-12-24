module

public import Math.InformationTheory.SmoothGrouping.CapFlat

/-!
# Scales and rounding in a prescribed residue class

For any fixed c > 1 the flat tail has height asymptotic to c v_N.
Rounding the number of complete blocks changes the scaled length by
at most B v_N. The factor c is sent to one only after taking N to infinity.
-/

@[expose] public section
noncomputable section
open Finset Filter Topology
namespace EntropyGrouping.FiniteCap

variable {B n N : ℕ} {s d a x y : ℝ}


variable {b c : ℝ} {l : ℕ} {v : ℕ → ℝ}

theorem scale_pos (hB : 1 < B) (hd : 1 < d) (hs : 0 < s) (hs1 : s ≤ 1)
    (hN : 0 < N) : 0 < scale B d s N := by
  obtain ⟨ha,ha1⟩ := peak_range hB hd
  have ht : 0 < (N:ℝ) := by exact_mod_cast hN
  unfold scale
  split
  · exact div_pos (sub_pos.mpr ha1) ht
  · have hs' : 0 < 1-s := sub_pos.mpr (lt_of_le_of_ne hs1 (by assumption))
    exact mul_pos ha (Real.rpow_pos_of_pos (div_pos hs' (mul_pos hs ht)) _)

theorem scale_limit (B : ℕ) (hd : 1 < d) (s : ℝ) :
    Tendsto (scale B d s) atTop (𝓝 0) := by
  have ht : Tendsto (fun i : ℕ => (i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  unfold scale
  by_cases he : s = 1
  · simp only [he,ite_true]
    exact tendsto_const_nhds.div_atTop ht
  · have hpos := one_div_pos.mpr (zero_lt_one.trans hd)
    have h : Tendsto (fun i : ℕ => (1-s)/(s*i)) atTop (𝓝 0) := by
      simp only [← div_div]
      exact tendsto_const_nhds.div_atTop ht
    have h0 := (h.rpow_const (Or.inr hpos.le)).const_mul (peak B d)
    rw [Real.zero_rpow hpos.ne',mul_zero] at h0
    simp only [ite_eq_right he]
    exact h0

theorem scale_power (hB : 1 < B) (hd : 1 < d) (hs : 0 < s) (hs1 : s < 1)
    (hN : 0 < N) :
    (N:ℝ) * s * scale B d s N ^ d = (1-s)*peak B d ^ d := by
  have hN' : 0 < (N:ℝ) := by exact_mod_cast hN
  have ht := (div_pos (sub_pos.mpr hs1) (mul_pos hs hN')).le
  have ha := (peak_range hB hd).1
  rw [scale,ite_eq_right hs1.ne,Real.mul_rpow ha.le (Real.rpow_nonneg ht _),
    one_div,Real.rpow_inv_rpow ht (zero_lt_one.trans hd).ne']
  field_simp

theorem smaller_eventually {f g : ℕ → ℝ} {A C : ℝ}
    (hf : Tendsto f atTop (𝓝 A)) (hg : Tendsto g atTop (𝓝 C))
    (h : A < C) : ∀ᶠ i in atTop, f i < g i := by
  obtain ⟨z,hz,hz'⟩ := exists_between h
  filter_upwards [hf.eventually_lt_const hz,hg.eventually_const_lt hz'] with i hi hi'
  exact hi.trans hi'

theorem power_zero (hd : 0 < d) (hv : Tendsto v atTop (𝓝 0)) :
    Tendsto (fun i => v i ^ d) atTop (𝓝 0) := by
  simpa only [Real.zero_rpow hd.ne'] using hv.rpow_const (Or.inr hd.le)

def blocks (B : ℕ) (b c : ℝ) (v : ℕ → ℝ) (N : ℕ) : ℕ :=
  ⌊(b/c) / (B*v N)⌋₊

def lengthAt (B l : ℕ) (b c : ℝ) (v : ℕ → ℝ) (N : ℕ) : ℕ :=
  B * blocks B b c v N + l

def height (B l : ℕ) (b c : ℝ) (v : ℕ → ℝ) (N : ℕ) : ℝ :=
  b / ((lengthAt B l b c v N:ℝ) - 1)

theorem blocks_limit (hB : 0 < B) (hb : 0 < b) (hc : 0 < c)
    (hv : Tendsto v atTop (𝓝 0)) (hv' : ∀ᶠ i in atTop, 0 < v i) :
    Tendsto (fun i => (B:ℝ) * blocks B b c v i * v i) atTop (𝓝 (b/c)) := by
  have hw : Tendsto (fun i => b/c - (B:ℝ)*v i) atTop (𝓝 (b/c)) := by
    simpa using (tendsto_const_nhds (x := b/c)).sub (hv.const_mul (B:ℝ))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hw tendsto_const_nhds
  · filter_upwards [hv'] with i hi
    have h := (div_lt_iff₀ (show 0 < (B:ℝ)*v i by positivity)).mp
      (Nat.lt_floor_add_one ((b/c) / (B*v i)))
    unfold blocks
    linarith only [h]
  · filter_upwards [hv'] with i hi
    have h := (le_div_iff₀ (show 0 < (B:ℝ)*v i by positivity)).mp
      (Nat.floor_le (by positivity : 0 ≤ (b/c)/(B*v i)))
    unfold blocks
    linarith only [h]

theorem rounding (hB : 0 < B) (l : ℕ) (hb : 0 < b) (hc : 0 < c)
    (hv : Tendsto v atTop (𝓝 0)) (hv' : ∀ᶠ i in atTop, 0 < v i) :
    let M := lengthAt B l b c v
    let x := height B l b c v
    Tendsto (fun i => (M i:ℝ)*v i) atTop (𝓝 (b/c)) ∧
    Tendsto (fun i => x i/v i) atTop (𝓝 c) ∧ Tendsto x atTop (𝓝 0) ∧
    ∀ᶠ i in atTop, 0 < blocks B b c v i ∧ 0 < x i ∧ ((M i:ℝ)-1) * x i = b := by
  intro M x
  have ht := blocks_limit hB hb hc hv hv'
  have hm : Tendsto (fun i => (M i:ℝ)*v i) atTop (𝓝 (b/c)) := by
    simpa only [M,lengthAt,Nat.cast_add,Nat.cast_mul,add_mul,mul_zero,add_zero] using
      ht.add (hv.const_mul (l:ℝ))
  have hu : Tendsto (fun i => ((M i:ℝ)-1)*v i) atTop (𝓝 (b/c)) := by
    simpa only [sub_mul,one_mul,sub_zero] using hm.sub hv
  have hx : Tendsto (fun i => x i/v i) atTop (𝓝 c) := by
    have hh := (tendsto_const_nhds (x := b)).div hu (div_pos hb hc).ne'
    rw [show b/(b/c)=c by field_simp] at hh
    simp only [x,height,div_div]
    exact hh
  refine ⟨hm,hx,?_,?_⟩
  · have h := hx.mul hv
    rw [mul_zero] at h
    exact h.congr' (by
      filter_upwards [hv'] with i hi
      exact div_mul_cancel₀ _ hi.ne')
  · filter_upwards [hv',ht.eventually_const_lt (div_pos hb hc),
      hu.eventually_const_lt (div_pos hb hc)] with i hi hb' hm'
    have hr : 0 < (M i:ℝ)-1 := pos_of_mul_pos_left hm' hi.le
    refine ⟨?_,div_pos hb hr,mul_div_cancel₀ _ hr.ne'⟩
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,Nat.cast_zero,mul_zero,zero_mul] at hb'
    exact lt_irrefl _ hb'

end EntropyGrouping.FiniteCap
