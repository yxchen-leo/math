module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.InformationTheory.SmoothGrouping.GroupingPeak
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic.FunProp

@[expose] public section
noncomputable section
open Filter Topology Set
namespace EntropyGrouping

/-- Transfer convergence through an implication on one compact fibre. -/
private theorem transfer {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] [TopologicalSpace Z] {K : Set X} (hK : IsCompact K)
    {f : X → Y} {g : X → Z} (hf : Continuous f) (hg : Continuous g)
    {a : Y} {b : Z} (h : ∀ x ∈ K, f x = a → g x = b)
    {u : ℕ → X} (hu : ∀ i, u i ∈ K) (ht : Tendsto (fun i => f (u i)) atTop (𝓝 a)) :
    Tendsto (fun i => g (u i)) atTop (𝓝 b) := by
  intro S hS
  obtain ⟨V, hVS, hV, hb⟩ := mem_nhds_iff.mp hS
  have closed := ((hK.inter_right (hV.preimage hg).isClosed_compl).image hf).isClosed
  have ha : a ∉ f '' (K ∩ (g ⁻¹' V)ᶜ) := by
    rintro ⟨x,⟨hx,hn⟩,he⟩
    exact hn (show g x ∈ V from (h x hx he).symm ▸ hb)
  have ev : ∀ᶠ i in atTop, f (u i) ∉ f '' (K ∩ (g ⁻¹' V)ᶜ) :=
    ht (closed.isOpen_compl.mem_nhds ha)
  change ∀ᶠ i in atTop, g (u i) ∈ S
  filter_upwards [ev] with i hi
  apply hVS
  by_contra hv
  exact hi ⟨u i,⟨hu i,hv⟩,rfl⟩

/-- Coordinates in order are the first two entries, first block norm and mass,
sum of block norms, tail power, and second block norm. -/
def feasibleStats (B : ℕ) (d k : ℝ) : Set (Fin 7 → ℝ) :=
  Icc 0 1 ∩
  {v | v 0 ≤ v 2} ∩
  {v | v 2 ≤ v 3} ∩
  {v | v 3 ≤ v 0 + B * v 1} ∩
  {v | v 2 ^ d ≤ v 0 ^ (d-1) * v 3} ∩
  {v | v 6 ^ d ≤ v 5} ∩
  {v | v 1 ≤ v 3 - v 0 + v 6} ∩
  {v | v 5 ≤ v 1 ^ (d-1)} ∩
  {v | v 4 ≤ k + (1-k)*v 2} ∩
  {v | v 2 + k*(1-v 3) ≤ v 4} ∩
  {v | v 4 ≤ v 2 + k*(1-v 3) + (1-k)*v 6}

def value (d : ℝ) (v : Fin 7 → ℝ) : ℝ := v 4^d-v 2^d-v 5

variable {d k : ℝ} {B : ℕ}

theorem compact_stats (B : ℕ) (k : ℝ) (hd : 1 < d) :
    IsCompact (feasibleStats B d k) := by
  have h0 : 0 ≤ d := by linarith
  have h1 : 0 ≤ d-1 := by linarith
  have cp (i : Fin 7) : Continuous fun v : Fin 7 → ℝ => v i ^ d :=
    (Real.continuous_rpow_const h0).comp (continuous_apply i)
  have cq (i : Fin 7) : Continuous fun v : Fin 7 → ℝ => v i ^ (d-1) :=
    (Real.continuous_rpow_const h1).comp (continuous_apply i)
  unfold feasibleStats
  repeat' first | exact isCompact_Icc | apply IsCompact.inter_right | apply isClosed_le
  all_goals first | apply cp | apply cq | exact (cq 0).mul (continuous_apply 3) | fun_prop

theorem stats_eq_iff (hd : 1 < d) (hk : 0 < k) (hk' : k ≤ 1)
    (hc : 0 ≤ constantOf d k) {v} (hv : v ∈ feasibleStats B d k) :
    value d v = constantOf d k ↔ v 0 = bestFirst d k ∧ v 1 = 0 := by
  rcases hv with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨lo,hi⟩,xa⟩,aL⟩,Lx⟩,power⟩,bt⟩,yL⟩,ty⟩,RA⟩,Rlo⟩,Rhi⟩
  simp only [mem_ofPred_eq] at *
  have nn (i) : 0 ≤ v i := lo i
  have hd0 : 0 < d := by linarith
  have hd1 : 0 < d-1 := by linarith
  unfold value
  constructor
  · intro hv
    have upper := scalar_bound hd hk hk' (show (0:ℝ) ≤ 1 by norm_num) (nn 2)
    rw [mul_one, Real.one_rpow, mul_one] at upper
    have Rpow := Real.rpow_le_rpow (nn 4) RA hd0.le
    have t0 : v 5 = 0 := by linarith only [upper,Rpow,hv,nn 5]
    have b0 : v 6 = 0 := by
      refine le_antisymm ?_ (nn 6)
      apply (Real.rpow_le_rpow_iff (nn 6) le_rfl hd0).mp
      rw [Real.zero_rpow hd0.ne']
      exact bt.trans_eq t0
    have er : k + (1-k)*v 2 ≤ v 4 := by
      apply (Real.rpow_le_rpow_iff ((nn 4).trans RA) (nn 4) hd0).mp
      linarith only [upper,hv,t0]
    have maxim : v 2 = bestFirst d k := scalar_unique hd hk hk' hc (nn 2) (by
      rw [le_antisymm er RA]; linarith only [hv,t0])
    have eqL : v 3 = v 2 := by
      rw [b0,mul_zero,add_zero] at Rhi
      exact le_antisymm (le_of_mul_le_mul_left (by linarith only [er,Rhi]) hk) aL
    have xx : v 0 = v 2 := by
      by_contra hne
      have lt := lt_of_le_of_ne xa hne
      have ht := mul_lt_mul_of_pos_right (Real.rpow_lt_rpow (nn 0) lt hd1)
        ((nn 0).trans_lt lt)
      rw [← Real.rpow_add_one' (nn 2) (by linarith : d-1+1 ≠ 0),sub_add_cancel] at ht
      rw [eqL] at power
      exact ht.not_ge power
    exact ⟨xx.trans maxim, le_antisymm (by linarith only [xx,yL,eqL,b0]) (nn 1)⟩
  · rintro ⟨hx,hy⟩
    rw [hy, mul_zero, add_zero] at Lx
    have ea := le_antisymm (aL.trans Lx) xa
    have eL := le_antisymm Lx (xa.trans aL)
    rw [hy,Real.zero_rpow hd1.ne'] at ty
    have et := le_antisymm ty (nn 5)
    have er : v 4 = k+(1-k)*v 2 := le_antisymm RA
      (by linarith only [Rlo,congrArg (fun x : ℝ => k*x) eL,congrArg (fun x : ℝ => k*x) ea])
    rw [er,et,sub_zero,ea,hx]
    exact (bestFirst_spec hd hk hk').2.2

theorem stats_limit_iff (hd : 1 < d) (hk : 0 < k) (hk' : k ≤ 1)
    (hc : 0 ≤ constantOf d k) (v : ℕ → Fin 7 → ℝ) (hv : ∀ i, v i ∈ feasibleStats B d k) :
    Tendsto (fun i => value d (v i)) atTop (𝓝 (constantOf d k)) ↔
      Tendsto (fun i => v i 0) atTop (𝓝 (bestFirst d k)) ∧
      Tendsto (fun i => v i 1) atTop (𝓝 0) := by
  have hK := compact_stats B k hd
  have cp (i : Fin 7) : Continuous fun v : Fin 7 → ℝ => v i ^ d :=
    (Real.continuous_rpow_const (show 0 ≤ d by linarith)).comp (continuous_apply i)
  have cf : Continuous (value d) := ((cp 4).sub (cp 2)).sub (continuous_apply 5)
  constructor
  · intro h
    exact ⟨transfer hK cf (continuous_apply 0)
      (fun _ he hv' => ((stats_eq_iff hd hk hk' hc he).mp hv').1) hv h,
      transfer hK cf (continuous_apply 1)
      (fun _ he hv' => ((stats_eq_iff hd hk hk' hc he).mp hv').2) hv h⟩
  · rintro ⟨hx,hy⟩
    have cg : Continuous (fun v : Fin 7 → ℝ => (v 0,v 1)) :=
      (continuous_apply 0).prodMk (continuous_apply 1)
    exact transfer hK cg cf (fun _ he eq =>
      (stats_eq_iff hd hk hk' hc he).mpr (Prod.mk.inj eq)) hv (hx.prodMk_nhds hy)

end EntropyGrouping
