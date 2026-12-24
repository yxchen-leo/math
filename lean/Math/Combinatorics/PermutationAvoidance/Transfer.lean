module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Combinatorics.PermutationAvoidance.Walks

-- Reorganized for Lean 4.35.0. See NOTICE for sources and credits.

@[expose] public section

namespace Avoidance
open OMA.S_oeis_a053617 Finset
variable {n : ℕ}
open scoped Classical
open scoped PowerSeries.WithPiTopology
open PowerSeries
noncomputable section
variable {z₀ : S} {ι κ : Type}
variable {t c₀ : S}

/- A change of basis preserving the unilateral shift relations. -/
def Q : ℕ → ℕ → S
  | 0, j => T^j
  | i+1, 0 => T^(i+1)
  | i+1, j+1 => T*(Q i (j+1)+Q (i+1) j)-Q i j

theorem Q_symm (i j : ℕ) : Q i j=Q j i := by
  induction i generalizing j with
  | zero => cases j <;> simp [Q]
  | succ i ih =>
    induction j with
    | zero => simp [Q]
    | succ j jh => rw [Q.eq_3,Q.eq_3, ih (j+1),ih j,jh,add_comm]

theorem Q_bound (i j n : ℕ) (h : n+i ≤ j) : (X:S)^n ∣ Q i j := by
  induction i generalizing j n with
  | zero => rw [Q]; exact pow_dvd_pow _ (by omega)
  | succ i ih =>
    induction j generalizing n with
    | zero => omega
    | succ j jh =>
      cases n with
      | zero => simp
      | succ n =>
        rw [Q]
        apply dvd_sub
        · rw [pow_succ']
          exact mul_dvd_mul tdiv (dvd_add (ih _ _ (by omega)) (jh _ (by omega)))
        · exact ih _ _ (by omega)

def decay (f : ι → S) := ∀ n : ℕ, Set.Finite {i | ¬ (X:S)^(n+1) ∣ f i}
theorem Q_decay (i : ℕ) : decay (Q i) := by
  intro n
  apply (Set.finite_Iic (n+i)).subset
  intro j hj
  by_contra he
  exact hj (Q_bound _ _ _ (by simp at he;omega))

theorem decay.prod {a : ι → S} {b : κ → S} (ha : decay a) (hb : decay b) :
    decay (fun p : ι × κ => a p.1 * b p.2) := by
  intro n
  apply ((ha n).prod (hb n)).subset
  rintro ⟨i,j⟩ h
  exact ⟨fun he => h (dvd_mul_of_dvd_left he _),fun he => h (dvd_mul_of_dvd_right he _)⟩

theorem decay.smul {a : ι → S} (ha : decay a) (b : ι → S) :
    decay (fun i => a i*b i) := by
  intro n
  apply (ha n).subset
  intro i h he
  exact h (dvd_mul_of_dvd_left he _)

theorem decay.sum {a : ι → S} (ha : decay a) : Summable a := sum_ord ha

def tr1 (f : ℕ → S) (i : ℕ) := ∑' j, Q i j * f j
theorem sum_tr1 (f : ℕ → S) (i : ℕ) : Summable (fun j => Q i j*f j) :=
  ((Q_decay i).smul f).sum

theorem tr1_add (f g : ℕ → S) (i : ℕ) :
    tr1 (fun j => f j+g j) i = tr1 f i + tr1 g i := by
  simp only [tr1,mul_add,(sum_tr1 _ _).tsum_add (sum_tr1 _ _)]

theorem tr1_left (c : S) (f : ℕ → S) (i : ℕ) :
    tr1 (fun j => c*f j) i = c * tr1 f i := by
  unfold tr1
  rw [mul_ts c (sum_tr1 _ _)]
  exact tsum_congr (fun j => mul_left_comm _ _ _)

theorem tr1_right (c : S) (f : ℕ → S) (i : ℕ) :
    tr1 (fun j => f j*c) i = tr1 f i * c := by
  unfold tr1
  rw [ts_mul c (sum_tr1 _ _)]
  exact tsum_congr (fun j => (mul_assoc _ _ _).symm)



def nex (f : ℕ → S) (i : ℕ) := f (i+1)
theorem tr1_pre_sum (f : ℕ → S) (i : ℕ) :
    HasSum (fun j => Q i (j+1)*f j) (tr1 (prev f) i) := by
  have hh := (sum_tr1 (prev f) i).comp_injective
    (i:=fun j => j+1) (fun a b e => Nat.succ.inj e)
  apply hh.hasSum_iff.mpr
  rw [tr1,(sum_tr1 _ _).tsum_eq_zero_add]
  simp [prev]

theorem tr1_prev (f : ℕ → S) (i : ℕ) : tr1 (prev f) i =
    T*tr1 f i - prev (tr1 f) i + T*prev (tr1 (prev f)) i := by
  have hh := (tr1_pre_sum f i).tsum_eq
  cases i with
  | zero =>
    rw [←hh,prev,prev,mul_zero,sub_zero,add_zero,tr1,mul_ts _ (sum_tr1 _ _)]
    apply tsum_congr
    intro j
    rw [Q,Q,pow_succ',mul_assoc]
  | succ i =>
    rw [prev,prev,←hh,←(tr1_pre_sum f i).tsum_eq,tr1,tr1]
    rw [mul_ts _ (sum_tr1 _ _),mul_ts _ (tr1_pre_sum _ _).summable,
      ← ((sum_tr1 f _).mul_left T).tsum_sub (sum_tr1 f _),
      ← (((sum_tr1 f _).mul_left T).sub (sum_tr1 f _)).tsum_add
        ((tr1_pre_sum f _).summable.mul_left T)]
    apply tsum_congr
    intro j
    rw [Q.eq_3]
    ring

theorem tr1_prev_nex (f : ℕ → S) (i : ℕ) :
    tr1 f i = Q i 0*f 0 + tr1 (prev (nex f)) i := by
  rw [←(tr1_pre_sum (nex f) i).tsum_eq,tr1,(sum_tr1 _ _).tsum_eq_zero_add]
  rfl

theorem tr1_nex (f : ℕ → S) (i : ℕ) : tr1 (nex f) i =
    T*tr1 f i - nex (tr1 f) i + T*nex (tr1 (nex f)) i := by
  have hh := tr1_prev (nex f) (i+1)
  have he : Q (i+1) 0 = T*Q i 0 := by
    rw [Q_symm (i+1) 0,Q_symm i 0,Q,Q,pow_succ']
  rw [nex,nex,tr1_prev_nex f i,tr1_prev_nex f (i+1),he,hh,prev,prev]
  ring

theorem tr1_comm (f : ℕ → ℕ → S) (i j : ℕ) :
    tr1 (fun a => tr1 (f a) j) i = tr1 (fun b => tr1 (fun a => f a b) i) j := by
  have hs := ((Q_decay i).prod (Q_decay j)).smul (fun ab => f ab.1 ab.2)
  unfold tr1
  simp_rw [mul_ts _ (sum_tr1 _ _)]
  have h := Summable.tsum_comm (f:=fun a b => Q i a*Q j b*f a b) hs.sum
  simpa only [mul_assoc,mul_left_comm] using h.symm



theorem tr1_sub (f g : ℕ → S) (i : ℕ) :
    tr1 (fun j => f j-g j) i = tr1 f i - tr1 g i := by
  simp only [tr1,mul_sub,(sum_tr1 _ _).tsum_sub (sum_tr1 _ _)]

theorem t2nz : (1-T^2) ≠ (0:S) := by
  intro h
  have hh := congrArg constantCoeff h
  simp [T] at hh

theorem tr1_twice_prev (f : ℕ → S) (i : ℕ) :
    tr1 (tr1 (prev f)) i = prev (tr1 (tr1 f)) i := by
  have h₁ := tr1_prev (tr1 f) i
  have h₂ := tr1_prev (tr1 (prev f)) i
  have h (k : ℕ) := congrArg (fun v => tr1 v k)
    (show tr1 (prev f) = fun j => T*tr1 f j - prev (tr1 f) j + T*prev (tr1 (prev f)) j
      from funext (tr1_prev f))
  simp only [tr1_add,tr1_sub,tr1_left] at h
  apply mul_left_cancel₀ t2nz
  cases i with
  | zero => simp only [prev] at h₁ h₂ ⊢;linear_combination h 0 - h₁ + T*h₂
  | succ i => simp only [prev] at h₁ h₂ ⊢;linear_combination h (i+1) - h₁ + T*h₂ - T*(h i)

def R : S := invOfUnit (1-T^2) 1
theorem Rq : R*(1-T^2)=1 := invOfUnit_mul _ _ (by simp [T])

def geo (i : ℕ) := T^i
theorem tr1_geo (i : ℕ) : tr1 geo i = (if i=0 then R else 0) := by
  have h : nex geo = fun j => T*geo j := by funext j; exact pow_succ' _ _
  cases i with
  | zero =>
    have hh := tr1_prev_nex geo 0
    rw [tr1_prev,h,tr1_left,prev,prev,Q] at hh
    unfold geo at hh ⊢
    rw [ite_eq_left rfl]
    apply mul_right_cancel₀ t2nz
    rw [Rq]
    linear_combination hh
  | succ i =>
    have hh := tr1_nex geo i
    rw [h,nex,nex,tr1_left,tr1_left] at hh
    rw [ite_eq_right (Nat.succ_ne_zero _)]
    apply mul_left_cancel₀ t2nz
    linear_combination hh

def basis (i j : ℕ) : S := if i=j then 1 else 0
theorem tr1_basis (i : ℕ) : tr1 (basis i) = Q i := by
  funext j
  rw [tr1,tsum_eq_single i (fun k hk => by simp [basis,Ne.symm hk])]
  simp [basis,Q_symm j i]

theorem tr1_Q (i j : ℕ) : tr1 (Q i) j = R*basis i j := by
  induction i generalizing j with
  | zero =>
    have hh : Q 0=geo := by funext k;rw [Q];rfl
    rw [hh,tr1_geo]
    simp [basis,eq_comm]
  | succ i ih =>
    have he : basis (i+1)=prev (basis i) := by
      funext k
      cases k <;> simp [prev,basis]
    rw [←tr1_basis,he,tr1_twice_prev,tr1_basis]
    cases j <;> simp [prev,ih]



theorem tr1_twice (f : ℕ → S) (i : ℕ) : tr1 (tr1 f) i=R*f i := by
  have hh := tr1_comm (fun b j => Q i j*f b) 0 0
  have hs : Summable (Function.uncurry (fun a b => Q i a * (Q b a * f b))) := by
    apply sum_ord
    intro n
    apply ((Set.finite_Iic (n+i)).prod (Set.finite_Iic (n+n+i))).subset
    rintro ⟨a,b⟩ h
    change ¬ (X:S)^(n+1) ∣ Q i a*(Q b a*f b) at h
    have ha : a ≤ n+i := by
      by_contra! hn
      exact h (dvd_mul_of_dvd_left (Q_bound _ _ _ (by omega)) _)
    refine ⟨ha,?_⟩
    by_contra hn
    change ¬ b ≤ n+n+i at hn
    rw [Q_symm b a] at h
    exact h (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (Q_bound _ _ _ (by omega)) _) _)
  unfold tr1
  have he (a : ℕ) : Q i a*(∑' b, Q a b*f b) = ∑' b, Q i a*(Q b a*f b) := by
    rw [mul_ts _ (sum_tr1 _ _)]
    exact tsum_congr (fun b => by rw [Q_symm a b])
  simp_rw [he]
  rw [←hs.tsum_comm]
  have hu (b : ℕ) : (∑' a, Q i a*(Q b a*f b))=R*basis b i*f b := by
    rw [←tr1_Q,tr1,ts_mul _ (sum_tr1 _ _)]
    simp only [mul_assoc]
  simp_rw [hu]
  rw [tsum_eq_single i (fun b h => by simp [basis,h])]
  simp [basis]

abbrev Plane := Idx → S
def tr2 (f : Plane) (i : Idx) := tr1 (fun a => tr1 (fun b => f (a,b)) i.2) i.1
def wt2 (i a : Idx) := Q i.1 a.1 * Q i.2 a.2
theorem W_decay (i : Idx) : decay (wt2 i) := (Q_decay _).prod (Q_decay _)
theorem tr2_eq (f : Plane) (i : Idx) : tr2 f i = ∑' a, wt2 i a*f a := by
  rw [((W_decay i).smul f).sum.tsum_prod]
  unfold tr2 tr1
  simp_rw [mul_ts _ (sum_tr1 _ _)]
  simp only [wt2,mul_assoc]
theorem tr2_add (f g : Plane) (i : Idx) :
    tr2 (fun a => f a+g a) i = tr2 f i + tr2 g i := by simp [tr2,tr1_add]
theorem tr2_sub (f g : Plane) (i : Idx) :
    tr2 (fun a => f a-g a) i = tr2 f i - tr2 g i := by simp [tr2,tr1_sub]
theorem tr2_left (c : S) (f : Plane) (i : Idx) :
    tr2 (fun a => c*f a) i = c*tr2 f i := by simp [tr2,tr1_left]
theorem tr2_right (c : S) (f : Plane) (i : Idx) :
    tr2 (fun a => f a*c) i = tr2 f i*c := by simp [tr2,tr1_right]
theorem tr2_comm (f : Idx → Idx → S) (i j : Idx) :
    tr2 (fun a => tr2 (f a) j) i = tr2 (fun b => tr2 (fun a => f a b) i) j := by
  have hs := ((W_decay i).prod (W_decay j)).smul (fun ab => f ab.1 ab.2)
  simp_rw [tr2_eq,mul_ts _ ((W_decay _).smul _).sum]
  have h := Summable.tsum_comm (f:=fun a b => wt2 i a*wt2 j b*f a b) hs.sum
  simpa only [mul_assoc,mul_left_comm] using h.symm

theorem tr2_twice (f : Plane) (i : Idx) : tr2 (tr2 f) i=R^2*f i := by
  have hh (a : ℕ) : tr1 (fun b => tr2 f (a,b)) i.2 = R*tr1 (fun k => f (k,i.2)) a := by
    unfold tr2
    dsimp
    rw [tr1_comm]
    simp_rw [tr1_twice,tr1_left]
  change tr1 (fun a => tr1 (fun b => tr2 f (a,b)) i.2) i.1 = _
  simp_rw [hh,tr1_left,tr1_twice]
  ring



def shift (b : Bool) (f : ℕ → S) : ℕ → S := if b then prev f else nex f
def rx (b : Bool) (f : Plane) (v : Idx) := shift b (fun i => f (i,v.2)) v.1
def ry (b : Bool) (f : Plane) (v : Idx) := shift b (fun i => f (v.1,i)) v.2
theorem rx_add (b) (f g : Plane) : rx b (f+g)=rx b f + rx b g := by
  funext v;rcases v with ⟨i,j⟩;cases b <;> cases i <;> simp [rx,shift,prev,nex]
theorem ry_add (b) (f g : Plane) : ry b (f+g)=ry b f + ry b g := by
  funext v;rcases v with ⟨i,j⟩;cases b <;> cases j <;> simp [ry,shift,prev,nex]
theorem rx_sub (b) (f g : Plane) : rx b (f-g)=rx b f - rx b g := by
  funext v;rcases v with ⟨i,j⟩;cases b <;> cases i <;> simp [rx,shift,prev,nex]
theorem ry_sub (b) (f g : Plane) : ry b (f-g)=ry b f - ry b g := by
  funext v;rcases v with ⟨i,j⟩;cases b <;> cases j <;> simp [ry,shift,prev,nex]
theorem rx_sc (b) (c : S) (f : Plane) : rx b (c • f)=c • rx b f := by
  funext v;rcases v with ⟨i,j⟩;cases b <;> cases i <;> simp [rx,shift,prev,nex]
theorem ry_sc (b) (c : S) (f : Plane) : ry b (c • f)=c • ry b f := by
  funext v;rcases v with ⟨i,j⟩;cases b <;> cases j <;> simp [ry,shift,prev,nex]
theorem rx_ry (b) (f : Plane) : rx b (ry b f) = ry b (rx b f) := by
  funext v;rcases v with ⟨i,j⟩;cases b <;> cases i <;> cases j <;> rfl

theorem tr1_shift (b) (f : ℕ → S) (i : ℕ) : tr1 (shift b f) i =
    T*tr1 f i - shift b (tr1 f) i + T*shift b (tr1 (shift b f)) i := by
  cases b
  · exact tr1_nex f i
  · exact tr1_prev f i

theorem tr2_rx (b : Bool) (f : Plane) :
    tr2 (rx b f) = T • tr2 f - rx b (tr2 f) + T • rx b (tr2 (rx b f)) := by
  funext v
  rcases v with ⟨i,j⟩
  let v := fun i => tr1 (fun h => f (i,h)) j
  have hh : (fun a => tr1 (fun h => rx b f (a,h)) j) = shift b v := by
    funext a
    cases b <;> cases a <;> simp [shift,rx,nex,prev,v,tr1]
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,rx,tr2] at *
  rw [hh]
  exact tr1_shift b v i
theorem tr2_swap (f : Plane) (v : Idx) :
    tr2 f v = tr2 (fun a => f a.swap) v.swap :=
  tr1_comm (fun i j => f (i,j)) _ _
theorem tr2_ry (b : Bool) (f : Plane) :
    tr2 (ry b f) = T • tr2 f - ry b (tr2 f) + T • ry b (tr2 (ry b f)) := by
  funext v
  have e := congrFun (tr2_rx b (fun a => f a.swap)) v.swap
  have hh (g : Plane) (v : Idx) : tr2 (fun a => g a.swap) v = tr2 g v.swap :=
    (tr2_swap g v.swap).symm
  have he : rx b (fun a => f a.swap) = fun a => ry b f a.swap := rfl
  rw [he,funext (hh (ry b f)),funext (hh f)] at e
  exact e



def Nop (b : Bool) (f : Plane) :=
  f - T • (rx b f+ry b f) + T^2 • ry b (rx b f)
def Lop (b : Bool) (f : Plane) := f - T^2 • ry b (rx b f)
def resol (b : Bool) (f g : Plane) := Lop b f = G • Nop b g

theorem Nadd (b : Bool) (f g : Plane) : Nop b (f+g)=Nop b f+Nop b g := by
  simp only [Nop,rx_add,ry_add,smul_add]
  abel
theorem Nsc (b : Bool) (c : S) (f : Plane) : Nop b (c • f)=c • Nop b f := by
  simp only [Nop,rx_sc,ry_sc,smul_add,smul_sub]
  funext i
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem NTX (b : Bool) (f : Plane) : Nop b (tr2 (rx b f)) =
    T • tr2 f - rx b (tr2 f) - T^2 • ry b (tr2 f) + T • ry b (rx b (tr2 f)) := by
  have h := congrArg (fun w : Plane => w - T • ry b w) (tr2_rx b f)
  simp only [ry_add,ry_sub,ry_sc] at h
  unfold Nop
  funext i
  have hi := congrFun h i
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at hi ⊢
  linear_combination hi

theorem NTY (b : Bool) (f : Plane) : Nop b (tr2 (ry b f)) =
    T • tr2 f - ry b (tr2 f) - T^2 • rx b (tr2 f) + T • ry b (rx b (tr2 f)) := by
  have h := congrArg (fun w : Plane => w - T • rx b w) (tr2_ry b f)
  simp only [rx_add,rx_sub,rx_sc,rx_ry] at h
  unfold Nop
  funext i
  have hi := congrFun h i
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at hi ⊢
  linear_combination hi

theorem NT (b : Bool) (f g : Plane) (he : f=g+Z • (rx b f+ry b f)) :
    resol b (tr2 f) (tr2 g) := by
  have hh : tr2 f=tr2 g+Z • (tr2 (rx b f)+tr2 (ry b f)) := by
    conv => lhs;rw [he]
    funext i
    simp only [Pi.add_def,Pi.smul_def,smul_eq_mul,tr2_add,tr2_left]
  have h := congrArg (Nop b) hh
  rw [Nadd,Nsc,Nadd,NTX,NTY] at h
  unfold Nop at h
  unfold resol Lop Nop
  funext i
  have hu := congrFun h i
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at hu ⊢
  linear_combination G * hu +
    G * (rx b (tr2 f) i + ry b (tr2 f) i - 2*T*ry b (rx b (tr2 f)) i) * Tg -
    (tr2 f i-T^2*ry b (rx b (tr2 f)) i) * Gg



abbrev Mat := Idx → Idx → S
def tr4 (f : Mat) (x y : Idx) := tr2 (fun a => tr2 (f a) y) x
def mt (f : Mat) (x y : Idx) := f y x

theorem tr4_mt (f : Mat) : tr4 (mt f)=mt (tr4 f) := by
  funext x y
  exact (tr2_comm f y x).symm

theorem tr4_resol (b : Bool) (f g : Mat) (he : ∀ j, (fun i => f i j) =
    (fun i => g i j) + Z • (rx b (fun i => f i j)+ry b (fun i => f i j))) (j : Idx) :
    resol b (fun i => tr4 f i j) (fun i => tr4 g i j) := by
  apply NT b (fun a => tr2 (f a) j) (fun a => tr2 (g a) j)
  funext i
  have hv (k : Idx) := congrFun (he k) i
  have h' : f i = fun k => g i k + Z*(rx b (fun a => f a k) i+ry b (fun a => f a k) i) :=
    funext hv
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rw [h',tr2_add,tr2_left,tr2_add]
  congr 3
  · rcases i with ⟨i,l⟩
    cases b <;> cases i <;> simp [rx,shift,prev,nex,tr2_eq]
  · rcases i with ⟨i,l⟩
    cases b <;> cases l <;> simp [ry,shift,prev,nex,tr2_eq]

def A0 (x y : Idx) := AF Z x.1 y.2 y.1 x.2
def B0 (x y : Idx) := BF Z (x.1+1) (y.2+1) (y.1+1) (x.2+1)
def U0 (x y : Idx) := UF Z x.1 y.2 y.1 x.2
def I0 (x y : Idx) := δ x.1 y.2 y.1 x.2

theorem A_resol (j : Idx) :
    resol false (fun i => tr4 A0 i j) (fun i => tr4 U0 i j) := by
  apply tr4_resol
  intro y;funext x
  exact AF_step zdiv _ _ _ _

theorem B_resol (j : Idx) : resol true (tr4 B0 j) (tr4 U0 j) := by
  have hh := tr4_resol true (mt B0) (mt U0) (by
    intro y;funext x
    exact BF_step zdiv _ _ _ _) j
  rw [tr4_mt,tr4_mt] at hh
  exact hh

theorem U_resol (j : Idx) :
    resol true (fun i => tr4 U0 i j) (fun i => tr4 I0 i j) := by
  apply tr4_resol
  intro y;funext x
  exact UF_step zdiv _ _ _ _

theorem tr4_I (x y : Idx) : tr4 I0 x y = R^2 * (if x=y then 1 else 0) := by
  have e (a : Idx) : tr2 (I0 a) y = wt2 y a := by
    rw [tr2_eq,tsum_eq_single a]
    · simp [I0,δ]
    · intro b hb
      simp [I0,δ,show ¬(a.1=b.1 ∧ b.2=a.2) from fun h => hb (Prod.ext h.1.symm h.2)]
  unfold tr4
  simp_rw [e]
  have h : tr2 (wt2 y) x=R^2 * (if x=y then 1 else 0) := by
    unfold tr2 wt2
    simp_rw [tr1_left,tr1_Q,tr1_right,tr1_Q]
    split_ifs with hxy
    · subst y;simp [basis,pow_two]
    · rcases not_and_or.mp (show ¬(y.1=x.1 ∧ y.2=x.2) from
          fun h => hxy (Prod.ext h.1 h.2).symm) with h|h <;> simp [basis,h]
  exact h



def W (i j : ℕ) : S :=
  if i=j then (if i=0 then 1 else 2*T^(i+j))
  else if i=j+1 ∨ j=i+1 then -T^(i+j) else 0
def EW (i j a b : ℕ) := if a ≤ i ∧ b ≤ j then W (i-a) (j-b) else 0
def mark₀ (i j a b : ℕ) : S := if i=a ∧ j=b then 1 else 0
theorem W_swap (i j) : W i j=W j i := by
  by_cases h : i=j
  · rw [h]
  · simp [W,h,Ne.symm h,add_comm i j,or_comm]
theorem W_succ (i j) :
    W (i+1) (j+1)=T^2*W i j+T^2*mark₀ i j 0 0 := by
  unfold W mark₀
  rw [show i+1+(j+1)=2+(i+j) by omega,pow_add]
  by_cases hi : i=0
  · subst i
    cases j with
    | zero => norm_num;ring
    | succ j => simp
  · simp only [Nat.add_right_cancel_iff,hi,Nat.succ_ne_zero,false_and,ite_false,mul_zero,add_zero]
    split_ifs <;> ring1

theorem EW_succ (i j a b) :
    EW (i+1) (j+1) a b - T^2*EW i j a b =
    mark₀ (i+1) (j+1) a b - T*(mark₀ i (j+1) a b+mark₀ (i+1) j a b)+T^2*mark₀ i j a b := by
  by_cases hi : a ≤ i
  · by_cases hj : b ≤ j
    · rw [EW,ite_eq_left (by omega),show i+1-a=i-a+1 by omega,
        show j+1-b=j-b+1 by omega,W_succ,EW,ite_eq_left (by omega)]
      unfold mark₀
      split_ifs <;> first | ring1 | omega
    · unfold EW W mark₀
      split_ifs <;> first | omega | (rw [show i+1-a+(j+1-b)=1 by omega];ring) | ring1
  · unfold EW W mark₀
    split_ifs <;> first | omega | (rw [show i+1-a+(j+1-b)=1 by omega];ring) | ring1

theorem EW_zero (j a b) :
    EW 0 (j+1) a b = mark₀ 0 (j+1) a b - T * mark₀ 0 j a b := by
  unfold EW W mark₀
  split_ifs <;> first | omega | (rw [show 0-a+(j+1-b)=1 by omega];ring) | ring1



theorem EW_flip (i j a b) : EW i j a b = EW j i b a := by
  simp only [EW,and_comm,W_swap]
theorem EW_full (a b : ℕ) : resol true
    (fun i => G*R^2*EW i.1 i.2 a b) (fun i => R^2*mark₀ i.1 i.2 a b) := by
  funext i
  rcases i with ⟨i,j⟩
  cases i <;> cases j <;>
    simp only [Lop,Nop,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,ry,rx,shift,
      ite_true,prev,mul_zero,zero_add,add_zero,sub_zero]
  · simp [EW,W,mark₀,eq_comm]
  · rw [EW_zero];ring
  · rename_i i
    rw [EW_flip,EW_zero]
    simp only [mark₀,and_comm];ring
  · rename_i i j
    linear_combination G*R^2 * EW_succ i j a b

theorem resol_unique {b} {f f' g} (ha : resol b f g) (hb : resol b f' g) : f=f' := by
  have hh := ha.trans hb.symm
  funext i
  apply by_powers
  intro n
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    have h := congrFun hh i
    simp only [Lop,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at h
    rw [sub_eq_sub_iff_sub_eq_sub.mp h,←mul_sub,pow_succ']
    apply mul_dvd_mul (dvd_pow_self _ (by decide : 2≠0) : (X:S) ∣ T^2)
    rcases i with ⟨i,j⟩
    cases b <;> cases i <;> cases j <;>
      simp [ry,rx,shift,prev,nex] <;> exact ih _

theorem U_formula (x y : Idx) :
    tr4 U0 x y = G*R^2*EW x.1 x.2 y.1 y.2 := by
  have he : (fun i => tr4 I0 i y) = fun i => R^2*mark₀ i.1 i.2 y.1 y.2 := by
    funext i
    rw [tr4_I]
    simp [mark₀,Prod.ext_iff]
  have hu := U_resol y
  rw [he] at hu
  exact congrFun (resol_unique hu (EW_full _ _)) x



def diag (x : Idx) : Idx := (x.1+1,x.2+1)
def col (x : Idx) : Idx := (x.1+1,x.2)
def row (x : Idx) : Idx := (x.1,x.2+1)
def A := tr4 A0
def B := tr4 B0
def C := tr4 U0
def diff (x y : Idx) := A x y - B x y

theorem A_rec (x y : Idx) :
    A x y-T^2*A (diag x) y =
      G*(C x y-T*(C (col x) y+C (row x) y)+T^2*C (diag x) y) :=
  congrFun (A_resol y) x

theorem B_rec (x y : Idx) :
    B x (diag y)-T^2*B x y =
      G*(C x (diag y)-T*(C x (row y)+C x (col y))+T^2*C x y) :=
  congrFun (B_resol x) (diag y)

theorem C_inc (v x y : Idx) : C (x+v) (y+v)=C x y := by
  simp [C,U_formula,EW,Nat.add_sub_add_right]

theorem A_inc (v x y : Idx) : A (x+v) (y+v)=A x y := by
  have hy := A_resol y
  have hh : resol false (fun i => A (i+v) (y+v)) (fun i => C i y) := by
    funext i
    change A (i+v) (y+v)-T^2*A (diag i+v) (y+v) =
      G*(C i y-T*(C (col i) y+C (row i) y)+T^2*C (diag i) y)
    have he := A_rec (i+v) (y+v)
    rw [show diag (i+v)=diag i + v by ext <;> simp [diag,add_right_comm],
      show row (i+v)=row i + v by ext <;> simp [row,add_right_comm],
      show col (i+v)=col i + v by ext <;> simp [col,add_right_comm]] at he
    simp only [C_inc] at he
    exact he
  exact congrFun (resol_unique hh hy) x

theorem A_symm (x y : Idx) : A x y=A y x := by
  have hh : A0=mt A0 := by
    funext u v
    exact AF_swap _ _ _ _ _
  exact congrFun (congrFun ((congrArg tr4 hh).trans (tr4_mt _)) x) y

theorem B_symm (x y : Idx) : B x y=B y x := by
  have hh : B0=mt B0 := by
    funext u v
    unfold B0 mt BF
    rw [← GF_sw Z _]
    apply GF_eq
    intro a
    simp only [binary,dst,allowed,Prod.fst_swap,Prod.snd_swap]
    by_cases h : m a.1=0 ∧ m a.2=0
    · simp only [h.1,h.2,true_and]
      omega
    · tauto
  exact congrFun (congrFun ((congrArg tr4 hh).trans (tr4_mt _)) x) y

theorem diff_symm (x y : Idx) : diff x y=diff y x := by
  unfold diff;rw [A_symm x,B_symm x]

theorem diff_diag (x y : Idx) :
    diff x (diag y)=T^2 * diff x y := by
  have ha := A_rec x (diag y)
  have hb := B_rec x y
  rw [show A (diag x) (diag y) = A x y from A_inc (1,1) x y,
    show C (col x) (diag y)=C x (row y) from C_inc (1,0) x (row y),
    show C (row x) (diag y)=C x (col y) from C_inc (0,1) x (col y),
    show C (diag x) (diag y)=C x y from C_inc (1,1) x y] at ha
  unfold diff
  linear_combination ha-hb



def drive (x : Idx) :=
  W x.1 x.2 - T*(W (x.1+1) x.2 + W x.1 (x.2+1)) + T^2*W (x.1+1) (x.2+1)

theorem drive_diag (x : Idx) :
    drive (diag x)=T^2*drive x+T^2*mark₀ x.1 x.2 0 0 := by
  rcases x with ⟨i,j⟩
  simp only [drive,diag]
  rw [W_succ i j,W_succ (i+1) j,W_succ i (j+1),W_succ (i+1) (j+1),W_succ i j]
  simp [mark₀]
  ring

theorem A_drive (x : Idx) :
    A x 0 - T^2*A (diag x) 0 = G^2*R^2*drive x := by
  rw [A_rec]
  simp [drive,C,U_formula,EW,diag,col,row]
  ring

theorem A_delta (x : Idx) :
    A (diag x) 0 - T^2*A x 0 = G^2*R^2*T^2*mark₀ x.1 x.2 0 0 := by
  apply by_powers
  intro n
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have h := ih (diag x)
    simp [mark₀,diag] at h
    have h' : (X:S)^n ∣ (A (diag (diag x)) 0 - T^2*A (diag x) 0) := h
    have ha := A_drive (diag x)
    rw [drive_diag] at ha
    have he : (A (diag x) 0-T^2*A x 0)-G^2*R^2*T^2*mark₀ x.1 x.2 0 0 =
        T^2*(A (diag (diag x)) 0 - T^2*A (diag x) 0) := by
      linear_combination ha - T^2*A_drive x
    rw [he,pow_succ']
    exact mul_dvd_mul (dvd_pow_self _ (by decide : 2≠0)) h'

theorem A_axis_zero (x : Idx) : (1-T^4)*A x 0 =
    G^2*R^2*(drive x + T^4*mark₀ x.1 x.2 0 0) := by
  linear_combination A_drive x + T^2*A_delta x

theorem A_swap (x y : Idx) : A x.swap y.swap = A x y := by
  have hh : resol false (fun i => A i.swap y.swap) (fun i => C i y) := by
    funext i
    have hc (a) : C (Prod.swap a) (Prod.swap y)=C a y := by
      unfold C;rw [U_formula,U_formula];exact congrArg _ (EW_flip _ _ _ _)
    have ha := A_rec i.swap y.swap
    rw [show col i.swap=(row i).swap from rfl,show row i.swap=(col i).swap from rfl,
      show diag i.swap=(diag i).swap from rfl,hc,hc,hc,hc,add_comm (C (row i) y)] at ha
    exact ha
  exact congrFun (resol_unique hh (A_resol y)) x

theorem B_swap (x y : Idx) : B x.swap y.swap = B x y := by
  have hh : resol true (fun i => B x.swap i.swap) (C x) := by
    have he (f : Plane) : (fun i => Nop true f i.swap) = Nop true (fun j => f j.swap) := by
      funext a;rcases a with ⟨i,j⟩
      cases i <;> cases j <;> simp [Nop,ry,rx,shift,prev,add_comm]
    have hc : (fun i => tr4 U0 x.swap i.swap) = C x := by
      funext i
      unfold C;rw [U_formula,U_formula];exact congrArg _ (EW_flip _ _ _ _)
    have ht := congrArg (fun f : Plane => fun j : Idx => f j.swap) (B_resol x.swap)
    unfold resol
    rw [←hc,←he]
    funext j
    have hv := congrFun ht j
    rcases j with ⟨a,b⟩
    cases a <;> cases b <;> simpa [Lop,rx,ry,shift,prev,B] using hv
  exact congrFun (resol_unique hh (B_resol x)) y



def coeffBand (r : ℕ) : S :=
  if r=0 then T^2+4*T^4+T^6 else if r=1 then -2*T^3*(1+T^2)
  else if r=2 then T^4 else 0
def Δ (x y : Idx) := Nat.dist (x.1+y.2) (x.2+y.1)
def dig (x y : Idx) : S :=
  T^(2*min (x.1+y.1) (x.2+y.2)) *
    (coeffBand (Δ x y) + if x.1=x.2 ∧ y.1=y.2 then T^2-T^6 else 0)
def identityD (x y : Idx) :=
  (1-T^4) * diff x y = G^2*R^2*dig x y

theorem dig_symm (x y : Idx) : dig x y=dig y x := by
  simp only [dig,Δ,Nat.dist,add_comm x.1 y.1,add_comm x.2 y.2,
    add_comm x.1 y.2,add_comm x.2 y.1,and_comm]
  rw [Nat.add_comm (_-_) (_-_)]
theorem dig_swap (x y : Idx) : dig x.swap y.swap=dig x y := by
  simp only [dig,Δ,Prod.fst_swap,Prod.snd_swap,min_comm (x.2+y.2),
    Nat.dist_comm (x.2+y.1),eq_comm (a:=x.2) (b:=x.1),eq_comm (a:=y.2) (b:=y.1)]
theorem dig_diag (x y : Idx) : dig x (diag y)=T^2*dig x y := by
  have hm : min (x.1+(y.1+1)) (x.2+(y.2+1))=min (x.1+y.1) (x.2+y.2)+1 := by omega
  have he : Δ x (diag y)=Δ x y := by simp only [Δ,diag,Nat.dist];omega
  unfold dig
  rw [he]
  simp only [diag,hm,Nat.add_right_cancel_iff]
  rw [show 2*(min (x.1+y.1) (x.2+y.2)+1)=2+2*min (x.1+y.1) (x.2+y.2) by omega,
    pow_add,mul_assoc]

theorem ident_swap (x y : Idx) : identityD x.swap y.swap ↔ identityD x y := by
  simp only [identityD,diff,A_swap,B_swap,dig_swap]
theorem ident_symm (x y : Idx) : identityD x y ↔ identityD y x := by
  unfold identityD;rw [diff_symm x y,dig_symm x y]
theorem ident_diag (x y : Idx) (h : identityD x y) : identityD x (diag y) := by
  unfold identityD at *
  rw [dig_diag,diff_diag]
  linear_combination T^2*h

theorem B_col (x : Idx) (n : ℕ) :
    B x (n+1,0)=G*(C x (n+1,0)-T*C x (n,0)) := by
  have h := congrFun (B_resol x) (n+1,0)
  simpa [Nop,Lop,ry,rx,shift,prev,B,C] using h
theorem B_zero (x : Idx) : B x 0=G*C x 0 := by
  have h := congrFun (B_resol x) (0,0)
  change B x 0=G*C x 0
  simpa [Nop,Lop,ry,rx,shift,prev,B,C,Prod.mk_zero_zero] using h



theorem A_ll (n k : ℕ) : (1-T^4)*A (n+k,0) (k,0) =
    G^2*R^2*(drive (n,0) + T^4*mark₀ n 0 0 0) := by
  rw [show A (n+k,0) (k,0)=A (n,0) 0 by simpa using A_inc (k,0) (n,0) 0]
  exact A_axis_zero _
theorem B_ll (n k : ℕ) : B (n+k,0) (k,0)=
    G^2*R^2*(W n 0 - if k=0 then 0 else T*W (n+1) 0) := by
  cases k with
  | zero =>
    rw [show B (n+0,0) (0,0)=G*C (n,0) 0 from B_zero _]
    simp [C,U_formula,EW];ring
  | succ k =>
    rw [B_col]
    simp only [C,U_formula,EW,ite_eq_right (Nat.succ_ne_zero _)]
    rw [ite_eq_left (by omega),ite_eq_left (by omega),show n+(k+1)-(k+1)=n by omega,
      show n+(k+1)-k=n+1 by omega]
    ring

theorem drive_ll (n k : ℕ) : drive (n,0) + T^4*mark₀ n 0 0 0 -
    (1-T^4)*(W n 0 - if k=0 then 0 else T*W (n+1) 0) =
    coeffBand n + if n=0 ∧ k=0 then T^2-T^6 else 0 := by
  by_cases h : n≤2
  · interval_cases n <;> by_cases hk : k=0 <;>
      norm_num [drive,W,mark₀,coeffBand,hk] <;> ring
  have he : W n 0 = 0 := by unfold W;rw [ite_eq_right (by omega),ite_eq_right (by omega)]
  have hf : W (n+1) 0 = 0 := by unfold W;rw [ite_eq_right (by omega),ite_eq_right (by omega)]
  have hg : W n 1 = 0 := by unfold W;rw [ite_eq_right (by omega),ite_eq_right (by omega)]
  have hi : W (n+1) 1 = 0 := by unfold W;rw [ite_eq_right (by omega),ite_eq_right (by omega)]
  have hb : coeffBand n=0 := by unfold coeffBand;split_ifs <;> first|omega|rfl
  simp [drive,he,hf,hg,hi,hb,mark₀,show n≠0 by omega]

theorem ident_ll (n k : ℕ) : identityD (n+k,0) (k,0) := by
  have hh : dig (n+k,0) (k,0) = coeffBand n + if n=0 ∧ k=0 then T^2-T^6 else 0 := by
    have h : Δ (n+k,0) (k,0) = n := by simp only [Δ,Nat.dist];omega
    simp [dig,h]
  unfold identityD diff
  rw [mul_sub,A_ll,B_ll,hh,← drive_ll]
  ring



theorem W_tall (n : ℕ) : W (n+2) 0=0 := by
  unfold W;rw [ite_eq_right (by omega),ite_eq_right (by omega)]

theorem edge_op (n k : ℕ) : diff (n+1,0) (0,k+1) = T^2*A (n+2,0) (0,k) := by
  have hb : B (n+1,0) (0,k+1) =
      G*(C (n+1,0) (0,k+1)-T*C (n+1,0) (0,k)) := by
    have h := congrFun (B_resol (n+1,0)) (0,k+1)
    simpa [Nop,Lop,ry,rx,shift,prev,B,C] using h
  have ha := A_rec (n+1,0) (0,k+1)
  have h₁ : A (diag (n+1,0)) (0,k+1) = A (n+2,0) (0,k) :=
    A_inc (0,1) (n+2,0) (0,k)
  have h₂ : C (row (n+1,0)) (0,k+1) = C (n+1,0) (0,k) :=
    C_inc (0,1) (n+1,0) (0,k)
  have h₃ : C (col (n+1,0)) (0,k+1)=0 := by simp [C,U_formula,EW,col]
  have h₄ : C (diag (n+1,0)) (0,k+1)=0 := by
    rw [show C (diag (n+1,0)) (0,k+1)=C (n+2,0) (0,k) from C_inc (0,1) (n+2,0) (0,k)]
    cases k <;> simp [C,U_formula,EW,W_tall]
  rw [h₁,h₂,h₃,h₄] at ha
  unfold diff
  linear_combination ha-hb

theorem A_op_zero (n k : ℕ) : (1-T^4)*A (n+2,0) (0,k) =
    if n=0 ∧ k=0 then G^2*R^2*T^4 else 0 := by
  induction k generalizing n with
  | zero =>
    have he := A_ll (n+2) 0
    rw [Nat.add_zero] at he
    have hn := drive_ll (n+2) 0
    simp only [W_tall,ite_true,sub_zero,mul_zero,Nat.succ_ne_zero,false_and,ite_false,add_zero] at hn
    rw [he,hn]
    unfold coeffBand
    by_cases h : n=0 <;> simp [h]
  | succ k ih =>
    have hb : B (n+2,0) (0,k+1) = 0 := by
      have h := congrFun (B_resol (n+2,0)) (0,k+1)
      cases k <;> simpa [Nop,Lop,ry,rx,shift,prev,B,U_formula,EW,W_tall] using h
    have ha := edge_op (n+1) k
    unfold diff at ha
    rw [hb,sub_zero] at ha
    rw [ha,mul_left_comm,ih (n+1)]
    simp

theorem ident_op (n k : ℕ) : identityD (n+1,0) (0,k+1) := by
  have h : Δ (n+1,0) (0,k+1) = n+k+2 := by simp only [Δ,Nat.dist];omega
  unfold identityD
  rw [edge_op,mul_left_comm,A_op_zero]
  by_cases h' : n=0 ∧ k=0
  · obtain ⟨rfl,rfl⟩ := h'
    norm_num [dig,Δ,Nat.dist,coeffBand];ring
  have he : coeffBand (n+k+2)=0 := by unfold coeffBand;rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]
  simp [dig,h,he,h']



theorem same_axis (i j : ℕ) : identityD (i,0) (j,0) := by
  rcases le_total j i with h|h
  · simpa only [Nat.sub_add_cancel h] using ident_ll (i-j) j
  · exact (ident_symm _ _).mpr (by simpa only [Nat.sub_add_cancel h] using ident_ll (j-i) i)
theorem opp_axis (i j : ℕ) : identityD (i,0) (0,j) := by
  cases i with
  | zero => exact (ident_swap (0,0) (j,0)).mpr (same_axis 0 j)
  | succ i =>
    cases j with
    | zero => exact same_axis (i+1) 0
    | succ j => exact ident_op i j

theorem from_axis (x : Idx) (ha : ∀ i, identityD x (i,0))
    (hb : ∀ j, identityD x (0,j)) (y : Idx) : identityD x y := by
  rcases y with ⟨i,j⟩
  induction i generalizing j with
  | zero => exact hb j
  | succ i ih =>
    cases j with
    | zero => exact ha _
    | succ j => exact ident_diag _ (i,j) (ih j)

theorem matrixD (x y : Idx) : (1-T^4)*diff x y = G^2*R^2*dig x y := by
  have he (i : ℕ) (v : Idx) := from_axis (i,0) (same_axis i) (opp_axis i) v
  apply from_axis x _ _ y
  · intro i;exact (ident_symm _ _).mpr (he i x)
  · intro j
    apply (ident_symm _ _).mpr
    exact (ident_swap (j,0) x.swap).mpr (he j x.swap)



def reframe (f : Mat) (x y : Idx) := f (x.1,y.2) (y.1,x.2)
theorem tr4_reframe (f : Mat) (x y : Idx) :
    tr4 (reframe f) x y = reframe (tr4 f) x y := by
  rcases x with ⟨i,j⟩
  rcases y with ⟨a,b⟩
  unfold tr4 reframe tr2
  dsimp only
  congr 1
  funext p
  have he (q : ℕ) : tr1 (fun r => tr1 (fun s => f (p,s) (r,q)) b) a =
      tr1 (fun s => tr1 (fun r => f (p,s) (r,q)) a) b := tr1_comm _ _ _
  simp_rw [he]
  rw [tr1_comm (fun q s => tr1 (fun r => f (p,s) (r,q)) a)]
  simp_rw [tr1_comm (fun q r => f (p,_) (r,q))]

def e₀ (x : Idx) : S := if x=0 then 1 else 0
def geom (x : Idx) := T^(x.1+x.2)
theorem tr2_geom (x : Idx) : tr2 geom x=R^2*e₀ x := by
  have he : geom = fun i : Idx => geo i.1*geo i.2 := by funext i;exact pow_add _ _ _
  rw [he]
  unfold tr2
  simp only [tr1_left,tr1_geo,tr1_right,e₀,Prod.ext_iff]
  split_ifs <;> simp_all [pow_two]

def K0 (x y : Idx) := EF Z (x.1+1) (x.2+1) (y.1+1) (y.2+1)
def strip (x y : Idx) := reframe dig x y - T^6*e₀ x*e₀ y
theorem K0_eq (x y : Idx) :
    K0 x y=reframe A0 x y-reframe B0 x y-G*T^6*(geom x*geom y) := by
  have he : AF Z (x.1+1) (x.2+1) (y.1+1) (y.2+1) = reframe A0 x y := by
    unfold reframe A0; apply GF_eq
    intro a
    simp [dst];omega
  rw [K0,reflection_eq zdiv,he,RF_base zdiv Tg Gg]
  simp only [geom,reframe,B0]
  rw [show x.1+1+(x.2+1)+(y.1+1)+(y.2+1)+2=6+(x.1+x.2)+(y.1+y.2) by omega,
    pow_add,pow_add]
  ring

theorem K0_tr (x y : Idx) :
    (1-T^4)*tr4 K0 x y=G^2*R^2*strip x y := by
  have hh : tr4 K0 x y= reframe diff x y - G*T^6*(R^2*e₀ x*(R^2*e₀ y)) := by
    have e (i : Idx) : tr2 (K0 i) y =
        tr2 (reframe A0 i) y-tr2 (reframe B0 i) y-G*T^6*(geom i*(R^2*e₀ y)) := by
      rw [funext (K0_eq i),tr2_sub,tr2_sub,tr2_left,tr2_left,tr2_geom]
    unfold tr4
    simp_rw [e,tr2_sub,tr2_left,tr2_right,tr2_geom]
    change tr4 (reframe A0) x y - tr4 (reframe B0) x y - _ = _
    rw [tr4_reframe,tr4_reframe]
    rfl
  rw [hh,mul_sub]
  unfold reframe strip
  rw [matrixD]
  have hf : (1-T^4)*R^2=G := by
    unfold G
    change (1-T^4)*R^2=(1+T^2)*R
    linear_combination (1+T^2)*R*Rq
  unfold reframe
  linear_combination -G*T^6*R^2*e₀ x*e₀ y*hf



theorem dvd_sumInf {f : ι → S} (n : ℕ) (h : ∀ i, (X:S)^n ∣ f i) :
    (X:S)^n ∣ ∑' i, f i := by
  by_cases hs : Summable f
  · apply X_pow_dvd_iff.mpr
    intro j hj
    have he := (PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff ℤ |>.mp hs.hasSum) j
    have hh (i : ι) : coeff j (f i)=0 := X_pow_dvd_iff.mp (h i) j hj
    simpa [hh] using he.tsum_eq.symm
  · simp [tsum_eq_zero_of_not_summable hs]

theorem decay_fibers {f : ι → S} {g : ι → κ → S} (h : decay f)
    (h' : ∀ i, decay (g i)) :
    decay (fun p : ι × κ => f p.1*g p.1 p.2) := by
  intro n
  let l := {a | ¬(X:S)^(n+1) ∣ f a}
  have hf : Set.Finite l := h n
  apply (hf.biUnion (fun i _ => (h' i n).image (fun j => (i,j)))).subset
  rintro ⟨i,j⟩ hh
  apply Set.mem_biUnion (show i ∈ l from fun he => hh (dvd_mul_of_dvd_left he _))
  exact ⟨j,fun he => hh (dvd_mul_of_dvd_right he _),rfl⟩

theorem wt2_symm (i j : Idx) : wt2 i j = wt2 j i := by
  unfold wt2
  rw [Q_symm i.1 j.1,Q_symm i.2 j.2]

theorem decay_tr (f : Plane) (h : decay f) : decay (tr2 f) := by
  have hf := decay_fibers h W_decay
  intro n
  apply ((hf n).image Prod.snd).subset
  intro i hi
  change ¬(X:S)^(n+1) ∣ tr2 f i at hi
  rw [tr2_eq] at hi
  by_contra hh
  apply hi
  apply dvd_sumInf
  intro j
  rw [wt2_symm,mul_comm]
  by_contra he
  exact hh ⟨(j,i),he,rfl⟩

def F0 (x : Idx) := WF Z (x.1+1) (x.2+1)
def V0 := tr2 F0
theorem F_decay : decay F0 := by
  intro n
  apply ((Set.finite_Iic n).prod (Set.finite_Iic n)).subset
  rintro ⟨i,j⟩ he
  by_contra hh
  change ¬ (i ≤ n ∧ j ≤ n) at hh
  apply he
  apply dvd_sumInf
  rintro ⟨x,y⟩
  split_ifs with h
  · obtain ⟨hu,hd,_⟩ := h
    apply (pow_dvd_pow_of_dvd zdiv _).trans
    apply pow_dvd_pow
    simp only [wt,len]
    dsimp only at hu hd
    omega
  · exact dvd_zero _

theorem V_decay : decay V0 := decay_tr _ F_decay



def dot (f g : Plane) := ∑' i, f i*g i
def act (m : Mat) (f : Plane) (i : Idx) := dot f (m i)
theorem dot_left (a : S) (f g : Plane) (h : decay f) :
    dot (fun i => a*f i) g=a*dot f g := by
  rw [dot,dot,mul_ts _ (h.smul g).sum]
  exact tsum_congr (fun i => mul_assoc _ _ _)
theorem dot_right (a : S) (f g : Plane) (h : decay f) :
    dot f (fun i => a*g i)=a*dot f g := by
  rw [dot,dot,mul_ts _ (h.smul g).sum]
  exact tsum_congr (fun i => mul_left_comm _ _ _)

theorem dot_tr (f g : Plane) (h : decay f) : dot (tr2 f) g = dot f (tr2 g) := by
  have ht := (decay_fibers h W_decay).smul (fun p => g p.2)
  have he (i) : Summable (fun j => wt2 i j*f j) := ((W_decay i).smul f).sum
  unfold dot
  simp_rw [tr2_eq,ts_mul _ (he _),mul_ts _ ((W_decay _).smul _).sum]
  have hh := Summable.tsum_comm (f:=fun a b => f a*wt2 a b*g b) ht.sum
  refine Eq.trans ?_ (hh.trans ?_)
  · apply tsum_congr
    intro b
    apply tsum_congr
    intro a
    rw [wt2_symm b a,mul_comm (wt2 a b)]
  · simp only [mul_assoc]

theorem tr_act (f : Plane) (m : Mat) (h : decay f) (i : Idx) :
    tr2 (act m f) i = dot f (fun j => tr2 (fun a => m a j) i) := by
  rw [tr2_eq]
  unfold act dot
  simp_rw [tr2_eq,mul_ts _ (h.smul _).sum,mul_ts _ ((W_decay i).smul _).sum]
  have hd := (h.prod (W_decay i)).smul (fun ab => m ab.2 ab.1)
  have hh := Summable.tsum_comm (f:=fun a b => f a*wt2 i b*m b a) hd.sum
  simpa only [mul_assoc,mul_left_comm] using hh

theorem tr_act_tr (f : Plane) (m : Mat) (h : decay f) (i : Idx) :
    R^2*tr2 (act m f) i = act (tr4 m) (tr2 f) i := by
  let g := fun j => tr2 (fun a => m a j) i
  have e : tr4 m i = tr2 g := funext fun j => tr2_comm _ _ _
  rw [tr_act _ _ h,act,e,dot_tr _ _ h]
  simp_rw [show tr2 (tr2 g)=(fun j => R^2*g j) by funext j;exact tr2_twice _ _,dot_right _ f g h]
  rfl



theorem F_eq : F0 = fun x => ((1+T^2)*T^2)*geom x + Z^2*act K0 F0 x := by
  funext x
  rw [F0,transfer zdiv,EF_boundary zdiv Tg Gg _ _ _ _ (Or.inr ⟨rfl,rfl⟩),Gq,act,dot,
    mul_ts _ (F_decay.smul _).sum]
  congr 1
  · unfold geom
    rw [show x.1+1+(x.2+1)+0+0 = 2+(x.1+x.2) by omega,pow_add,mul_assoc]
  · apply tsum_congr
    intro i
    unfold F0 K0
    ring

theorem V_eq (x : Idx) :
    V0 x=(1+T^2)*T^2*(R^2*e₀ x)+Z^2*tr2 (act K0 F0) x := by
  change tr2 F0 x=_
  rw [F_eq,tr2_add,tr2_left,tr2_geom,tr2_left]
  rw [←F_eq]

theorem V_origin :
    WF Z 0 0 = (1+T^2) + (Z^2*(1+T^2)*T^2)*V0 0 := by
  rw [transfer zdiv,EF_boundary zdiv Tg Gg _ _ _ _ (Or.inl ⟨rfl,rfl⟩),Gq]
  have he : V0 0=dot F0 geom := by
    unfold V0 dot
    rw [tr2_eq]
    apply tsum_congr
    intro i
    change Q 0 i.1*Q 0 i.2*F0 i=F0 i*T^(i.1+i.2)
    rw [Q,Q,pow_add,mul_comm]
  rw [he,dot,mul_ts _ (F_decay.smul _).sum]
  simp only [Nat.add_zero,pow_zero,mul_one]
  congr 1
  apply tsum_congr
  intro i
  rw [EF_boundary zdiv Tg Gg _ _ _ _ (Or.inl ⟨rfl,rfl⟩),Gq]
  unfold F0 geom
  rw [show 0+0+(i.1+1)+(i.2+1)=2+(i.1+i.2) by omega,pow_add]
  ring

theorem Rnz : R ≠ 0 := by
  intro h
  have := Rq; rw [h,zero_mul] at this; exact zero_ne_one this
theorem V_act (x : Idx) :
    (1-T^4)*tr2 (act K0 F0) x = G^2 * act strip V0 x := by
  have hh (x : Idx) : (1-T^4)*dot V0 (tr4 K0 x)=G^2*R^2*dot V0 (strip x) := by
    rw [←dot_right _ _ _ V_decay,←dot_right _ _ _ V_decay]
    exact congrArg (dot V0) (funext (K0_tr x))
  apply mul_left_cancel₀ (pow_ne_zero 2 Rnz)
  rw [mul_left_comm,tr_act_tr _ _ F_decay]
  unfold act
  change (1-T^4)*dot V0 (tr4 K0 x)=_
  rw [hh]
  ring

theorem layer_step (x : Idx) :
    (1-T^4)*(V0 x-(1+T^2)*T^2*R^2*e₀ x)=T^2*R^2*act strip V0 x := by
  have he : Z*G=T*R := by
    change Z*((1+T^2)*R)=_
    rw [←mul_assoc,←Tg]
  rw [V_eq,←mul_assoc (a:=(1+T^2)*T^2),add_sub_cancel_left,mul_left_comm,V_act,
    ←mul_assoc (a:=Z^2),←mul_pow,he,mul_pow]


theorem e₀_swap (x : Idx) : e₀ x.swap=e₀ x := by
  simp [e₀,Prod.ext_iff,and_comm]
theorem strip_swap (x y : Idx) : strip x.swap y.swap=strip x y := by
  rw [strip,strip,e₀_swap,e₀_swap]
  unfold reframe
  change dig ((y.1,x.2) : Idx).swap ((x.1,y.2) : Idx).swap - _ = _
  rw [dig_swap,dig_symm]

theorem v_symm (x : Idx) : V0 x.swap=V0 x := by
  have H (n : ℕ) (i : Idx) : (X:S)^n ∣ V0 i.swap - V0 i := by
    induction n generalizing i with
    | zero => simp
    | succ n ih =>
      have he : (X:S)^n ∣ act strip V0 i.swap - act strip V0 i := by
        unfold act dot
        rw [←(Equiv.prodComm ℕ ℕ).tsum_eq (fun y => V0 y * strip i.swap y)]
        have hs : Summable (fun y : Idx => V0 y.swap * strip i.swap y.swap) :=
          (V_decay.smul (strip i.swap)).sum.comp_injective Prod.swap_injective
        simp only [Equiv.prodComm_apply]
        rw [←hs.tsum_sub (V_decay.smul (strip i)).sum]
        apply dvd_sumInf
        intro y
        rw [strip_swap,←sub_mul]
        exact dvd_mul_of_dvd_left (ih y) _
      have e := layer_step i.swap
      rw [e₀_swap] at e
      have hh : V0 i.swap - V0 i=T^4*(V0 i.swap - V0 i)+
          T^2*R^2*(act strip V0 i.swap - act strip V0 i) := by
        linear_combination e - layer_step i
      rw [hh,pow_succ',show T^4=(X:S)*T^3 by exact pow_succ' _ 3]
      apply dvd_add
      · rw [mul_assoc]
        exact mul_dvd_mul (dvd_refl _) (dvd_mul_of_dvd_right (ih i) _)
      · rw [pow_two,mul_assoc,mul_assoc]
        exact mul_dvd_mul tdiv (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right he _) _)
  ext n
  exact sub_eq_zero.mp (by simpa using X_pow_dvd_iff.mp (H (n+1) x) n (Nat.lt_succ_self _))

abbrev S₂ := PowerSeries (ZMod 2)
def red : S →+* S₂ := PowerSeries.map (Int.castRingHom (ZMod 2))
theorem red_ts {f : ι → S} (h : Summable f) :
    red (∑' i, f i) = ∑' i, red (f i) := by
  symm
  apply HasSum.tsum_eq
  rw [WithPiTopology.hasSum_iff_hasSum_coeff]
  intro n
  have hn := (WithPiTopology.hasSum_iff_hasSum_coeff ℤ |>.mp h.hasSum) n
  simp only [red,coeff_map]
  exact hn.map (Int.castRingHom (ZMod 2)) (continuous_of_discreteTopology)

theorem tm2 : (2:S₂)=0 := by
  have h : (2:ZMod 2)=0 := by decide
  have e := congrArg (PowerSeries.C (R:=ZMod 2)) h
  rwa [map_ofNat,map_zero] at e

theorem add2 (a : S₂) : a+a=0 := by rw [←two_mul,tm2,zero_mul]

theorem diag_red (f : Plane) (h : Summable f) (e : ∀ i : Idx, f i.swap=f i) :
    red (∑' i, f i) = ∑' j : ℕ, red (f (j,j)) := by
  let g := ({i : Idx | i.1 < i.2} : Set Idx).indicator f
  let k := ({i : Idx | i.1=i.2} : Set Idx).indicator f
  have hg : Summable g := h.indicator _
  have hk : Summable k := h.indicator _
  have hh : Summable (fun i : Idx => g i.swap) := hg.comp_injective Prod.swap_injective
  have he : ∑' i, f i = (∑' i, g i) + (∑' i, g i) + (∑' i, k i) := by
    have em : ∑' i : Idx, g i.swap = ∑' i, g i := (Equiv.prodComm ℕ ℕ).tsum_eq g
    rw [show (∑' i, g i) + (∑' i, g i) = (∑' i, g i) + (∑' i : Idx, g i.swap) by rw [em],←hg.tsum_add hh,←(hg.add hh).tsum_add hk]
    apply tsum_congr
    intro i
    simp only [g,k,Set.indicator,Set.mem_ofPred_eq,Prod.fst_swap,Prod.snd_swap,e]
    split_ifs <;> try omega
    all_goals simp
  rw [he,map_add,map_add,add2,zero_add,red_ts hk]
  let a : ℕ → Idx := fun j => (j,j)
  have ha : Function.Injective a := fun i j h => congrArg Prod.fst h
  rw [←ha.tsum_eq]
  · simp [a,k]
  · rintro ⟨i,j⟩ h
    by_cases h' : i=j
    · subst j;exact ⟨i,rfl⟩
    · exact False.elim (h (by simp [k,h']))

def u2 (i : ℕ) := red (V0 (i,i))
theorem diag_act (i : ℕ) :
    red (act strip V0 (i,i)) = ∑' j : ℕ, u2 j * red (strip (i,i) (j,j)) := by
  unfold act dot
  rw [diag_red _ (V_decay.smul (strip (i,i))).sum]
  · simp only [map_mul,u2]
  · intro x
    rw [v_symm,show strip (i,i) (Prod.swap x)=strip (i,i) x from strip_swap (i,i) x]
theorem redT : red T = X := PowerSeries.map_X _
theorem tm4 : (4:S₂)=0 := by rw [show (4:S₂)=2+2 by norm_num,tm2,add_zero]
theorem strip_diag (i j : ℕ) :
    red (strip (i,i) (j,j)) =
      (if i+1=j then X^(4*i+6) else 0) + (if j+1=i then X^(4*j+6) else 0)
      - (if i=0 ∧ j=0 then X^6 else 0) := by
  have h0 : red (T^6 * e₀ (i,i) * e₀ (j,j)) = (if i=0 ∧ j=0 then X^6 else 0) := by
    simp only [e₀,Prod.ext_iff,Prod.fst_zero,Prod.snd_zero,and_self]
    split_ifs <;> simp_all [redT]
  rw [strip,map_sub,h0]
  congr 1
  unfold reframe dig Δ
  dsimp only
  rw [add_comm j i,min_self]
  by_cases h : i=j
  · subst j
    simp only [Nat.dist_self,coeffBand,↓reduceIte, and_self,map_mul,map_pow,redT,
      map_add,map_sub,map_ofNat,tm4,zero_mul,add_zero,Nat.succ_ne_self]
    rw [show (X^2 + X^6 + (X^2-X^6):S₂)=0 by rw [show ∀ a b : S₂, a+b+(a-b)=a+a by intros;ring,add2],mul_zero]
  have h' : ¬(i=j ∧ j=i) := by tauto
  have h1 : Nat.dist (i+i) (j+j) ≠ 0 := by simp only [Nat.dist];omega
  have h2 : Nat.dist (i+i) (j+j) ≠ 1 := by simp only [Nat.dist];omega
  rw [ite_eq_right h',add_zero,coeffBand,ite_eq_right h1,ite_eq_right h2]
  split_ifs <;> try (simp only [Nat.dist] at *;omega)
  all_goals simp only [map_pow,redT,map_zero,mul_zero,add_zero,zero_add,←pow_add]
  all_goals congr 1; omega

theorem act_pos (i : ℕ) : red (act strip V0 (i+1,i+1)) =
    u2 (i+2) * X^(4*i+10) + u2 i * X^(4*i+6) := by
  rw [diag_act,tsum_eq_sum (s:={i+2,i})]
  · rw [sum_insert (by simp),sum_singleton,strip_diag,strip_diag]
    simp [show 4*(i+1)+6=4*i+10 by omega]; left; omega
  · intro j hj
    simp only [mem_insert,mem_singleton,not_or] at hj
    rw [strip_diag,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]
    simp
theorem act_zero : red (act strip V0 (0,0)) =
    u2 1 * X^6 - u2 0 * X^6 := by
  rw [diag_act,tsum_eq_sum (s:={1,0})]
  · rw [sum_insert (by simp),sum_singleton,strip_diag,strip_diag]
    simp [sub_eq_add_neg]
  · intro j hj
    simp only [mem_insert,mem_singleton,not_or] at hj
    rw [strip_diag,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]
    simp

theorem diag_main (i : ℕ) :
    (1-X^8)*u2 i = (1-X^4)*(1+X^2)*X^2*red (e₀ (i,i)) + X^2*red (act strip V0 (i,i)) := by
  have h := congrArg red (layer_step (i,i))
  have g := congrArg red Rq
  simp only [map_mul,map_add,map_pow,map_sub,map_one,redT] at h g
  unfold u2
  have h' : (1-X^2)^2 * (1-X^4) = (1-X^8:S₂) := by
    have h2 : (1-X^2:S₂)^2=1+X^4 := by rw [sub_sq,tm2];ring
    rw [h2];ring
  have g' : (red R)^2*(1-X^2)^2=1 := by rw [←mul_pow,g,one_pow]
  rw [←h']
  linear_combination (1-X^2)^2*h + ((1-X^4)*(1+X^2)*X^2*red (e₀ (i,i)) + X^2*red (act strip V0 (i,i)))*g'
theorem u2_main (i : ℕ) :
    (1-X^8)*u2 (i+1)= X^(4*i+12)*u2 (i+2) + X^(4*i+8)*u2 i := by
  rw [diag_main,act_pos]
  have h : e₀ (i+1,i+1)=0 := by simp [e₀,Prod.ext_iff]
  rw [h,map_zero,mul_zero,zero_add,mul_add,mul_comm (u2 _),mul_comm (u2 i),←mul_assoc,
    ←mul_assoc,←pow_add,←pow_add,show 2+(4*i+10)=4*i+12 by omega,show 2+(4*i+6)=4*i+8 by omega]
theorem u2_origin :
    (1-X^8)*u2 0 = (1-X^4)*(1+X^2)*X^2 + X^8*u2 1 - X^8*u2 0 := by
  rw [diag_main,act_zero,show e₀ (0,0)=1 by simp [e₀,Prod.ext_iff],map_one]
  ring

def cutAt {A : Type} [Semiring A] (d : ℕ) (f : PowerSeries A) : Prop :=
    ∀ m, d ≤ m → coeff m f = 0

theorem u2_vanish (P : S₂) (d : ℕ) (h0 : cutAt d (P*u2 0)) (h1 : cutAt d (P*u2 1))
    (i m : ℕ) (h : d+2 ≤ m+2*i) : coeff m (P*u2 i)=0 := by
  induction i using Nat.twoStepInduction generalizing m with
  | zero => exact h0 m (by omega)
  | one => exact h1 m (by omega)
  | more i ih ih' =>
    have e : X^(4*i+12)*(P*u2 (i+2)) =
        P*u2 (i+1) - X^8*(P*u2 (i+1)) - X^(4*i+8)*(P*u2 i) := by
      linear_combination -P*u2_main i
    rw [←coeff_X_pow_mul (P*u2 (i+2)) (4*i+12) m,e,map_sub,map_sub,
      coeff_X_pow_mul',coeff_X_pow_mul',ite_eq_left (by omega),ite_eq_left (by omega),
      ih' _ (by omega),ih' _ (by omega),ih _ (by omega),sub_zero,sub_zero]

theorem u2_backward (d : ℕ) (h : u2 d=0) (h' : u2 (d+1)=0) : u2 0=0 ∧ u2 1=0 := by
  induction d with
  | zero => exact ⟨h,h'⟩
  | succ d ih =>
    have e := u2_main d
    rw [h,h',mul_zero,mul_zero,zero_add] at e
    exact ih ((mul_eq_zero.mp e.symm).resolve_left (pow_ne_zero _ X_ne_zero)) h

theorem u2_not_both (d : ℕ) : ¬(u2 d=0 ∧ u2 (d+1)=0) := by
  rintro ⟨h,h'⟩
  obtain ⟨h0,h1⟩ := u2_backward d h h'
  have e := u2_origin
  rw [h0,h1,mul_zero,mul_zero,add_zero,sub_zero] at e
  have eh : (1-X^4:S₂)≠0 := by intro hd;simpa using congrArg constantCoeff hd
  have ef : (1+X^2:S₂)≠0 := by intro hd;simpa using congrArg constantCoeff hd
  exact mul_ne_zero (mul_ne_zero eh ef) (pow_ne_zero _ X_ne_zero) e.symm

theorem u2_irrat (P : S₂) (hP : P ≠ 0) (d : ℕ)
    (h0 : cutAt d (P*u2 0)) (h1 : cutAt d (P*u2 1)) : False := by
  have hh (i : ℕ) (hi : d+2 ≤ 2*i) : u2 i=0 := by
    apply (mul_eq_zero.mp (show P*u2 i=0 from ?_)).resolve_left hP
    ext m
    rw [u2_vanish P d h0 h1 i m (by omega),map_zero]
  exact u2_not_both (d+2) ⟨hh _ (by omega),hh _ (by omega)⟩

section Poly
variable {A : Type} [CommRing A] {f g : PowerSeries A}
def poly (p : PowerSeries A) := ∃ d, cutAt d p
theorem poly_of_coe (p : Polynomial A) : poly (p : PowerSeries A) := by
  refine ⟨p.natDegree+1,fun m hm => ?_⟩
  rw [Polynomial.coeff_coe]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt hm
theorem poly.coe (h : poly f) : ∃ p : Polynomial A, (p : PowerSeries A)=f := by
  obtain ⟨d,h⟩ := h
  refine ⟨trunc d f,?_⟩
  ext m
  rw [Polynomial.coeff_coe,coeff_trunc]
  split_ifs with hm
  · rfl
  · exact (h m (by omega)).symm
theorem poly_X : poly (X : PowerSeries A) := by
  simpa only [Polynomial.coe_X] using poly_of_coe (Polynomial.X (R:=A))
theorem poly_one : poly (1 : PowerSeries A) := by
  exact ⟨1,fun m hm => by rw [coeff_one,ite_eq_right (by omega)]⟩
theorem poly.add (h : poly f) (k : poly g) : poly (f+g) := by
  obtain ⟨x,rfl⟩ := h.coe
  obtain ⟨y,rfl⟩ := k.coe
  simpa only [Polynomial.coe_add] using poly_of_coe (x+y)
theorem poly.sub (h : poly f) (k : poly g) : poly (f-g) := by
  obtain ⟨x,rfl⟩ := h.coe
  obtain ⟨y,rfl⟩ := k.coe
  simpa only [Polynomial.coe_sub] using poly_of_coe (x-y)
theorem poly.mul (h : poly f) (k : poly g) : poly (f*g) := by
  obtain ⟨x,rfl⟩ := h.coe
  obtain ⟨y,rfl⟩ := k.coe
  simpa only [Polynomial.coe_mul] using poly_of_coe (x*y)
theorem poly.pow (h : poly f) (n : ℕ) : poly (f^n) := by
  induction n with
  | zero => rw [pow_zero];exact poly_one
  | succ n ih => rw [pow_succ];exact ih.mul h
theorem poly.unshift (n : ℕ) (h : poly (X^n*f)) : poly f := by
  obtain ⟨d,h⟩ := h
  exact ⟨d,fun m hm => by rw [←coeff_X_pow_mul f n m];exact h _ (by omega)⟩
end Poly

theorem u2_norat (P : S₂) (hP : P ≠ 0) (hp : poly P) (h0 : poly (P*u2 0)) : False := by
  have h1 : poly (P*u2 1) := by
    apply poly.unshift 8
    rw [show X^8*(P*u2 1)=P*u2 0 - P*((1-X^4)*(1+X^2)*X^2) by
        linear_combination -P*u2_origin]
    exact h0.sub (hp.mul (((poly_one.sub (poly_X.pow 4)).mul (poly_one.add (poly_X.pow 2))).mul (poly_X.pow 2)))
  obtain ⟨a,ha⟩ := h0
  obtain ⟨b,hb⟩ := h1
  exact u2_irrat P hP (max a b) (fun m h => ha m (by omega)) (fun m h => hb m (by omega))

end
end Avoidance
