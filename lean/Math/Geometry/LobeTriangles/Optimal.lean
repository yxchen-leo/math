module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Geometry.LobeTriangles.Finite
public import Math.Geometry.LobeTriangles.Tail
public import Math.Geometry.LobeTriangles.ExponentLimit
public import Math.Geometry.LobeTriangles.Correspondence

/-!
# Optimal integers and finite values

The tables supply strict bounds at single exponents. The six runs
cover every competing exponent below 4A² and the tail estimate covers
all larger exponents.
-/

@[expose] public section
noncomputable section
namespace Lobe.Fixed.IntegerOpt
open Set

def value (A : ℝ) (n : ℕ) := sSup (slice A n)
def optimal (A : ℝ) (n : ℕ) : Prop :=
  0 < n ∧ value A n = sSup (planeFamily A) ∧
    ∀ k : ℕ, 0 < k → k ≠ n → value A k < value A n

lemma realized {A : ℝ} {n : ℕ} (hA : 1 < A) (hn : 0 < n) :
    ∃ z ∈ tents A n, 0 < z.1 ∧ 0 < z.2 ∧ value A n = score A n z := by
  obtain ⟨z,hz,hw,hh,hm⟩ := slice_maximum hA hn
  exact ⟨z,hz,hw,hh,hm.csSup_eq⟩

lemma score_le {A : ℝ} {n : ℕ} (hA : 1 < A) (hn : 0 < n) {z : ℝ × ℝ}
    (hz : z ∈ tents A n) (hw : 0 < z.1) (hh : 0 < z.2) : score A n z ≤ value A n := by
  obtain ⟨hi,he⟩ := make_plane hA hn hz hw hh
  obtain ⟨v,_,_,_,hm⟩ := slice_maximum hA hn
  rw [value,hm.csSup_eq]
  exact hm.2 ⟨-z.1,z.1,0,z.2,neg_lt_self hw,hh.ne',hi,he⟩

lemma Seen.bounds {A : ℝ} {n p : ℕ} (h : Seen A n p) (hA : 1 < A) (hn : 0 < n) :
    (decV p 20).v < value A n ∧ value A n < (decV (p+1) 20).v := by
  obtain ⟨z,hz,hw,hh,he⟩ := h.1
  refine ⟨he.trans_le (score_le hA hn hz hw hh),?_⟩
  obtain ⟨v,hv,_,_,hv'⟩ := realized hA hn
  rw [hv']
  exact h.2 v hv

lemma unique_best {A : ℝ} {n : ℕ} (hA : 1 < A) (hn : 0 < n)
    (h : ∀ k : ℕ, 0 < k → k ≠ n → value A k < value A n) : optimal A n := by
  have hm := Lobe.Fixed.answer.1 A hA
  refine ⟨hn,le_antisymm ?_ ?_,h⟩
  · obtain ⟨z,hz,hw,hh,he⟩ := realized hA hn
    obtain ⟨hi,hv⟩ := make_plane hA hn hz hw hh
    exact hm.2 ⟨n,-z.1,z.1,0,z.2,hn,neg_lt_self hw,hh.ne',hi,he.trans hv⟩
  obtain ⟨k,hk,z,hz,hw,hh,he⟩ := center_plane hA hm.1
  rw [he]
  apply le_trans (score_le hA hk hz hw hh)
  rcases eq_or_ne k n with hkn | hkn
  · exact hkn ▸ le_rfl
  exact (h k hk hkn).le

theorem winner {a n p q : ℕ} {xs ys : List (ℕ × ℕ)}
    (ha : 10 ≤ (a:ℝ)) (hn : 0 < n) (hp : rate < (decV p 20).v)
    (h : verifyRow a n q p)
    (hl : run (stepV a) (decV p 20) (n-1) 1 xs)
    (hu : run (stepV a) (decV p 20) (4*a^2-1) (n+1) ys) :
    optimal a n := by
  have hA : 1 < (a:ℝ) := by linarith
  have hc : 0 < (decV p 20).v := lt_trans (by norm_num [rate] : (0:ℝ)<rate) hp
  have hN := ((seen hA h).bounds hA hn).1
  apply unique_best hA hn
  intro k hk hne
  obtain ⟨z,hz,_,_,he⟩ := realized hA hk
  rw [he]
  apply lt_trans _ hN
  rcases le_or_gt (4*a^2) k with hb|hb
  · exact (tail ha (by exact_mod_cast hb) z hz).trans hp
  rcases hne.lt_or_gt with hkn|hkn
  · exact run_sound hA hc hl ⟨hk,by omega⟩ z hz
  exact run_sound hA hc hu ⟨hkn,by omega⟩ z hz

theorem best10 : optimal 10 188 := by
  simpa only [Nat.cast_ofNat] using
    winner (a:=10) (n:=188) (p:=89538227583272901025)
      (by norm_num) (by norm_num) (by rw [decV_v];norm_num [rate])
      row_188 run10_0 run10_1

theorem best100 : optimal 100 18803 := by
  simpa only [Nat.cast_ofNat] using
    winner (a:=100) (n:=18803) (p:=89552946621230877425)
      (by norm_num) (by norm_num) (by rw [decV_v];norm_num [rate])
      row_18803 run100_0 run100_1

theorem best1000 : optimal 1000 1880215 := by
  simpa only [Nat.cast_ofNat] using
    winner (a:=1000) (n:=1880215) (p:=89553093635929799262)
      (by norm_num) (by norm_num) (by rw [decV_v];norm_num [rate])
      row_1880215 run1000_0 run1000_1

lemma value_enclosure {a n k p : ℕ} (ha : 1 < (a:ℝ)) (hn : 0 < n) (h : verifyRow a n k p) :
    (p:ℝ)/10^20 < value a n ∧ value a n < ((p:ℝ)+1)/10^20 := by
  have b := (seen ha h).bounds ha hn
  rwa [decV_v,decV_v,Nat.cast_add,Nat.cast_one] at b

theorem value_187 :
    (89538102306831462589:ℝ)/10^20 < value 10 187 ∧
    value 10 187 < 89538102306831462590/10^20 := by
  simpa only [Nat.cast_ofNat,show (89538102306831462589:ℝ)+1=89538102306831462590 by norm_num] using
    value_enclosure (a:=10) (n:=187) (by norm_num) (by norm_num) row_187

theorem value_188 :
    (89538227583272901025:ℝ)/10^20 < value 10 188 ∧
    value 10 188 < 89538227583272901026/10^20 := by
  simpa only [Nat.cast_ofNat,show (89538227583272901025:ℝ)+1=89538227583272901026 by norm_num] using
    value_enclosure (a:=10) (n:=188) (by norm_num) (by norm_num) row_188

theorem value_189 :
    (89538220065943654665:ℝ)/10^20 < value 10 189 ∧
    value 10 189 < 89538220065943654666/10^20 := by
  simpa only [Nat.cast_ofNat,show (89538220065943654665:ℝ)+1=89538220065943654666 by norm_num] using
    value_enclosure (a:=10) (n:=189) (by norm_num) (by norm_num) row_189

theorem value_18799 :
    (89552946537760645024:ℝ)/10^20 < value 100 18799 ∧
    value 100 18799 < 89552946537760645025/10^20 := by
  simpa only [Nat.cast_ofNat,show (89552946537760645024:ℝ)+1=89552946537760645025 by norm_num] using
    value_enclosure (a:=100) (n:=18799) (by norm_num) (by norm_num) row_18799

theorem value_18800 :
    (89552946578697193316:ℝ)/10^20 < value 100 18800 ∧
    value 100 18800 < 89552946578697193317/10^20 := by
  simpa only [Nat.cast_ofNat,show (89552946578697193316:ℝ)+1=89552946578697193317 by norm_num] using
    value_enclosure (a:=100) (n:=18800) (by norm_num) (by norm_num) row_18800

theorem value_18801 :
    (89552946606251773468:ℝ)/10^20 < value 100 18801 ∧
    value 100 18801 < 89552946606251773469/10^20 := by
  simpa only [Nat.cast_ofNat,show (89552946606251773468:ℝ)+1=89552946606251773469 by norm_num] using
    value_enclosure (a:=100) (n:=18801) (by norm_num) (by norm_num) row_18801

theorem value_18802 :
    (89552946620428347761:ℝ)/10^20 < value 100 18802 ∧
    value 100 18802 < 89552946620428347762/10^20 := by
  simpa only [Nat.cast_ofNat,show (89552946620428347761:ℝ)+1=89552946620428347762 by norm_num] using
    value_enclosure (a:=100) (n:=18802) (by norm_num) (by norm_num) row_18802

theorem value_18803 :
    (89552946621230877425:ℝ)/10^20 < value 100 18803 ∧
    value 100 18803 < 89552946621230877426/10^20 := by
  simpa only [Nat.cast_ofNat,show (89552946621230877425:ℝ)+1=89552946621230877426 by norm_num] using
    value_enclosure (a:=100) (n:=18803) (by norm_num) (by norm_num) row_18803

theorem value_18804 :
    (89552946608663322644:ℝ)/10^20 < value 100 18804 ∧
    value 100 18804 < 89552946608663322645/10^20 := by
  simpa only [Nat.cast_ofNat,show (89552946608663322644:ℝ)+1=89552946608663322645 by norm_num] using
    value_enclosure (a:=100) (n:=18804) (by norm_num) (by norm_num) row_18804

theorem value_1880000 :
    (89553093604912019237:ℝ)/10^20 < value 1000 1880000 ∧
    value 1000 1880000 < 89553093604912019238/10^20 := by
  simpa only [Nat.cast_ofNat,show (89553093604912019237:ℝ)+1=89553093604912019238 by norm_num] using
    value_enclosure (a:=1000) (n:=1880000) (by norm_num) (by norm_num) row_1880000

theorem value_1880001 :
    (89553093605199455666:ℝ)/10^20 < value 1000 1880001 ∧
    value 1000 1880001 < 89553093605199455667/10^20 := by
  simpa only [Nat.cast_ofNat,show (89553093605199455666:ℝ)+1=89553093605199455667 by norm_num] using
    value_enclosure (a:=1000) (n:=1880001) (by norm_num) (by norm_num) row_1880001

theorem value_1880002 :
    (89553093605485553798:ℝ)/10^20 < value 1000 1880002 ∧
    value 1000 1880002 < 89553093605485553799/10^20 := by
  simpa only [Nat.cast_ofNat,show (89553093605485553798:ℝ)+1=89553093605485553799 by norm_num] using
    value_enclosure (a:=1000) (n:=1880002) (by norm_num) (by norm_num) row_1880002

theorem value_1880214 :
    (89553093635928668103:ℝ)/10^20 < value 1000 1880214 ∧
    value 1000 1880214 < 89553093635928668104/10^20 := by
  simpa only [Nat.cast_ofNat,show (89553093635928668103:ℝ)+1=89553093635928668104 by norm_num] using
    value_enclosure (a:=1000) (n:=1880214) (by norm_num) (by norm_num) row_1880214

theorem value_1880215 :
    (89553093635929799262:ℝ)/10^20 < value 1000 1880215 ∧
    value 1000 1880215 < 89553093635929799263/10^20 := by
  simpa only [Nat.cast_ofNat,show (89553093635929799262:ℝ)+1=89553093635929799263 by norm_num] using
    value_enclosure (a:=1000) (n:=1880215) (by norm_num) (by norm_num) row_1880215

theorem value_1880216 :
    (89553093635929592973:ℝ)/10^20 < value 1000 1880216 ∧
    value 1000 1880216 < 89553093635929592974/10^20 := by
  simpa only [Nat.cast_ofNat,show (89553093635929592973:ℝ)+1=89553093635929592974 by norm_num] using
    value_enclosure (a:=1000) (n:=1880216) (by norm_num) (by norm_num) row_1880216

end Lobe.Fixed.IntegerOpt
end
