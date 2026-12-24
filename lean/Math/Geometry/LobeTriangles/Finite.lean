module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Geometry.LobeTriangles.Cells

/-!
# Finite comparisons for the three outer roots

The lists are data for the checker. Each pair gives the inclusive right
endpoint and a trial abscissa in units of 10^(-16). Consecutive intervals
share no indices. The proof checks coverage and both endpoint tests.
Separate rows use an abscissa truncated after 30 decimal places.
-/

@[expose] public section
noncomputable section
namespace Lobe.Fixed.IntegerOpt
open Set Real MeasureTheory Lobe.Dual
open scoped Interval

def stepV (a : ℕ) := (1:V) / (V.num a)^2

lemma stepV_v (a : ℕ) : (stepV a).v = step a := by
  simp only [stepV,V.div_v,V.one_v,V.pow_v,V.num_v,step]

def trialX (t : ℕ) := grid (t*10^34)
def decV (p k : ℕ) := (V.num p).shrink (10^k)

lemma decV_v (p k : ℕ) : (decV p k).v = (p:ℝ)/10^k := by
  rw [decV,V.shrink_v,V.num_v,Nat.cast_pow,Nat.cast_ofNat]

def ordinate (b : V) (n : ℕ) (x : V) :=
  (1-x^2) * power (1-b*x^2) n

lemma ordinate_v (b : V) (n : ℕ) (x : V) :
    (ordinate b n x).v = cap n 1 b.v x.v := by
  simp only [ordinate,power_v,V.mul_v,V.sub_v,V.pow_v,V.one_v,cap,one_mul]

def checkCell (b c : V) (l u : ℕ) (x : V) : Bool :=
  let J := boundV l 43 0 1 b
  let K := J - ((V.num u - V.num l)*b)*boundV l 44 1 1 b
  V.lt 0 x && V.below x 1 &&
    V.lt 1 (3*x^2 + 2*(V.num l*b)*x^2*(1-x^2)) &&
    V.lt 0 K && V.lt x (c*J*(1-ordinate b l x)) && V.lt x (c*K*(1-ordinate b u x))

lemma checked {b c x : V} {l u : ℕ} (h : checkCell b c l u x) :
    Cell b.v c.v l u x.v := by
  simp only [checkCell,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h₀,h₁⟩,h₂⟩,h₃⟩,h₄⟩,h₅⟩ := h
  constructor
  · simpa only [V.zero_v,V.one_v,mem_Ioc] using And.intro (V.lt_of h₀) (V.le_of h₁)
  · simpa only [V.one_v,V.add_v,V.mul_v,V.sub_v,V.pow_v,V.num_v,V.v2,V.v3]
      using (V.lt_of h₂).le
  · simpa only [last,first,V.zero_v,V.sub_v,V.mul_v,V.num_v,boundV_v,V.one_v]
      using V.lt_of h₃
  · simpa only [first,V.sub_v,V.mul_v,boundV_v,V.one_v,ordinate_v] using V.lt_of h₄
  simpa only [last,first,V.sub_v,V.mul_v,V.num_v,boundV_v,V.one_v,ordinate_v] using V.lt_of h₅

def run (b c : V) (stop : ℕ) : ℕ → List (ℕ × ℕ) → Bool
  | start, [] => Nat.blt stop start
  | start, (u,x)::xs => checkCell b c start u (trialX x) && run b c stop (u+1) xs

lemma run_sound {a start stop : ℕ} {c : V} (ha : 1 < (a:ℝ)) (hc : 0 < c.v)
    {xs : List (ℕ × ℕ)} (h : run (stepV a) c stop start xs)
    {n : ℕ} (hn : n ∈ Icc start stop) : ∀ z ∈ tents a n, score a n z < c.v := by
  induction xs generalizing start with
  | nil =>
    rw [run,Nat.blt_eq] at h
    exact False.elim ((hn.1.trans hn.2).not_gt h)
  | cons head xs ih =>
    obtain ⟨u,x⟩ := head
    simp only [run,Bool.and_eq_true] at h
    rcases le_or_gt n u with hu|hu
    · have he := checked h.1
      rw [stepV_v] at he
      exact he.bound ha hc ⟨hn.1,hu⟩
    exact ih h.2 ⟨hu,hn.2⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1200000 in
lemma run10_0 : run (stepV 10) (decV 89538227583272901025 20) 187 1
    [(47,10000000000000000), (94,9888080177069618), (118,8483779626613352),
     (141,7853563757957003), (153,7496606958478068), (164,7276601352207090),
     (170,7141904404851788), (176,7046388096150758), (179,6970081628166296),
     (182,6925643282652632), (185,6882165240065290), (186,6853694864546140),
     (187,6839610183814523)] := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1200000 in
lemma run10_1 : run (stepV 10) (decV 89538227583272901025 20) 399 189
    [(189,6811735436719428), (190,6797942881745651), (192,6784245251672028),
     (195,6743710141209940), (202,6677943400589976), (215,6552663565747725),
     (228,6401000206069578), (241,6260442736713981), (268,6062757488829976),
     (294,5833761719912955), (347,5530045296875017), (399,5201060081240434)] := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1200000 in
lemma run100_0 : run (stepV 100) (decV 89552946621230877425 20) 18802 1
    [(4701,10000000000000000), (9401,9933228363034973), (11752,8498258353548612),
     (14102,7874715394982108), (15277,7501549096263364), (16452,7285031343669777),
     (17040,7136342723633355), (17627,7042792505069293), (17921,6975504822342797),
     (18068,6942535531537202), (18215,6920901080622278), (18362,6899497208032544),
     (18436,6883628854495216), (18509,6873024103011299), (18583,6862617461973387),
     (18656,6852123286377553), (18693,6844359135846379), (18729,6839293455754913),
     (18748,6835362358110017), (18766,6832839310563537), (18775,6830879145701855),
     (18784,6829620056967571), (18789,6828641315418359), (18793,6828082250297403),
     (18796,6827523341995276), (18798,6827243946626125), (18800,6826964590431512),
     (18801,6826685273401388), (18802,6826545629569871)] := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1200000 in
lemma run100_1 : run (stepV 100) (decV 89552946621230877425 20) 39999 18804
    [(18805,6826266371267648), (18806,6825987152104809), (18809,6825707972071320),
     (18814,6825149729352265), (18824,6824173180876142), (18845,6821942866337335),
     (18886,6817628727393112), (18928,6811937252944120), (18969,6806123793287142),
     (19052,6797572961153600), (19135,6786183176555783), (19301,6769287940372668),
     (19466,6746893230803239), (19797,6713901433785065), (20128,6670710631895703),
     (20791,6607592026702078), (21453,6526566384349691), (22778,6410933314243693),
     (24102,6267003730425188), (26752,6069699730797361), (29401,5835552987245958),
     (34700,5533179368070378), (39999,5197793847793778)] := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1200000 in
lemma run1000_0 : run (stepV 1000) (decV 89553093635929799262 20) 1880214 1
    [(470054,10000000000000000), (940107,9933519757736309), (1175134,8498575223732988),
     (1410161,7874879904729191), (1527675,7501738508226099), (1645188,7285173776235902),
     (1703945,7136415757357002), (1762701,7042929179737361), (1792080,6975533692392577),
     (1806769,6942661090068360), (1821458,6921041069182954), (1836147,6899651321400562),
     (1843492,6883757085592260), (1850836,6873231546297453), (1858181,6862759683816893),
     (1861853,6854942701105815), (1865525,6849748325038351), (1869198,6844566021345607),
     (1871034,6840689161885912), (1872870,6838108768656805), (1874706,6835531709997724),
     (1875624,6833601099575734), (1876542,6832315063916138), (1877460,6831029857477631),
     (1877919,6830065796797276), (1878378,6829423814817962), (1878837,6828782039594353),
     (1879067,6828301193196933), (1879296,6827979761775673), (1879526,6827659779390323),
     (1879641,6827418080043281), (1879755,6827258825978393), (1879870,6827098187844524),
     (1879928,6826978066921436), (1879985,6826897059225147), (1880043,6826817451422260),
     (1880100,6826736450256290), (1880129,6826676399793529), (1880157,6826637298139644),
     (1880172,6826606575949966), (1880186,6826587025712292), (1880193,6826571664945850),
     (1880200,6826561889974324), (1880204,6826554907881170), (1880207,6826549322224264),
     (1880209,6826546529401684), (1880211,6826543736583019), (1880213,6826540943768269),
     (1880214,6826538150957434)] := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1200000 in
lemma run1000_1 : run (stepV 1000) (decV 89553093635929799262 20) 3999999 1880216
    [(1880216,6826535358150515), (1880217,6826533961748523), (1880218,6826532565347510),
     (1880220,6826531168947476), (1880224,6826526979753246), (1880232,6826518601391213),
     (1880248,6826501844772852), (1880280,6826468331958942), (1880313,6826422252760288),
     (1880345,6826377570918802), (1880410,6826309153791098), (1880474,6826219796183180),
     (1880604,6826084371199073), (1880733,6825902888233245), (1880992,6825632090549365),
     (1881251,6825270619051547), (1881769,6824729232329987), (1882286,6824006682428828),
     (1883321,6822924742679599), (1884356,6821482605753496), (1886426,6819322052410283),
     (1888496,6816444030691192), (1892636,6812134785736804), (1896776,6806403605256769),
     (1905057,6797836309035214), (1913337,6786472227206721), (1929898,6769545805328191),
     (1946459,6747200209250886), (1979581,6714148777396848), (2012702,6670923631720043),
     (2078945,6607819955156623), (2145188,6526732463192719), (2277675,6411127912256519),
     (2410161,6267092595859147), (2675134,6069749591566056), (2940107,5835617383278699),
     (3470053,5533190499393912), (3999999,5197774989541165)] := by
  decide +kernel

def bet (b : V) (n : ℕ) (t : V) := V.num n * b / (1-b*t^2)
def sl (b : V) (n : ℕ) (t : V) :=
  2*t*power (1-b*t^2) n * (1+bet b n t*(1-t^2))

lemma bet_v (b : V) (n : ℕ) (t : V) : (bet b n t).v = β b.v n t.v := by
  simp only [bet,β,V.mul_v,V.num_v,V.div_v,V.sub_v,V.pow_v,V.one_v]

lemma sl_v (b : V) (n : ℕ) (t : V) : (sl b n t).v = touchSlope b.v n t.v := by
  simp only [sl,touchSlope,power_v,bet_v,V.mul_v,V.sub_v,V.pow_v,V.one_v,V.v2,V.add_v]

def third : V := 3 / 8
lemma third_v : third.v = 3/8 := by
  rw [third,V.div_v,V.v3,show (8 : V).v = 8 by change ((8:ℕ):ℝ) = _; norm_num]

def checkUnder (b : V) (n : ℕ) (t : V) :=
  V.lt 0 t && V.lt t 1 &&
  V.lt 1 (bet b n t * (third^2+2*t*third+2*t^2-1)) &&
  V.lt 1 (sl b n t) && V.lt ((1+V.num n*b)*third) (sl b n t) &&
  V.lt 1 (ordinate b n t + sl b n t*t)

lemma under_checked {b t : V} {n : ℕ} (h : checkUnder b n t) :
    Under b.v n t.v := by
  simp only [checkUnder,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h₀,h₁⟩,h₂⟩,h₃⟩,h₄⟩,h₅⟩ := h
  refine ⟨⟨?_,?_⟩,sub_nonneg.mpr ?_,?_,?_,?_⟩
  · simpa only [V.zero_v] using (V.lt_of h₀).le
  · simpa only [V.one_v] using (V.lt_of h₁).le
  · simpa only [V.one_v,V.mul_v,V.sub_v,V.add_v,V.pow_v,V.v2,bet_v,third_v]
      using (V.lt_of h₂).le
  · simpa only [V.one_v,sl_v] using (V.lt_of h₃).le
  · simpa only [V.one_v,V.mul_v,V.add_v,V.num_v,third_v,sl_v] using (V.lt_of h₄).le
  simpa only [V.one_v,V.mul_v,V.add_v,sl_v,ordinate_v,cap,one_mul] using (V.lt_of h₅).le

def verifyRow (a n k p : ℕ) : Bool :=
  let b := stepV a
  let t := decV k 30
  checkUnder b n t &&
    V.lt (decV p 20*boundV n 44 0 1 b*sl b n t) 1 &&
    checkCell b (decV (p+1) 20) n n t

set_option maxRecDepth 12000 in
lemma row_187 : verifyRow 10 187 683961018381452329584516344391 89538102306831462589 := by decide +kernel
set_option maxRecDepth 12000 in
lemma row_188 : verifyRow 10 188 682562412652247523439413748882 89538227583272901025 := by decide +kernel
set_option maxRecDepth 12000 in
lemma row_189 : verifyRow 10 189 681173543671942820625540659525 89538220065943654665 := by decide +kernel

set_option maxRecDepth 12000 in
lemma row_18799 : verifyRow 100 18799 682696459043151269410049521354 89552946537760645024 := by decide +kernel
set_option maxRecDepth 12000 in
lemma row_18800 : verifyRow 100 18800 682682492702151753074662082715 89552946578697193316 := by decide +kernel
set_option maxRecDepth 12000 in
lemma row_18801 : verifyRow 100 18801 682668527340138888226788939862 89552946606251773468 := by decide +kernel

set_option maxRecDepth 12000 in
lemma row_18802 : verifyRow 100 18802 682654562956987126972842692847 89552946620428347761 := by decide +kernel
set_option maxRecDepth 12000 in
lemma row_18803 : verifyRow 100 18803 682640599552570944992597328434 89552946621230877425 := by decide +kernel
set_option maxRecDepth 12000 in
lemma row_18804 : verifyRow 100 18804 682626637126764841533418308519 89552946608663322644 := by decide +kernel

set_option maxRecDepth 12000 in
lemma row_1880000 : verifyRow 1000 1880000 682683700392125699911224952732 89553093604912019237 := by decide +kernel
set_option maxRecDepth 12000 in
lemma row_1880001 : verifyRow 1000 1880001 682683560730782207018859208272 89553093605199455666 := by decide +kernel
set_option maxRecDepth 12000 in
lemma row_1880002 : verifyRow 1000 1880002 682683421069536618013594987489 89553093605485553798 := by decide +kernel

set_option maxRecDepth 12000 in
lemma row_1880214 : verifyRow 1000 1880214 682653815095743492094366113993 89553093635928668103 := by decide +kernel
set_option maxRecDepth 12000 in
lemma row_1880215 : verifyRow 1000 1880215 682653675455348569537320336071 89553093635929799262 := by decide +kernel
set_option maxRecDepth 12000 in
lemma row_1880216 : verifyRow 1000 1880216 682653535815051524000597981715 89553093635929592973 := by decide +kernel

def Seen (A : ℝ) (n p : ℕ) : Prop :=
  (∃ z ∈ tents A n, 0 < z.1 ∧ 0 < z.2 ∧ (decV p 20).v < score A n z) ∧
    ∀ z ∈ tents A n, score A n z < (decV (p+1) 20).v

theorem seen {a n k p : ℕ} (ha : 1 < (a:ℝ)) (h : verifyRow a n k p) :
    Seen a n p := by
  simp only [verifyRow,Bool.and_eq_true] at h
  obtain ⟨⟨hu,hc⟩,he⟩ := h
  have h₁ := under_checked hu
  have h₂ := checked he
  rw [stepV_v] at h₁ h₂
  constructor
  · apply above ha h₁
    have hp : 0 ≤ (decV p 20).v := by rw [decV_v]; positivity
    have ht : 0 ≤ touchSlope (step a) n (decV k 30).v := zero_le_one.trans h₁.2.2.1
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (ceil_den ha n) hp) ht)
    simpa only [V.mul_v,boundV_v,sl_v,V.one_v,stepV_v] using V.lt_of hc
  exact h₂.bound ha (by rw [decV_v]; positivity) ⟨le_rfl,le_rfl⟩

end Lobe.Fixed.IntegerOpt
end
