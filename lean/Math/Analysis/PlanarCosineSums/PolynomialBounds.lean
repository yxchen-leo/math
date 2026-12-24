module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Analysis.PlanarCosineSums.FiniteMeans

-- Reorganized for Lean 4.35.0. See NOTICE for sources and credits.

@[expose] public section

-- 3. Exact polynomial positivity certificates used in the gradient argument.
noncomputable section
namespace HexWave
open Real Set Filter Finset
open scoped Topology

def q (t : ℝ) : ℝ :=
  (671655 + 29803 * t - 11489 * t ^ 2 + 5400 * t ^ 3 - 1818 * t ^ 4 + 267 * t ^ 5) / 1000000

def gp (t : ℝ) : ℝ :=
  (2163980 - 2622692 * t - 201219 * t ^ 2 + 120352 * t ^ 3 - 74595 * t ^ 4 + 26622 * t ^ 5 - 3738 * t ^ 6) / 2000000

def gpp (t : ℝ) : ℝ :=
  (-1311346 - 201219 * t + 180528 * t ^ 2 - 149190 * t ^ 3 + 66555 * t ^ 4 - 11214 * t ^ 5) / 1000000

def hp (t : ℝ) : ℝ :=
  (31358 - 113085 * t + 104787 * t ^ 2 - 5574 * t ^ 3 + 1205 * t ^ 4) / 100000

def hpInt (t : ℝ) : ℝ :=
  (62716 * t - 113085 * t ^ 2 + 69858 * t ^ 3 - 2787 * t ^ 4 + 482 * t ^ 5) / 200000

def tgt (t : ℝ) : ℝ :=
  (1605 - 4674 * t + 6 * t ^ 2 + 7000 * t ^ 3 - 3000 * t ^ 4) / 3000

def major (t : ℝ) : ℝ := (1+t)*(5/2-t)*q t

set_option maxHeartbeats 5500000 in
lemma q_pos (t : ℝ) (hl : (-1) ≤ t) (hu : t ≤ 5/2) :
    0 < q t := by
  have a : 0 ≤ t - (-1) := sub_nonneg.mpr hl
  have b : 0 ≤ 5/2 - t := sub_nonneg.mpr hu
  have e : q t = 311439/1000000 +
        (9966048 * (5/2 - t) ^ 5
        + 58520096 * (t - (-1)) * (5/2 - t) ^ 4
        + 118243240 * (t - (-1)) ^ 2 * (5/2 - t) ^ 3
        + 124318848 * (t - (-1)) ^ 3 * (5/2 - t) ^ 2
        + 63017414 * (t - (-1)) ^ 4 * (5/2 - t)
        + 12875227 * (t - (-1)) ^ 5) / 16807000000 := by
    unfold q
    ring
  rw [e]
  positivity

set_option maxHeartbeats 5500000 in
lemma d_pos0 (t : ℝ) (hl : (-1) ≤ t) (hu : t ≤ (-1/4)) :
    0 < (t+gp t)*(2*t+gp t)-(2+gpp t)*major t := by
  have a : 0 ≤ t - (-1) := sub_nonneg.mpr hl
  have b : 0 ≤ (-1/4) - t := sub_nonneg.mpr hu
  have e : (t+gp t)*(2*t+gp t)-(2+gpp t)*major t = 287922204362789/360448000000000000 +
        (13023064779759718912 * ((-1/4) - t) ^ 12
        + 98890526371652491264 * (t - (-1)) * ((-1/4) - t) ^ 11
        + 326538236538262234112 * (t - (-1)) ^ 2 * ((-1/4) - t) ^ 10
        + 608175193078562650112 * (t - (-1)) ^ 3 * ((-1/4) - t) ^ 9
        + 688833609419957472768 * (t - (-1)) ^ 4 * ((-1/4) - t) ^ 8
        + 470805218095562059776 * (t - (-1)) ^ 5 * ((-1/4) - t) ^ 7
        + 177826408674373527552 * (t - (-1)) ^ 6 * ((-1/4) - t) ^ 6
        + 38917868519309463552 * (t - (-1)) ^ 7 * ((-1/4) - t) ^ 5
        + 31558055675468891712 * (t - (-1)) ^ 8 * ((-1/4) - t) ^ 4
        + 36085557101160570784 * (t - (-1)) ^ 9 * ((-1/4) - t) ^ 3
        + 19802932613718164152 * (t - (-1)) ^ 10 * ((-1/4) - t) ^ 2
        + 5269455684386776616 * (t - (-1)) ^ 11 * ((-1/4) - t)
        + 561512121498704087 * (t - (-1)) ^ 12) / 1948617000000000000 := by
    unfold major q gp gpp
    ring
  rw [e]
  positivity

set_option maxHeartbeats 5500000 in
lemma d_pos1 (t : ℝ) (hl : (-1/4) ≤ t) (hu : t ≤ 1) :
    0 < (t+gp t)*(2*t+gp t)-(2+gpp t)*major t := by
  have a : 0 ≤ t - (-1/4) := sub_nonneg.mpr hl
  have b : 0 ≤ 1 - t := sub_nonneg.mpr hu
  have e : (t+gp t)*(2*t+gp t)-(2+gpp t)*major t = 4599828789397/2816000000000000 +
        (1530498153587938437 * (1 - t) ^ 12
        + 25709426711043623384 * (t - (-1/4)) * (1 - t) ^ 11
        + 172613483221160013032 * (t - (-1/4)) ^ 2 * (1 - t) ^ 10
        + 588497805844425855840 * (t - (-1/4)) ^ 3 * (1 - t) ^ 9
        + 1161673106730409775040 * (t - (-1/4)) ^ 4 * (1 - t) ^ 8
        + 1418556851907027554304 * (t - (-1/4)) ^ 5 * (1 - t) ^ 7
        + 1103347073895533907968 * (t - (-1/4)) ^ 6 * (1 - t) ^ 6
        + 557462432257192771584 * (t - (-1/4)) ^ 7 * (1 - t) ^ 5
        + 198943249275823472640 * (t - (-1/4)) ^ 8 * (1 - t) ^ 4
        + 66319963499222794240 * (t - (-1/4)) ^ 9 * (1 - t) ^ 3
        + 24000642902918561792 * (t - (-1/4)) ^ 10 * (1 - t) ^ 2
        + 6269941014216310784 * (t - (-1/4)) ^ 11 * (1 - t)
        + 709707203353444352 * (t - (-1/4)) ^ 12) / 2685546875000000000000 := by
    unfold major q gp gpp
    ring
  rw [e]
  positivity

set_option maxHeartbeats 5500000 in
lemma d_pos2 (t : ℝ) (hl : 1 ≤ t) (hu : t ≤ 5/2) :
    0 < (t+gp t)*(2*t+gp t)-(2+gpp t)*major t := by
  have a : 0 ≤ t - 1 := sub_nonneg.mpr hl
  have b : 0 ≤ 5/2 - t := sub_nonneg.mpr hu
  have e : (t+gp t)*(2*t+gp t)-(2+gpp t)*major t = 58570281650341/112640000000000000 +
        (1117187540819638 * (5/2 - t) ^ 12
        + 16697088516239496 * (t - 1) * (5/2 - t) ^ 11
        + 113224163271803628 * (t - 1) ^ 2 * (5/2 - t) ^ 10
        + 427990285111218280 * (t - 1) ^ 3 * (5/2 - t) ^ 9
        + 955944548899903530 * (t - 1) ^ 4 * (5/2 - t) ^ 8
        + 1261264685659322256 * (t - 1) ^ 5 * (5/2 - t) ^ 7
        + 917690229931509672 * (t - 1) ^ 6 * (5/2 - t) ^ 6
        + 297711396772572816 * (t - 1) ^ 7 * (5/2 - t) ^ 5
        + 57984578833837590 * (t - 1) ^ 8 * (5/2 - t) ^ 4
        + 123736619384557300 * (t - 1) ^ 9 * (5/2 - t) ^ 3
        + 112345077525280578 * (t - 1) ^ 10 * (5/2 - t) ^ 2
        + 31752122496485316 * (t - 1) ^ 11 * (5/2 - t)
        + 860998007758693 * (t - 1) ^ 12) / 29229255000000000000 := by
    unfold major q gp gpp
    ring
  rw [e]
  positivity

lemma d_pos (t : ℝ) (hl : -1 ≤ t) (hu : t ≤ 5/2) :
    0 < (t+gp t)*(2*t+gp t)-(2+gpp t)*major t := by
  by_cases c0 : t ≤ (-1/4)
  · exact d_pos0 t hl c0
  by_cases c1 : t ≤ 1
  · exact d_pos1 t (le_of_not_ge c0) c1
  exact d_pos2 t (le_of_not_ge c1) hu

set_option maxHeartbeats 5500000 in
lemma h_pos0 (t : ℝ) (hl : (-1) ≤ t) (hu : t ≤ 1/2) :
    0 < hp t := by
  have a : 0 ≤ t - (-1) := sub_nonneg.mpr hl
  have b : 0 ≤ 1/2 - t := sub_nonneg.mpr hu
  have e : hp t = 6253/3200000 +
        (8186035 * (1/2 - t) ^ 4
        + 16222492 * (t - (-1)) * (1/2 - t) ^ 3
        + 8820474 * (t - (-1)) ^ 2 * (1/2 - t) ^ 2
        + 595060 * (t - (-1)) ^ 3 * (1/2 - t)
        + 6253 * (t - (-1)) ^ 4) / 16200000 := by
    unfold hp
    ring
  rw [e]
  positivity

set_option maxHeartbeats 5500000 in
lemma h_pos1 (t : ℝ) (hl : 1/2 ≤ t) (hu : t ≤ 57/100) :
    0 < hp t := by
  have a : 0 ≤ t - 1/2 := sub_nonneg.mpr hl
  have b : 0 ≤ 57/100 - t := sub_nonneg.mpr hu
  have e : hp t = 3861631/100000000000 +
        (7739017380 * (57/100 - t) ^ 4
        + 14329669520 * (t - 1/2) * (57/100 - t) ^ 3
        + 6181787280 * (t - 1/2) ^ 2 * (57/100 - t) ^ 2
        + 308930480 * (t - 1/2) ^ 3 * (57/100 - t)
        + 718373981 * (t - 1/2) ^ 4) / 48020000 := by
    unfold hp
    ring
  rw [e]
  positivity

set_option maxHeartbeats 5500000 in
lemma h_pos2 (t : ℝ) (hl : 57/100 ≤ t) (hu : t ≤ 5/2) :
    0 < hp t := by
  have a : 0 ≤ t - 57/100 := sub_nonneg.mpr hl
  have b : 0 ≤ 5/2 - t := sub_nonneg.mpr hu
  have e : hp t = 795606601/4000000000000 +
        (795606601 * (5/2 - t) ^ 4
        + 144599892316 * (t - 57/100) * (5/2 - t) ^ 3
        + 14971704182394 * (t - 57/100) ^ 2 * (5/2 - t) ^ 2
        + 28699967573596 * (t - 57/100) ^ 3 * (5/2 - t)
        + 14540836893399 * (t - 57/100) ^ 4) / 55499520040000 := by
    unfold hp
    ring
  rw [e]
  positivity

lemma h_pos (t : ℝ) (hl : -1 ≤ t) (hu : t ≤ 5/2) :
    0 < hp t := by
  by_cases c0 : t ≤ 1/2
  · exact h_pos0 t hl c0
  by_cases c1 : t ≤ 57/100
  · exact h_pos1 t (le_of_not_ge c0) c1
  exact h_pos2 t (le_of_not_ge c1) hu

set_option maxHeartbeats 5500000 in
lemma gap_pos0 (t : ℝ) (hl : (-1) ≤ t) (hu : t ≤ 21/20) :
    0 < tgt t - major t*hp t + t*hpInt t := by
  have a : 0 ≤ t - (-1) := sub_nonneg.mpr hl
  have b : 0 ≤ 21/20 - t := sub_nonneg.mpr hu
  have e : tgt t - major t*hp t + t*hpInt t = 11578507010579/13200000000000000 +
        (733895608211671040000000 * (21/20 - t) ^ 11
        + 22505843715066173440000000 * (t - (-1)) * (21/20 - t) ^ 10
        + 6521015148358092800000000 * (t - (-1)) ^ 2 * (21/20 - t) ^ 9
        + 23785809680998407680000000 * (t - (-1)) ^ 3 * (21/20 - t) ^ 8
        + 329247844744550900608000000 * (t - (-1)) ^ 4 * (21/20 - t) ^ 7
        + 681974921774586528281600000 * (t - (-1)) ^ 5 * (21/20 - t) ^ 6
        + 613230961717094831207680000 * (t - (-1)) ^ 6 * (21/20 - t) ^ 5
        + 292616031213301150056944000 * (t - (-1)) ^ 7 * (21/20 - t) ^ 4
        + 93388975721841103458642400 * (t - (-1)) ^ 8 * (21/20 - t) ^ 3
        + 31615893962465579250313720 * (t - (-1)) ^ 9 * (21/20 - t) ^ 2
        + 9427804139861145126965954 * (t - (-1)) ^ 10 * (21/20 - t)
        + 1220593466226805000720525 * (t - (-1)) ^ 11) / 363217160932723971060000000000 := by
    unfold major tgt hp hpInt q
    ring
  rw [e]
  positivity

set_option maxHeartbeats 5500000 in
lemma gap_pos1 (t : ℝ) (hl : 21/20 ≤ t) (hu : t ≤ 5/2) :
    0 < tgt t - major t*hp t + t*hpInt t := by
  have a : 0 ≤ t - 21/20 := sub_nonneg.mpr hl
  have b : 0 ≤ 5/2 - t := sub_nonneg.mpr hu
  have e : tgt t - major t*hp t + t*hpInt t = 4215784118803/844800000000000000 +
        (1338482852556125480720525 * (5/2 - t) ^ 11
        + 17551677126175370203726624 * (t - 21/20) * (5/2 - t) ^ 10
        + 104136790686765959990890220 * (t - 21/20) ^ 2 * (5/2 - t) ^ 9
        + 357037956402629135614376000 * (t - 21/20) ^ 3 * (5/2 - t) ^ 8
        + 760651690604813303749156000 * (t - 21/20) ^ 4 * (5/2 - t) ^ 7
        + 1018138797480978621625760000 * (t - 21/20) ^ 5 * (5/2 - t) ^ 6
        + 823882407368173617626800000 * (t - 21/20) ^ 6 * (5/2 - t) ^ 5
        + 353949910187626606832000000 * (t - 21/20) ^ 7 * (5/2 - t) ^ 4
        + 48897707838273630820000000 * (t - 21/20) ^ 8 * (5/2 - t) ^ 3
        + 37098900245466400000000 * (t - 21/20) ^ 9 * (5/2 - t) ^ 2
        + 13880883036951056720000000 * (t - 21/20) ^ 10 * (5/2 - t)
        + 6098429474540991520000000 * (t - 21/20) ^ 11) / 8052336445365847140000000000 := by
    unfold major tgt hp hpInt q
    ring
  rw [e]
  positivity

lemma gap_pos (t : ℝ) (hl : -1 ≤ t) (hu : t ≤ 5/2) :
    0 < tgt t - major t*hp t + t*hpInt t := by
  by_cases c0 : t ≤ 21/20
  · exact gap_pos0 t hl c0
  exact gap_pos1 t (le_of_not_ge c0) hu

set_option maxHeartbeats 5500000 in
lemma bnd_pos0 (t : ℝ) (hl : (-1) ≤ t) (hu : t ≤ 1/2) :
    0 < 9/4 - 11/20*(1+t)-(5/2-t)*q t := by
  have a : 0 ≤ t - (-1) := sub_nonneg.mpr hl
  have b : 0 ≤ 1/2 - t := sub_nonneg.mpr hu
  have e : 9/4 - 11/20*(1+t)-(5/2-t)*q t = 31123/16000000 +
        (4350836 * (1/2 - t) ^ 6
        + 7031736 * (t - (-1)) * (1/2 - t) ^ 5
        + 1867380 * (t - (-1)) ^ 2 * (1/2 - t) ^ 4
        + 3656656 * (t - (-1)) ^ 3 * (1/2 - t) ^ 3
        + 13366818 * (t - (-1)) ^ 4 * (1/2 - t) ^ 2
        + 12192999 * (t - (-1)) ^ 5 * (1/2 - t)
        + 3491000 * (t - (-1)) ^ 6) / 729000000 := by
    unfold q
    ring
  rw [e]
  positivity

set_option maxHeartbeats 5500000 in
lemma bnd_pos1 (t : ℝ) (hl : 1/2 ≤ t) (hu : t ≤ 5/2) :
    0 < 9/4 - 11/20*(1+t)-(5/2-t)*q t := by
  have a : 0 ≤ t - 1/2 := sub_nonneg.mpr hl
  have b : 0 ≤ 5/2 - t := sub_nonneg.mpr hu
  have e : 9/4 - 11/20*(1+t)-(5/2-t)*q t = 903873/32000000 +
        (903873 * (5/2 - t) ^ 6
        + 11258572 * (t - 1/2) * (5/2 - t) ^ 5
        + 46971941 * (t - 1/2) ^ 2 * (5/2 - t) ^ 4
        + 90654320 * (t - 1/2) ^ 3 * (5/2 - t) ^ 3
        + 91581979 * (t - 1/2) ^ 4 * (5/2 - t) ^ 2
        + 46494212 * (t - 1/2) ^ 5 * (5/2 - t)
        + 9496127 * (t - 1/2) ^ 6) / 2048000000 := by
    unfold q
    ring
  rw [e]
  positivity

lemma bnd_pos (t : ℝ) (hl : -1 ≤ t) (hu : t ≤ 5/2) :
    0 < 9/4 - 11/20*(1+t)-(5/2-t)*q t := by
  by_cases c0 : t ≤ 1/2
  · exact bnd_pos0 t hl c0
  exact bnd_pos1 t (le_of_not_ge c0) hu

lemma gp_end : -(5/2:ℝ) < gp (5/2) ∧ gp (5/2) < 0 := by
  norm_num [gp]

lemma major_bnd {t : ℝ} (hl : -1 ≤ t) (hu : t ≤ 5/2) :
    major t ≤ 9/4 * (1+t) - 11/20 * (1+t)^2 := by
  unfold major
  nlinarith [mul_nonneg (show 0 ≤ 1+t by linarith) (bnd_pos t hl hu).le]

end HexWave
end
