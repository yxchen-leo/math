module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Geometry.RecordTriangles.SieveChain

/-! # Kernel check for the interval (23940, 70560]

Regenerate with scripts/sieve_intervals.py. Each pair is a right endpoint
and the score threshold supplied by the previous endpoint.
-/

namespace LatticeTriangles.Sieve

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

private theorem from23940 : Covers 23940 25872 :=
  chain_sound [
    (24192, 1163013218),
    (24696, 1195576512),
    (24948, 1202432716),
    (25872, 1313193225)] (by decide +kernel)

private theorem from25872 : Covers 25872 27216 :=
  chain_sound [
    (26208, 1347591662),
    (26334, 1372443905),
    (26460, 1390363549),
    (27216, 1409840688)] (by decide +kernel)

private theorem from27216 : Covers 27216 30096 :=
  chain_sound [
    (27720, 1509147499),
    (28728, 1670466438),
    (29568, 1721765668),
    (30096, 1753672076)] (by decide +kernel)

private theorem from30096 : Covers 30096 32256 :=
  chain_sound [
    (30240, 1788600637),
    (31248, 1914755608),
    (31752, 1980739778),
    (32256, 2052021677)] (by decide +kernel)

private theorem from32256 : Covers 32256 35280 :=
  chain_sound [
    (33264, 2076117576),
    (34776, 2432042135),
    (35112, 2503118498),
    (35280, 2527344294)] (by decide +kernel)

private theorem from35280 : Covers 35280 38016 :=
  chain_sound [
    (36036, 2567320584),
    (36288, 2675975296),
    (36960, 2708426951),
    (38016, 2808927048)] (by decide +kernel)

private theorem from38016 : Covers 38016 41580 :=
  chain_sound [
    (38304, 2819298862),
    (38808, 3059652949),
    (40320, 3234605847),
    (41580, 3340764857)] (by decide +kernel)

private theorem from41580 : Covers 41580 46368 :=
  chain_sound [
    (43092, 3733179752),
    (44352, 3784252596),
    (45360, 4268510776),
    (46368, 4313056229)] (by decide +kernel)

private theorem from46368 : Covers 46368 47880 :=
  chain_sound [
    (46872, 4446484508),
    (47376, 4500962266),
    (47520, 4507824144),
    (47880, 4517582976)] (by decide +kernel)

private theorem from47880 : Covers 47880 52164 :=
  chain_sound [
    (49392, 4814178941),
    (49896, 4895047305),
    (51744, 5434072817),
    (52164, 5438706483)] (by decide +kernel)

private theorem from52164 : Covers 52164 55440 :=
  chain_sound [
    (52416, 5500540537),
    (52668, 5518600035),
    (54432, 5965502571),
    (55440, 6091474466)] (by decide +kernel)

private theorem from55440 : Covers 55440 60984 :=
  chain_sound [
    (57456, 6799126277),
    (58212, 7007904316),
    (60480, 7227224598),
    (60984, 7700167425)] (by decide +kernel)

private theorem from60984 : Covers 60984 63756 :=
  chain_sound [
    (62370, 7912909092),
    (62496, 7913580969),
    (63504, 7994950547),
    (63756, 8350087760)] (by decide +kernel)

private theorem from63756 : Covers 63756 70560 :=
  chain_sound [
    (66528, 8669236918),
    (69552, 9815836493),
    (70224, 10184323596),
    (70560, 10282798976)] (by decide +kernel)

public theorem block03 : Covers 23940 70560 :=
  from23940
    |>.trans from25872
    |>.trans from27216
    |>.trans from30096
    |>.trans from32256
    |>.trans from35280
    |>.trans from38016
    |>.trans from41580
    |>.trans from46368
    |>.trans from47880
    |>.trans from52164
    |>.trans from55440
    |>.trans from60984
    |>.trans from63756

end LatticeTriangles.Sieve
