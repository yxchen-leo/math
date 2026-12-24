module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Geometry.RecordTriangles.SieveChain

/-! # Kernel check for the interval (457380, 975744]

Regenerate with scripts/sieve_intervals.py. Each pair is a right endpoint
and the score threshold supplied by the previous endpoint.
-/

namespace LatticeTriangles.Sieve

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

private theorem from457380 : Covers 457380 486864 :=
  chain_sound [
    (463680, 456937162494),
    (465696, 461847524177),
    (474012, 490573143253),
    (486864, 500805326762)] (by decide +kernel)

private theorem from486864 : Covers 486864 510048 :=
  chain_sound [
    (487872, 508904390484),
    (497952, 521774461478),
    (498960, 523571365230),
    (510048, 571348863474)] (by decide +kernel)

private theorem from510048 : Covers 510048 543312 :=
  chain_sound [
    (515592, 588253291214),
    (521136, 595502584149),
    (526680, 596373567228),
    (543312, 637707720587)] (by decide +kernel)

private theorem from543312 : Covers 543312 568512 :=
  chain_sound [
    (548856, 647669036387),
    (561792, 664230987914),
    (562464, 668556742863),
    (568512, 671001324896)] (by decide +kernel)

private theorem from568512 : Covers 568512 582120 :=
  chain_sound [
    (571032, 675296097651),
    (573804, 696806276200),
    (574560, 727603485917),
    (582120, 730881271604)] (by decide +kernel)

private theorem from582120 : Covers 582120 632016 :=
  chain_sound [
    (598752, 772676395006),
    (609840, 805731235091),
    (620928, 831819897732),
    (632016, 855557788943)] (by decide +kernel)

private theorem from632016 : Covers 632016 665280 :=
  chain_sound [
    (648648, 927197298924),
    (654192, 929796301074),
    (660744, 935941907183),
    (665280, 954076754330)] (by decide +kernel)

private theorem from665280 : Covers 665280 698544 :=
  chain_sound [
    (684684, 1019588792902),
    (687456, 1020531832266),
    (695520, 1057364024625),
    (698544, 1061906723935)] (by decide +kernel)

private theorem from698544 : Covers 698544 737352 :=
  chain_sound [
    (715176, 1104503011224),
    (730296, 1136013076794),
    (731808, 1136514354965),
    (737352, 1199567861932)] (by decide +kernel)

private theorem from737352 : Covers 737352 790020 :=
  chain_sound [
    (748440, 1232755549014),
    (765072, 1269155009803),
    (776160, 1347064201206),
    (790020, 1372054177461)] (by decide +kernel)

private theorem from790020 : Covers 790020 834372 :=
  chain_sound [
    (798336, 1424643609555),
    (814968, 1437113318770),
    (828828, 1471157020225),
    (834372, 1482657306545)] (by decide +kernel)

private theorem from834372 : Covers 834372 864864 :=
  chain_sound [
    (834624, 1485212503878),
    (842688, 1499624720206),
    (859320, 1626605991098),
    (864864, 1665560478671)] (by decide +kernel)

private theorem from864864 : Covers 864864 898128 :=
  chain_sound [
    (873180, 1679212012401),
    (887040, 1697116484460),
    (892584, 1773062468282),
    (898128, 1790946428901)] (by decide +kernel)

private theorem from898128 : Covers 898128 975744 :=
  chain_sound [
    (914760, 1800715984115),
    (931392, 1889599590222),
    (948024, 1970790302298),
    (975744, 2070684753207)] (by decide +kernel)

public theorem block06 : Covers 457380 975744 :=
  from457380
    |>.trans from486864
    |>.trans from510048
    |>.trans from543312
    |>.trans from568512
    |>.trans from582120
    |>.trans from632016
    |>.trans from665280
    |>.trans from698544
    |>.trans from737352
    |>.trans from790020
    |>.trans from834372
    |>.trans from864864
    |>.trans from898128

end LatticeTriangles.Sieve
