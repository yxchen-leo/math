module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Geometry.RecordTriangles.SieveChain

/-! # Kernel check for the interval (1260, 6468]

Regenerate with scripts/sieve_intervals.py. Each pair is a right endpoint
and the score threshold supplied by the previous endpoint.
-/

namespace LatticeTriangles.Sieve

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

private theorem from1260 : Covers 1260 1440 :=
  chain_sound [
    (1344, 3068980),
    (1368, 3317157),
    (1386, 3334242),
    (1440, 3663784)] (by decide +kernel)

private theorem from1440 : Covers 1440 1656 :=
  chain_sound [
    (1512, 3711851),
    (1584, 4543517),
    (1638, 4714272),
    (1656, 4736356)] (by decide +kernel)

private theorem from1656 : Covers 1656 1848 :=
  chain_sound [
    (1680, 4847525),
    (1728, 5295587),
    (1764, 5336400),
    (1848, 5938224)] (by decide +kernel)

private theorem from1848 : Covers 1848 2160 :=
  chain_sound [
    (1932, 6668456),
    (1980, 6741498),
    (2016, 7247330),
    (2160, 8073775)] (by decide +kernel)

private theorem from2160 : Covers 2160 2352 :=
  chain_sound [
    (2184, 8468527),
    (2232, 8573744),
    (2268, 8676701),
    (2352, 9939391)] (by decide +kernel)

private theorem from2352 : Covers 2352 2520 :=
  chain_sound [
    (2376, 10196781),
    (2484, 10675293),
    (2508, 10791717),
    (2520, 10897730)] (by decide +kernel)

private theorem from2520 : Covers 2520 2772 :=
  chain_sound [
    (2646, 12671189),
    (2688, 12751176),
    (2736, 13277385),
    (2772, 13536297)] (by decide +kernel)

private theorem from2772 : Covers 2772 3276 :=
  chain_sound [
    (3024, 15693626),
    (3168, 18442683),
    (3192, 18920632),
    (3276, 19090586)] (by decide +kernel)

private theorem from3276 : Covers 3276 3696 :=
  chain_sound [
    (3360, 20217927),
    (3456, 21245021),
    (3528, 21295077),
    (3696, 24458902)] (by decide +kernel)

private theorem from3696 : Covers 3696 4158 :=
  chain_sound [
    (3780, 26999157),
    (3960, 28269212),
    (4032, 29837944),
    (4158, 32301794)] (by decide +kernel)

private theorem from4158 : Covers 4158 4536 :=
  chain_sound [
    (4320, 33678349),
    (4368, 34103228),
    (4410, 34811522),
    (4536, 35543359)] (by decide +kernel)

private theorem from4536 : Covers 4536 5040 :=
  chain_sound [
    (4620, 41059101),
    (4752, 41409277),
    (4788, 43347794),
    (5040, 45068593)] (by decide +kernel)

private theorem from5040 : Covers 5040 5940 :=
  chain_sound [
    (5292, 51446904),
    (5544, 54632540),
    (5796, 64818785),
    (5940, 65544056)] (by decide +kernel)

private theorem from5940 : Covers 5940 6468 :=
  chain_sound [
    (6048, 66535127),
    (6336, 74286509),
    (6384, 76030221),
    (6468, 77654672)] (by decide +kernel)

public theorem block01 : Covers 1260 6468 :=
  from1260
    |>.trans from1440
    |>.trans from1656
    |>.trans from1848
    |>.trans from2160
    |>.trans from2352
    |>.trans from2520
    |>.trans from2772
    |>.trans from3276
    |>.trans from3696
    |>.trans from4158
    |>.trans from4536
    |>.trans from5040
    |>.trans from5940

end LatticeTriangles.Sieve
