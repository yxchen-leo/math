module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Geometry.RecordTriangles.SieveChain

/-! # Kernel check for the interval (96, 1260]

Regenerate with scripts/sieve_intervals.py. Each pair is a right endpoint
and the score threshold supplied by the previous endpoint.
-/

namespace LatticeTriangles.Sieve

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

private theorem from96 : Covers 96 132 :=
  chain_sound [
    (108, 15000),
    (120, 19912),
    (126, 23610),
    (132, 28160)] (by decide +kernel)

private theorem from132 : Covers 132 168 :=
  chain_sound [
    (144, 29176),
    (156, 36201),
    (162, 37618),
    (168, 41909)] (by decide +kernel)

private theorem from168 : Covers 168 210 :=
  chain_sound [
    (180, 51216),
    (192, 55544),
    (198, 60016),
    (210, 66192)] (by decide +kernel)

private theorem from210 : Covers 210 240 :=
  chain_sound [
    (216, 74330),
    (228, 82168),
    (234, 83708),
    (240, 85464)] (by decide +kernel)

private theorem from240 : Covers 240 312 :=
  chain_sound [
    (252, 95780),
    (276, 120492),
    (288, 121452),
    (312, 145565)] (by decide +kernel)

private theorem from312 : Covers 312 378 :=
  chain_sound [
    (324, 155524),
    (336, 179633),
    (360, 207428),
    (378, 229316)] (by decide +kernel)

private theorem from378 : Covers 378 456 :=
  chain_sound [
    (396, 258876),
    (420, 283396),
    (432, 318608),
    (456, 332980)] (by decide +kernel)

private theorem from456 : Covers 456 540 :=
  chain_sound [
    (462, 345596),
    (480, 379384),
    (504, 385220),
    (540, 497144)] (by decide +kernel)

private theorem from540 : Covers 540 630 :=
  chain_sound [
    (576, 511536),
    (588, 582969),
    (624, 614092),
    (630, 630752)] (by decide +kernel)

private theorem from630 : Covers 630 720 :=
  chain_sound [
    (648, 723552),
    (660, 741861),
    (672, 749828),
    (720, 834200)] (by decide +kernel)

private theorem from720 : Covers 720 840 :=
  chain_sound [
    (756, 930426),
    (792, 1107788),
    (828, 1169380),
    (840, 1181860)] (by decide +kernel)

private theorem from840 : Covers 840 924 :=
  chain_sound [
    (864, 1314546),
    (882, 1339748),
    (912, 1395177),
    (924, 1402100)] (by decide +kernel)

private theorem from924 : Covers 924 1116 :=
  chain_sound [
    (990, 1624556),
    (1008, 1703326),
    (1080, 2015740),
    (1116, 2086465)] (by decide +kernel)

private theorem from1116 : Covers 1116 1260 :=
  chain_sound [
    (1134, 2100499),
    (1176, 2320103),
    (1188, 2512310),
    (1260, 2585429)] (by decide +kernel)

public theorem block00 : Covers 96 1260 :=
  from96
    |>.trans from132
    |>.trans from168
    |>.trans from210
    |>.trans from240
    |>.trans from312
    |>.trans from378
    |>.trans from456
    |>.trans from540
    |>.trans from630
    |>.trans from720
    |>.trans from840
    |>.trans from924
    |>.trans from1116

end LatticeTriangles.Sieve
