module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Geometry.RecordTriangles.SieveChain

/-! # Kernel check for the interval (6468, 23940]

Regenerate with scripts/sieve_intervals.py. Each pair is a right endpoint
and the score threshold supplied by the previous endpoint.
-/

namespace LatticeTriangles.Sieve

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

private theorem from6468 : Covers 6468 6930 :=
  chain_sound [
    (6552, 80088160),
    (6720, 83665828),
    (6804, 85245886),
    (6930, 89690321)] (by decide +kernel)

private theorem from6930 : Covers 6930 7812 :=
  chain_sound [
    (7056, 94172973),
    (7392, 99473317),
    (7560, 108757077),
    (7812, 116631298)] (by decide +kernel)

private theorem from7812 : Covers 7812 8820 :=
  chain_sound [
    (7920, 117636073),
    (8064, 121205382),
    (8316, 129353407),
    (8820, 144502607)] (by decide +kernel)

private theorem from8820 : Covers 8820 9576 :=
  chain_sound [
    (9072, 152371367),
    (9240, 166952049),
    (9504, 171095578),
    (9576, 174825959)] (by decide +kernel)

private theorem from9576 : Covers 9576 11088 :=
  chain_sound [
    (9828, 186213802),
    (10080, 186621158),
    (10584, 207046046),
    (11088, 225734936)] (by decide +kernel)

private theorem from11088 : Covers 11088 12474 :=
  chain_sound [
    (11592, 263284057),
    (11880, 270810110),
    (12096, 274905773),
    (12474, 298099852)] (by decide +kernel)

private theorem from12474 : Covers 12474 13440 :=
  chain_sound [
    (12768, 306032071),
    (12936, 313391133),
    (13104, 331171297),
    (13440, 340137082)] (by decide +kernel)

private theorem from13440 : Covers 13440 14784 :=
  chain_sound [
    (13608, 341997193),
    (13860, 370892090),
    (14364, 403626193),
    (14784, 416209639)] (by decide +kernel)

private theorem from14784 : Covers 14784 15840 :=
  chain_sound [
    (15048, 437036125),
    (15120, 439611942),
    (15624, 474461317),
    (15840, 486722326)] (by decide +kernel)

private theorem from15840 : Covers 15840 17388 :=
  chain_sound [
    (15876, 488397359),
    (16128, 495918573),
    (16632, 518210289),
    (17388, 597752743)] (by decide +kernel)

private theorem from17388 : Covers 17388 18480 :=
  chain_sound [
    (17556, 605189741),
    (17640, 611062544),
    (18144, 630498708),
    (18480, 673828358)] (by decide +kernel)

private theorem from18480 : Covers 18480 20160 :=
  chain_sound [
    (19008, 695958232),
    (19152, 702783467),
    (19404, 758035215),
    (20160, 781758699)] (by decide +kernel)

private theorem from20160 : Covers 20160 22176 :=
  chain_sound [
    (20790, 832337195),
    (21168, 870063465),
    (21672, 918781560),
    (22176, 928396043)] (by decide +kernel)

private theorem from22176 : Covers 22176 23940 :=
  chain_sound [
    (23184, 1061824271),
    (23688, 1101640644),
    (23760, 1107485280),
    (23940, 1119056444)] (by decide +kernel)

public theorem block02 : Covers 6468 23940 :=
  from6468
    |>.trans from6930
    |>.trans from7812
    |>.trans from8820
    |>.trans from9576
    |>.trans from11088
    |>.trans from12474
    |>.trans from13440
    |>.trans from14784
    |>.trans from15840
    |>.trans from17388
    |>.trans from18480
    |>.trans from20160
    |>.trans from22176

end LatticeTriangles.Sieve
