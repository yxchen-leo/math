module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Geometry.RecordTriangles.SieveChain

/-! # Kernel check for the interval (975744, 1962576]

Regenerate with scripts/sieve_intervals.py. Each pair is a right endpoint
and the score threshold supplied by the previous endpoint.
-/

namespace LatticeTriangles.Sieve

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

private theorem from975744 : Covers 975744 1031184 :=
  chain_sound [
    (981288, 2091911867414),
    (997920, 2125902319226),
    (1020096, 2304794998176),
    (1031184, 2363119971560)] (by decide +kernel)

private theorem from1031184 : Covers 1031184 1097712 :=
  chain_sound [
    (1047816, 2421228895436),
    (1053360, 2452996555902),
    (1086624, 2593323913830),
    (1097712, 2612040771508)] (by decide +kernel)

private theorem from1097712 : Covers 1097712 1147608 :=
  chain_sound [
    (1106028, 2700589972624),
    (1122660, 2753551838843),
    (1142064, 2767028495950),
    (1147608, 2832906224094)] (by decide +kernel)

private theorem from1147608 : Covers 1147608 1197504 :=
  chain_sound [
    (1158696, 3008283335429),
    (1164240, 3014134965171),
    (1191960, 3142121825231),
    (1197504, 3177429514106)] (by decide +kernel)

private theorem from1197504 : Covers 1197504 1264032 :=
  chain_sound [
    (1211364, 3236674418103),
    (1219680, 3301705218362),
    (1241856, 3355155982450),
    (1264032, 3426688899889)] (by decide +kernel)

private theorem from1264032 : Covers 1264032 1313928 :=
  chain_sound [
    (1275120, 3739492814201),
    (1297296, 3767682861945),
    (1302840, 3780574481695),
    (1313928, 3788933677810)] (by decide +kernel)

private theorem from1313928 : Covers 1313928 1369368 :=
  chain_sound [
    (1321488, 3795882110998),
    (1330560, 3878986336360),
    (1358280, 4088398780079),
    (1369368, 4114853407055)] (by decide +kernel)

private theorem from1369368 : Covers 1369368 1422036 :=
  chain_sound [
    (1374912, 4219569800269),
    (1391040, 4247347743972),
    (1397088, 4266236440642),
    (1422036, 4454404282107)] (by decide +kernel)

private theorem from1422036 : Covers 1422036 1474704 :=
  chain_sound [
    (1430352, 4522149609991),
    (1460592, 4618589947931),
    (1463616, 4620544639693),
    (1474704, 4818540632774)] (by decide +kernel)

private theorem from1474704 : Covers 1474704 1580040 :=
  chain_sound [
    (1496880, 5011940852921),
    (1530144, 5160612775862),
    (1552320, 5432611399099),
    (1580040, 5512262435693)] (by decide +kernel)

private theorem from1580040 : Covers 1580040 1668744 :=
  chain_sound [
    (1629936, 5890823062588),
    (1646568, 5981027110242),
    (1657656, 5997372841601),
    (1668744, 6130082309515)] (by decide +kernel)

private theorem from1668744 : Covers 1668744 1774080 :=
  chain_sound [
    (1685376, 6140164120559),
    (1718640, 6521016605226),
    (1746360, 6772189655255),
    (1774080, 7017203769558)] (by decide +kernel)

private theorem from1774080 : Covers 1774080 1843380 :=
  chain_sound [
    (1785168, 7098573606284),
    (1823976, 7281041586525),
    (1829520, 7321686179775),
    (1843380, 7683035011354)] (by decide +kernel)

private theorem from1843380 : Covers 1843380 1962576 :=
  chain_sound [
    (1862784, 7701695361103),
    (1896048, 7900718740132),
    (1912680, 8418430947175),
    (1962576, 8558238209346)] (by decide +kernel)

public theorem block07 : Covers 975744 1962576 :=
  from975744
    |>.trans from1031184
    |>.trans from1097712
    |>.trans from1147608
    |>.trans from1197504
    |>.trans from1264032
    |>.trans from1313928
    |>.trans from1369368
    |>.trans from1422036
    |>.trans from1474704
    |>.trans from1580040
    |>.trans from1668744
    |>.trans from1774080
    |>.trans from1843380

end LatticeTriangles.Sieve
