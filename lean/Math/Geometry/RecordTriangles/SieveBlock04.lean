module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Geometry.RecordTriangles.SieveChain

/-! # Kernel check for the interval (70560, 187488]

Regenerate with scripts/sieve_intervals.py. Each pair is a right endpoint
and the score threshold supplied by the previous endpoint.
-/

namespace LatticeTriangles.Sieve

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

private theorem from70560 : Covers 70560 74844 :=
  chain_sound [
    (71820, 10363716434),
    (72072, 10760354194),
    (73920, 11073598981),
    (74844, 11297758052)] (by decide +kernel)

private theorem from74844 : Covers 74844 81144 :=
  chain_sound [
    (76608, 11873418078),
    (77616, 12298672275),
    (80640, 13159927452),
    (81144, 13395164815)] (by decide +kernel)

private theorem from81144 : Covers 81144 86184 :=
  chain_sound [
    (81648, 13542913814),
    (83160, 13617440281),
    (85932, 15449605438),
    (86184, 15583911919)] (by decide +kernel)

private theorem from86184 : Covers 86184 91476 :=
  chain_sound [
    (87780, 15655864161),
    (88704, 15789338246),
    (90720, 17124075559),
    (91476, 17413001781)] (by decide +kernel)

private theorem from91476 : Covers 91476 95634 :=
  chain_sound [
    (92736, 17678480943),
    (93744, 17871939588),
    (95256, 18311783011),
    (95634, 18552682587)] (by decide +kernel)

private theorem from95634 : Covers 95634 104328 :=
  chain_sound [
    (95760, 18678754916),
    (97020, 19595214549),
    (99792, 20206298879),
    (104328, 22106913314)] (by decide +kernel)

private theorem from104328 : Covers 104328 110880 :=
  chain_sound [
    (105336, 22752678023),
    (108108, 24676349646),
    (110124, 24740998820),
    (110880, 24974600041)] (by decide +kernel)

private theorem from110880 : Covers 110880 120960 :=
  chain_sound [
    (114912, 27443051686),
    (115920, 28282966267),
    (116424, 28474667294),
    (120960, 29898268857)] (by decide +kernel)

private theorem from120960 : Covers 120960 131670 :=
  chain_sound [
    (121968, 30901805544),
    (124740, 32189174530),
    (127512, 33950612600),
    (131670, 35858106059)] (by decide +kernel)

private theorem from131670 : Covers 131670 141120 :=
  chain_sound [
    (133056, 35945738349),
    (139104, 39454622523),
    (140448, 41097874918),
    (141120, 41492437258)] (by decide +kernel)

private theorem from141120 : Covers 141120 149688 :=
  chain_sound [
    (143640, 41671839541),
    (144144, 44525502605),
    (147840, 45049250605),
    (149688, 45337967516)] (by decide +kernel)

private theorem from149688 : Covers 149688 163548 :=
  chain_sound [
    (152460, 49115889176),
    (155232, 49437074048),
    (158004, 53098273030),
    (163548, 55132315361)] (by decide +kernel)

private theorem from163548 : Covers 163548 174636 :=
  chain_sound [
    (166320, 55659110812),
    (171864, 62871326531),
    (173880, 64461487986),
    (174636, 64705093893)] (by decide +kernel)

private theorem from174636 : Covers 174636 187488 :=
  chain_sound [
    (177408, 65679820080),
    (181440, 68621073946),
    (182952, 70009807296),
    (187488, 73129833433)] (by decide +kernel)

public theorem block04 : Covers 70560 187488 :=
  from70560
    |>.trans from74844
    |>.trans from81144
    |>.trans from86184
    |>.trans from91476
    |>.trans from95634
    |>.trans from104328
    |>.trans from110880
    |>.trans from120960
    |>.trans from131670
    |>.trans from141120
    |>.trans from149688
    |>.trans from163548
    |>.trans from174636

end LatticeTriangles.Sieve
