module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Geometry.RecordTriangles.SieveChain

/-! # Kernel check for the interval (187488, 457380]

Regenerate with scripts/sieve_intervals.py. Each pair is a right endpoint
and the score threshold supplied by the previous endpoint.
-/

namespace LatticeTriangles.Sieve

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

private theorem from187488 : Covers 187488 199584 :=
  chain_sound [
    (190512, 73886002658),
    (191268, 75461058662),
    (194040, 80110565707),
    (199584, 83606745870)] (by decide +kernel)

private theorem from199584 : Covers 199584 220248 :=
  chain_sound [
    (208656, 89200084825),
    (210672, 92540208159),
    (216216, 100370295978),
    (220248, 102352109202)] (by decide +kernel)

private theorem from220248 : Covers 220248 232848 :=
  chain_sound [
    (221760, 103285691175),
    (229824, 110331692741),
    (231840, 113657320018),
    (232848, 114919228907)] (by decide +kernel)

private theorem from232848 : Covers 232848 243936 :=
  chain_sound [
    (238392, 121611783117),
    (241920, 122986440833),
    (243432, 123856344758),
    (243936, 125146806400)] (by decide +kernel)

private theorem from243936 : Covers 243936 263340 :=
  chain_sound [
    (249480, 129865492247),
    (255024, 140462812886),
    (260568, 145833715597),
    (263340, 146660324397)] (by decide +kernel)

private theorem from263340 : Covers 263340 278208 :=
  chain_sound [
    (266112, 154179382317),
    (271656, 158243018859),
    (274428, 159274961064),
    (278208, 160629870631)] (by decide +kernel)

private theorem from278208 : Covers 278208 285516 :=
  chain_sound [
    (280896, 165140391939),
    (282240, 166731102436),
    (284256, 167176380780),
    (285516, 168091733968)] (by decide +kernel)

private theorem from285516 : Covers 285516 291060 :=
  chain_sound [
    (286440, 168515664946),
    (287280, 170684901565),
    (288288, 181152857074),
    (291060, 181766669959)] (by decide +kernel)

private theorem from291060 : Covers 291060 316008 :=
  chain_sound [
    (299376, 186819358886),
    (304920, 199753612606),
    (310464, 204522941473),
    (316008, 213370612812)] (by decide +kernel)

private theorem from316008 : Covers 316008 343728 :=
  chain_sound [
    (327096, 228011289393),
    (330372, 230181683636),
    (332640, 230742687319),
    (343728, 253713552762)] (by decide +kernel)

private theorem from343728 : Covers 343728 362880 :=
  chain_sound [
    (347760, 262149812191),
    (349272, 263219670454),
    (354816, 271628807607),
    (362880, 274790673892)] (by decide +kernel)

private theorem from362880 : Covers 362880 382536 :=
  chain_sound [
    (365904, 280839913882),
    (368676, 297406580978),
    (374220, 298142088832),
    (382536, 306885431955)] (by decide +kernel)

private theorem from382536 : Covers 382536 421344 :=
  chain_sound [
    (388080, 331289275277),
    (399168, 340111716398),
    (417312, 358421764954),
    (421344, 373300516327)] (by decide +kernel)

private theorem from421344 : Covers 421344 457380 :=
  chain_sound [
    (432432, 404890985436),
    (440496, 416288847845),
    (443520, 420017756547),
    (457380, 442567443347)] (by decide +kernel)

public theorem block05 : Covers 187488 457380 :=
  from187488
    |>.trans from199584
    |>.trans from220248
    |>.trans from232848
    |>.trans from243936
    |>.trans from263340
    |>.trans from278208
    |>.trans from285516
    |>.trans from291060
    |>.trans from316008
    |>.trans from343728
    |>.trans from362880
    |>.trans from382536
    |>.trans from421344

end LatticeTriangles.Sieve
