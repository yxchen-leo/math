module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Geometry.RecordTriangles.SieveChain

/-! # Kernel check for the interval (3609144, 5000000]

Regenerate with scripts/sieve_intervals.py. Each pair is a right endpoint
and the score threshold supplied by the previous endpoint.
-/

namespace LatticeTriangles.Sieve

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

private theorem from3609144 : Covers 3609144 3781008 :=
  chain_sound [
    (3634092, 29721564929053),
    (3659040, 30485550597645),
    (3686760, 30983471539983),
    (3781008, 31840795787379)] (by decide +kernel)

private theorem from3781008 : Covers 3781008 3952872 :=
  chain_sound [
    (3792096, 31991745044460),
    (3825360, 33946851737334),
    (3908520, 34793644249558),
    (3952872, 34988083132641)] (by decide +kernel)

private theorem from3952872 : Covers 3952872 4124736 :=
  chain_sound [
    (3991680, 35636939921118),
    (4074840, 37118755546650),
    (4108104, 37997308383410),
    (4124736, 38962940117322)] (by decide +kernel)

private theorem from4124736 : Covers 4124736 4346496 :=
  chain_sound [
    (4191264, 39216192169749),
    (4207896, 40212003668391),
    (4213440, 40429147730419),
    (4346496, 42012811812433)] (by decide +kernel)

private theorem from4346496 : Covers 4346496 4404960 :=
  chain_sound [
    (4357584, 42054284179796),
    (4379760, 42224819464153),
    (4390848, 43161842655865),
    (4404960, 43739493812220)] (by decide +kernel)

private theorem from4404960 : Covers 4404960 4590432 :=
  chain_sound [
    (4424112, 43752309072027),
    (4490640, 46276001244812),
    (4529448, 46508039534839),
    (4590432, 46791369904008)] (by decide +kernel)

private theorem from4590432 : Covers 4590432 4845456 :=
  chain_sound [
    (4634784, 49314541974827),
    (4656960, 49409211369103),
    (4740120, 50901683585021),
    (4845456, 53482059577544)] (by decide +kernel)

private theorem from4845456 : Covers 4845456 5000000 :=
  chain_sound [
    (4950792, 55486104071152),
    (4972968, 55794466264605),
    (5000000, 56601802276018)] (by decide +kernel)

public theorem block09 : Covers 3609144 5000000 :=
  from3609144
    |>.trans from3781008
    |>.trans from3952872
    |>.trans from4124736
    |>.trans from4346496
    |>.trans from4404960
    |>.trans from4590432
    |>.trans from4845456

end LatticeTriangles.Sieve
