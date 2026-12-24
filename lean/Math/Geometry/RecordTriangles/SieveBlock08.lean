module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Geometry.RecordTriangles.SieveChain

/-! # Kernel check for the interval (1962576, 3609144]

Regenerate with scripts/sieve_intervals.py. Each pair is a right endpoint
and the score threshold supplied by the previous endpoint.
-/

namespace LatticeTriangles.Sieve

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

private theorem from1962576 : Covers 1962576 2062368 :=
  chain_sound [
    (1982232, 8642589159056),
    (1995840, 8661975147369),
    (2040192, 9259127361799),
    (2062368, 9473309104878)] (by decide +kernel)

private theorem from2062368 : Covers 2062368 2189880 :=
  chain_sound [
    (2095632, 9764083801343),
    (2106720, 9972378905029),
    (2173248, 10459385892909),
    (2189880, 10491549809213)] (by decide +kernel)

private theorem from2189880 : Covers 2189880 2289672 :=
  chain_sound [
    (2195424, 10617306362320),
    (2212056, 10890430174874),
    (2245320, 11383651433926),
    (2289672, 11440210409026)] (by decide +kernel)

private theorem from2289672 : Covers 2289672 2370060 :=
  chain_sound [
    (2295216, 11489625391252),
    (2317392, 12229754406802),
    (2328480, 12253401649124),
    (2370060, 12672541027038)] (by decide +kernel)

private theorem from2370060 : Covers 2370060 2483712 :=
  chain_sound [
    (2395008, 12936620400572),
    (2406096, 12974919291785),
    (2422728, 13086061074679),
    (2483712, 13649515140357)] (by decide +kernel)

private theorem from2483712 : Covers 2483712 2577960 :=
  chain_sound [
    (2511432, 13716337172032),
    (2528064, 13788025380936),
    (2550240, 15020311982596),
    (2577960, 15195103038027)] (by decide +kernel)

private theorem from2577960 : Covers 2577960 2661120 :=
  chain_sound [
    (2605680, 15382374965360),
    (2627856, 15404392758480),
    (2642976, 15430968069076),
    (2661120, 15642237005447)] (by decide +kernel)

private theorem from2661120 : Covers 2661120 2744280 :=
  chain_sound [
    (2677752, 16375035072412),
    (2716560, 16537303898049),
    (2738736, 16729332270523),
    (2744280, 17154605681381)] (by decide +kernel)

private theorem from2744280 : Covers 2744280 2896740 :=
  chain_sound [
    (2794176, 17157118222827),
    (2844072, 17891440500472),
    (2869020, 18694685177919),
    (2896740, 18793801011089)] (by decide +kernel)

private theorem from2896740 : Covers 2896740 3060288 :=
  chain_sound [
    (2927232, 18830301411191),
    (2949408, 19315584156119),
    (2993760, 20210685718335),
    (3060288, 20812120557904)] (by decide +kernel)

private theorem from3060288 : Covers 3060288 3160080 :=
  chain_sound [
    (3093552, 21820286813175),
    (3104640, 21980002494279),
    (3126816, 22098725795885),
    (3160080, 22208047330939)] (by decide +kernel)

private theorem from3160080 : Covers 3160080 3315312 :=
  chain_sound [
    (3259872, 23950263920360),
    (3265416, 24117996091061),
    (3303720, 24531568281445),
    (3315312, 24643317135089)] (by decide +kernel)

private theorem from3315312 : Covers 3315312 3437280 :=
  chain_sound [
    (3318084, 24920917124953),
    (3370752, 24996519347182),
    (3426192, 26114449221203),
    (3437280, 26156108176165)] (by decide +kernel)

private theorem from3437280 : Covers 3437280 3609144 :=
  chain_sound [
    (3476088, 27310588237098),
    (3492720, 27830389163557),
    (3570336, 28528836919938),
    (3609144, 29360124471164)] (by decide +kernel)

public theorem block08 : Covers 1962576 3609144 :=
  from1962576
    |>.trans from2062368
    |>.trans from2189880
    |>.trans from2289672
    |>.trans from2370060
    |>.trans from2483712
    |>.trans from2577960
    |>.trans from2661120
    |>.trans from2744280
    |>.trans from2896740
    |>.trans from3060288
    |>.trans from3160080
    |>.trans from3315312
    |>.trans from3437280

end LatticeTriangles.Sieve
