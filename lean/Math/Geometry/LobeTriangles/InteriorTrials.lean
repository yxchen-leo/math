module

public import Math.Geometry.LobeTriangles.Optimal

/-!
# The 298 interior competitors for A = 10

The two lists contain the last trial points from 22 bisections,
scaled by 2^22. The bound is checked independently of the search.
A lower bound on the integral from the degree 43 partial sum
suffices in every row.
-/

@[expose] public section
noncomputable section
namespace Lobe.Fixed.Curvature
open Set Real Filter
open scoped Topology

open Lobe.Dual IntegerOpt

def limitV := decV 895382200659438 15
def tryV (k : ℕ) := V.num k / V.num 4194304
def tryRange (stop : ℕ) : ℕ → List ℕ → Bool
  | n, [] => decide (n = stop)
  | n, k::xs => IntegerOpt.checkCell (stepV 10) limitV n n (tryV k) && tryRange stop (n+1) xs

def lowerTrials : List ℕ := [
  3624117, 3610603, 3597273, 3584125, 3571153, 3558355, 3545725, 3533259,
  3520953, 3508805, 3496809, 3484965, 3473267, 3461711, 3450297, 3439019,
  3427875, 3416863, 3405979, 3395221, 3384587, 3374073, 3363677, 3353397,
  3343229, 3333175, 3323229, 3313389, 3303655, 3294023, 3284493, 3275061,
  3265727, 3256487, 3247341, 3238287, 3229323, 3220447, 3211659, 3202957,
  3194337, 3185801, 3177345, 3168969, 3160671, 3152451, 3144305, 3136233,
  3128237, 3120311, 3112455, 3104669, 3096953, 3089303, 3081719, 3074201,
  3066747, 3059357, 3052027, 3044761, 3037553, 3030407, 3023319, 3016287,
  3009313, 3002395, 2995531, 2988723, 2981969, 2975267, 2968617, 2962017,
  2955469, 2948971, 2942523, 2936121, 2929769, 2923465, 2917205, 2910993,
  2904825, 2898703, 2892625, 2886589, 2880597, 2874647, 2868741]

def upperTrials : List ℕ := [
  2857049, 2851263, 2845519, 2839813, 2834145, 2828517, 2822927, 2817373,
  2811857, 2806377, 2800933, 2795525, 2790151, 2784813, 2779509, 2774239,
  2769003, 2763799, 2758629, 2753491, 2748387, 2743313, 2738269, 2733259,
  2728277, 2723327, 2718405, 2713515, 2708653, 2703821, 2699017, 2694241,
  2689493, 2684775, 2680081, 2675417, 2670779, 2666167, 2661583, 2657023,
  2652491, 2647983, 2643501, 2639043, 2634611, 2630203, 2625821, 2621461,
  2617125, 2612813, 2608525, 2604259, 2600015, 2595795, 2591599, 2587423,
  2583269, 2579139, 2575029, 2570941, 2566873, 2562827, 2558801, 2554797,
  2550813, 2546849, 2542905, 2538981, 2535077, 2531191, 2527327, 2523481,
  2519653, 2515845, 2512055, 2508283, 2504531, 2500797, 2497079, 2493381,
  2489699, 2486037, 2482391, 2478761, 2475149, 2471555, 2467977, 2464417,
  2460873, 2457343, 2453833, 2450337, 2446857, 2443393, 2439945, 2436513,
  2433097, 2429695, 2426309, 2422937, 2419581, 2416241, 2412915, 2409603,
  2406305, 2403023, 2399755, 2396501, 2393261, 2390035, 2386823, 2383625,
  2380439, 2377269, 2374111, 2370967, 2367837, 2364719, 2361613, 2358523,
  2355443, 2352377, 2349325, 2346283, 2343255, 2340239, 2337235, 2334245,
  2331265, 2328299, 2325343, 2322401, 2319469, 2316549, 2313641, 2310745,
  2307861, 2304987, 2302125, 2299273, 2296433, 2293605, 2290787, 2287981,
  2285185, 2282399, 2279625, 2276861, 2274109, 2271365, 2268633, 2265911,
  2263201, 2260499, 2257807, 2255127, 2252455, 2249795, 2247143, 2244501,
  2241869, 2239247, 2236635, 2234033, 2231439, 2228855, 2226281, 2223717,
  2221161, 2218613, 2216077, 2213549, 2211029, 2208519, 2206017, 2203525,
  2201041, 2198567, 2196099, 2193643, 2191193, 2188753, 2186321, 2183897,
  2181483, 2179077, 2176677, 2174287, 2171905, 2169531, 2167167, 2164809,
  2162459, 2160117, 2157783, 2155457, 2153139, 2150829, 2148527, 2146231,
  2143945, 2141665, 2139393, 2137127, 2134871, 2132621, 2130379, 2128143,
  2125915, 2123695, 2121481]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem lower_checks : tryRange 188 101 lowerTrials := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem upper_checks : tryRange 400 189 upperTrials := by decide +kernel

theorem single_trial {n k : ℕ}
    (h : IntegerOpt.checkCell (stepV 10) limitV n n (tryV k)) (hn : 0 < n) :
    value 10 n < limitV.v := by
  have hc := IntegerOpt.checked h
  rw [stepV_v,Nat.cast_ofNat] at hc
  obtain ⟨z,hz,_,_,he⟩ := realized (by norm_num : (1:ℝ) < 10) hn
  rw [he]
  exact hc.bound (by norm_num) (by norm_num [limitV,decV_v]) ⟨le_rfl,le_rfl⟩ z hz

theorem trial_range {start stop n : ℕ} {xs : List ℕ} (ht : tryRange stop start xs)
    (hn : 0 < n) (hi : start ≤ n) (he : n < stop) : value 10 n < limitV.v := by
  induction xs generalizing start with
  | nil =>
    simp only [tryRange,decide_eq_true_eq] at ht
    omega
  | cons k xs ih =>
    simp only [tryRange,Bool.and_eq_true] at ht
    rcases hi.eq_or_lt with h|h
    · subst start
      exact single_trial ht.1 hn
    exact ih ht.2 h

theorem competitors {n : ℕ} (hn : n ∈ Icc 101 399) (he : n ≠ 188) :
    value 10 n < 895382200659438/10^15 := by
  have hl : limitV.v = 895382200659438/10^15 := by norm_num [limitV,decV_v]
  rw [← hl]
  obtain ⟨hi,hj⟩ := hn
  rcases he.lt_or_gt with h|h
  · exact trial_range lower_checks (by omega) hi h
  exact trial_range upper_checks (by omega) h (by omega)

end Lobe.Fixed.Curvature
end
