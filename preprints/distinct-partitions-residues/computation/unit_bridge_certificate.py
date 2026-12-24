"""Exact certificate for five independent unit switches and compatible fourfold coarse sums.

Run with standard-library Python. SWITCHES gives maximum index, low-side indices,
and high-side indices. Coarse options and all switches use strict partition counts
q(n), defined by prod(1+z^j). Every comparison below uses exact integers.
"""
from itertools import combinations
from math import isqrt, prod

MARKS=[2, 5, 7, 47, 53, 229, 1741, 1973]
BASELINE=283784855484847756926003273109632426374096889617128767110
SWITCHES=[[3710,
  [230, 278, 513, 559, 784, 828, 1043, 1085, 1290, 1330, 1525, 1563, 1748, 1784, 1959, 1993, 2158,
   2190, 2345, 2375, 2520, 2548, 2683, 2709, 2834, 2858, 2973, 2995, 3100, 3120, 3215, 3233, 3318,
   3334, 3409, 3423, 3488, 3500, 3555, 3565, 3610, 3618, 3653, 3659, 3684, 3688, 3703, 3705, 3710],
  [84, 133, 373, 420, 650, 695, 915, 958, 1168, 1209, 1409, 1448, 1638, 1675, 1855, 1890, 2060,
   2093, 2253, 2284, 2434, 2463, 2603, 2630, 2760, 2785, 2905, 2928, 3038, 3059, 3159, 3178, 3268,
   3285, 3365, 3380, 3450, 3463, 3523, 3534, 3584, 3593, 3633, 3640, 3670, 3675, 3695, 3698, 3708,
   3709]],
 [1540,
  [196, 238, 438, 476, 656, 690, 850, 880, 1020, 1046, 1166, 1188, 1288, 1306, 1386, 1400, 1460,
   1470, 1510, 1516, 1536, 1538],
  [66, 110, 320, 360, 550, 586, 756, 788, 938, 966, 1096, 1120, 1230, 1250, 1340, 1356, 1426, 1438,
   1488, 1496, 1526, 1530, 1540]],
 [3160,
  [246, 308, 608, 666, 946, 1000, 1260, 1310, 1550, 1596, 1816, 1858, 2058, 2096, 2276, 2310, 2470,
   2500, 2640, 2666, 2786, 2808, 2908, 2926, 3006, 3020, 3080, 3090, 3130, 3136, 3156, 3158],
  [56, 120, 430, 490, 780, 836, 1106, 1158, 1408, 1456, 1686, 1730, 1940, 1980, 2170, 2206, 2376,
   2408, 2558, 2586, 2716, 2740, 2850, 2870, 2960, 2976, 3046, 3058, 3108, 3116, 3146, 3150,
   3160]],
 [3403,
  [103, 169, 489, 551, 851, 909, 1189, 1243, 1503, 1553, 1793, 1839, 2059, 2101, 2301, 2339, 2519,
   2553, 2713, 2743, 2883, 2909, 3029, 3051, 3151, 3169, 3249, 3263, 3323, 3333, 3373, 3379, 3399,
   3401],
  [299, 363, 673, 733, 1023, 1079, 1349, 1401, 1651, 1699, 1929, 1973, 2183, 2223, 2413, 2449, 2619,
   2651, 2801, 2829, 2959, 2983, 3093, 3113, 3203, 3219, 3289, 3301, 3351, 3359, 3389, 3393,
   3403]],
 [5671,
  [81, 167, 587, 669, 1069, 1147, 1527, 1601, 1961, 2031, 2371, 2437, 2757, 2819, 3119, 3177, 3457,
   3511, 3771, 3821, 4061, 4107, 4327, 4369, 4569, 4607, 4787, 4821, 4981, 5011, 5151, 5177, 5297,
   5319, 5419, 5437, 5517, 5531, 5591, 5601, 5641, 5647, 5667, 5669],
  [337, 421, 831, 911, 1301, 1377, 1747, 1819, 2169, 2237, 2567, 2631, 2941, 3001, 3291, 3347, 3617,
   3669, 3919, 3967, 4197, 4241, 4451, 4491, 4681, 4717, 4887, 4919, 5069, 5097, 5227, 5251, 5361,
   5381, 5471, 5487, 5557, 5569, 5619, 5627, 5657, 5661, 5671]]]
COARSE_SEED=[58, 61, 64, 65, 71, 79, 82, 85, 86, 91, 93, 94, 96, 97, 98, 102, 104, 106, 107, 111, 114, 115, 116,
 121, 122, 128, 129, 131, 135, 136, 137, 139, 141, 142]
COARSE_TAIL=[168, 177, 189, 199, 211, 223, 234, 243, 257, 269, 282, 296, 310, 324, 338, 353, 367, 383, 398, 414,
 429, 446, 462, 478, 496, 511, 528, 547, 566, 585, 604, 623, 643, 661, 681, 702, 723, 744, 765, 787,
 808, 830, 853, 874, 898, 921, 945, 969, 992, 1017, 1042, 1066, 1091, 1117, 1143, 1167, 1195, 1222,
 1249, 1275, 1304, 1332, 1360, 1389, 1417, 1446, 1476, 1506, 1535, 1566, 1594, 1627, 1658, 1690,
 1722, 1754, 1787, 1815, 1850, 1884, 1918, 1952, 1986, 2021, 2056, 2091, 2127, 2162, 2197, 2231,
 2269, 2306, 2343, 2381, 2418, 2456, 2495, 2534, 2573, 2612, 2647, 2689, 2728, 2768, 2809, 2849,
 2891, 2932, 2974, 3016, 3056, 3097, 3142, 3184, 3228, 3272, 3316, 3361, 3406, 3449, 3495, 3541,
 3587, 3632, 3679, 3724, 3768, 3818, 3866, 3911, 3961, 4010, 4059, 4108, 4157, 4207, 4257, 4307,
 4357, 4408, 4460, 4511, 4563, 4615, 4668, 4721, 4772, 4826, 4880, 4934, 4988, 5043, 5098, 5153,
 5207, 5263, 5318, 5374, 5431, 5486, 5544, 5599, 5658, 5716, 5773, 5831, 5891, 5950, 6009, 6069,
 6125, 6187, 6247, 6308, 6366, 6429, 6491, 6552, 6614, 6677, 6739, 6803, 6866, 6930, 6994, 7059,
 7124, 7189, 7254, 7320, 7386, 7452, 7519, 7586, 7653, 7720, 7788, 7856, 7924, 7992, 8061, 8129,
 8199, 8269, 8339, 8409, 8480, 8549, 8621, 8693, 8764, 8836, 8909, 8981, 9054, 9127, 9200, 9274,
 9348, 9423, 9498, 9572, 9648, 9721, 9798, 9874, 9951, 10028, 10104, 10181, 10257, 10336, 10414,
 10491, 10571, 10650, 10727, 10808, 10888, 10966, 11048, 11128, 11209, 11291, 11373, 11455, 11537,
 11619, 11702, 11785, 11867, 11952, 12036, 12120, 12204, 12289, 12374, 12460, 12546, 12632, 12716,
 12804, 12891, 12977, 13064, 13153, 13241, 13328, 13418, 13507, 13596, 13686, 13775, 13866, 13956,
 14047, 14138, 14229, 14321, 14413, 14505, 14598, 14691, 14784, 14877, 14971, 15064, 15159, 15253,
 15348, 15443, 15539, 15635, 15731, 15825, 15923, 16018, 16116, 16214, 16312, 16410, 16508, 16606,
 16706, 16805, 16905, 17004, 17105, 17205, 17306, 17407, 17507]
LOW=1101638
INITIAL_HIGH=19103402
HIGH=10574929936214212709399078986061445449899698177253171689161098796649575322512876801600486223134975211

def strict_partitions(n):
    # Q(z)E(z)=E(z^2), with E the Euler pentagonal series.
    pent=[]
    for j in range(1,isqrt(n)+2):
        sign=1 if j%2 else -1
        for g in (j*(3*j-1)//2,j*(3*j+1)//2):
            if g<=n: pent.append((g,sign))
    rhs=[0]*(n+1); rhs[0]=1
    for g,sign in pent:
        if 2*g<=n:rhs[2*g]=-sign
    q=[1]
    for i in range(1,n+1):
        q.append(rhs[i]+sum(sign*q[i-g] for g,sign in pent if g<=i))
    return q

def check():
    all_indices=list(COARSE_SEED)+list(COARSE_TAIL)
    for _,low,high in SWITCHES:
        all_indices.extend(low)
        all_indices.extend(high)
    assert min(all_indices)>=1
    q=strict_partitions(max(all_indices))
    def pair(i,j):
        return max(q[i],q[j])%min(q[i],q[j])!=0
    def within(indices):
        return all(pair(i,j) for i,j in combinations(indices,2))

    joined=[]
    baseline=0
    for _,low,high in SWITCHES:
        assert within(low) and within(high)
        assert sum(q[i] for i in low)+1==sum(q[i] for i in high)
        assert all(pair(i,j) for i in low+high for j in joined)
        joined.extend(low+high)
        baseline+=sum(q[i] for i in low)
    assert len(SWITCHES)==5 and baseline==BASELINE

    coarse=COARSE_SEED+COARSE_TAIL
    assert within(coarse)
    assert all(pair(i,j) for i in coarse for j in joined)
    assert all(q[i]%4==0 for i in coarse)
    all_indices=coarse+joined
    assert all(any(q[i]%p==0 for p in MARKS) for i in all_indices)
    assert all(p==2 or (p%8 in (5,7) and all(p%h for h in range(2,isqrt(p)+1))) for p in MARKS)
    assert prod(MARKS)==137161778034890

    bits=1
    for i in COARSE_SEED:
        bits |= bits << (q[i]//4)
    width=INITIAL_HIGH-LOW+1
    mask=(1<<width)-1
    assert ((bits>>LOW)&mask)==mask
    high=INITIAL_HIGH
    for i in COARSE_TAIL:
        step=q[i]//4
        assert step<=high-LOW+1
        high+=step
    assert high==HIGH
    first,last=baseline+4*LOW,baseline+4*high+len(SWITCHES)
    print('independent unit switches:', len(SWITCHES))
    print('coarse summands:',len(coarse),'min/max all indices:',min(all_indices),max(all_indices))
    print('lower endpoint:',first)
    print('upper endpoint:',last)
    print('number of consecutively represented integers:',last-first+1)
    print('modulus for all single-host translations:',prod(MARKS))

def witness(target):
    """Return strict-partition indices for any target inside the certified interval."""
    first=BASELINE+4*LOW
    last=BASELINE+4*HIGH+len(SWITCHES)
    if not first<=target<=last:
        raise ValueError(f'target must be in [{first}, {last}]')
    q=strict_partitions(max(COARSE_SEED+COARSE_TAIL+[n for n,_,_ in SWITCHES]))
    scaled=min(HIGH,(target-BASELINE)//4)
    repair=target-BASELINE-4*scaled
    assert 0<=repair<=len(SWITCHES)
    chosen=[]
    for k,(_,low,high) in enumerate(SWITCHES):
        chosen.extend(high if k<repair else low)
    cap=HIGH
    for i in reversed(COARSE_TAIL):
        step=q[i]//4
        cap-=step
        if scaled>cap:
            chosen.append(i)
            scaled-=step
        assert LOW<=scaled<=cap
    assert cap==INITIAL_HIGH
    prefix=[1]
    for i in COARSE_SEED:
        prefix.append(prefix[-1] | (prefix[-1]<<(q[i]//4)))
    assert (prefix[-1]>>scaled)&1
    for pos in reversed(range(len(COARSE_SEED))):
        if (prefix[pos]>>scaled)&1:continue
        i=COARSE_SEED[pos]
        chosen.append(i)
        scaled-=q[i]//4
    assert scaled==0
    assert sum(q[i] for i in chosen)==target
    assert all(max(q[i],q[j])%min(q[i],q[j]) for i,j in combinations(chosen,2))
    return sorted(chosen)

if __name__=='__main__':
    import argparse
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--target',type=int,help='construct and verify a representation at this target')
    args=parser.parse_args()
    check()
    if args.target is not None:
        print('q indices in a verified representation:',witness(args.target))
