"""E4': syndrome equidistribution for arbitrary (not necessarily consecutive)
skip sets.  Binary band bits 12..17, rank r.  The reader skips a set K of u
ternary positions among 1..7 (all coarser than the band) and reads every other
ternary digit 1..12.  Expected TV of the syndrome's conditional law from
uniform, under lambda, for every K of each size u (all subsets of 1..7)."""
import json, itertools, math
import numpy as np
from crossbase import Joint, random_matrix

J = Joint(20, 12)
rng = np.random.default_rng(4)
S = list(range(12, 18))
out = []
for r in [2, 4, 6]:
    B = random_matrix(rng, r, len(S), 2)
    syn = J.syndrome(2, S, B)
    ns = 2 ** r
    for u in range(1, 8):
        tvs = []
        for K in itertools.combinations(range(1, 8), u):
            read = [j for j in range(1, 13) if j not in K]
            kr = J.key(3, read)
            tab = np.bincount(kr * ns + syn, weights=J.length, minlength=3 ** len(read) * ns).reshape(-1, ns)
            tot = tab.sum(1); live = tot > 0
            p = tab[live] / tot[live, None]
            w = tot[live] / tot.sum()
            tvs.append(float((w * 0.5 * np.abs(p - 1.0 / ns).sum(1)).sum()))
        out.append({"r": r, "u": u, "n_sets": len(tvs), "tv_max": max(tvs), "tv_median": float(np.median(tvs)),
                    "tv_min": min(tvs), "3^u/2^r": 3 ** u / 2 ** r})
json.dump(out, open("out/e4b_spread_skips.json", "w"), indent=1)
for x in out:
    print("r=%d u=%d (%3d sets) 3^u/2^r=%7.2f  TV max %.4f  median %.4f  min %.4f" % (
        x["r"], x["u"], x["n_sets"], x["3^u/2^r"], x["tv_max"], x["tv_median"], x["tv_min"]))
