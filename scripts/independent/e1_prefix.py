"""E1: prefix-reader profile.  Direction A: binary parity band, ternary prefix
reader.  Direction B: Z/3 band on ternary digits, binary prefix reader.
For each prefix length m, the expected information (bits) an informed bettor
gains on the next digit, and the cylinder distortion max|rho(C)/lambda(C)-1|
over prefixes of length m, against the coarse-side bound (p^r-1)*2^(1-g)."""
import json, math, sys
import numpy as np
from crossbase import Joint, random_matrix, conditional_stats, distortion, LOG2_3

J = Joint(20, 12)
rng = np.random.default_rng(1)
out = {"A": [], "B": []}

# Direction A: band of bits p..p+w-1, ternary prefix reads.
for (p, w, r) in [(9, 6, 1), (9, 6, 2), (9, 6, 3), (9, 6, 4), (9, 6, 6), (6, 4, 2), (12, 6, 3)]:
    S = list(range(p, p + w))
    for trial in range(3):
        B = random_matrix(rng, r, w, 2)
        syn = J.syndrome(2, S, B)
        s = int(rng.integers(0, 2 ** r))
        mask = (syn == s).astype(np.float64)
        rows = []
        for m in range(0, 12):
            st = conditional_stats(J.table(3, list(range(1, m + 1)), [m + 1], mask))
            dist = distortion(J, 3, list(range(1, m + 2)), mask)  # cylinders through digit m+1
            g = (p + w - r) - (m + 1) * LOG2_3
            bound = (2 ** r - 1) * 2 ** (1 - g)
            rows.append({"next": m + 1, "info": st["info_bits"], "worst": st["worst_bias"],
                         "dist": dist, "coarse_gap": g, "coarse_bound": bound})
        out["A"].append({"p": p, "w": w, "r": r, "trial": trial, "syndrome": s, "rows": rows,
                         "total_info": sum(x["info"] for x in rows)})

# Direction B: Z/3 band on ternary digits q..q+w-1, binary prefix reads.
for (q, w, r) in [(5, 4, 1), (5, 4, 2), (5, 4, 3), (4, 3, 2), (7, 4, 2)]:
    S = list(range(q, q + w))
    for trial in range(3):
        B = random_matrix(rng, r, w, 3)
        syn = J.syndrome(3, S, B)
        s = int(rng.integers(0, 3 ** r))
        mask = (syn == s).astype(np.float64)
        rows = []
        for m in range(0, 20):
            st = conditional_stats(J.table(2, list(range(1, m + 1)), [m + 1], mask))
            dist = distortion(J, 2, list(range(1, m + 2)), mask)
            g = (q + w - r) * LOG2_3 - (m + 1)  # gap in bits
            bound = (3 ** r - 1) * 2 ** (LOG2_3 - g)
            rows.append({"next": m + 1, "info": st["info_bits"], "worst": st["worst_bias"],
                         "dist": dist, "coarse_gap": g, "coarse_bound": bound})
        out["B"].append({"q": q, "w": w, "r": r, "trial": trial, "syndrome": s, "rows": rows,
                         "total_info": sum(x["info"] for x in rows)})

json.dump(out, open("out/e1_prefix.json", "w"), indent=1)
for d in ["A", "B"]:
    for run in out[d]:
        if run["trial"]:
            continue
        hdr = {k: run[k] for k in run if k in ("p", "q", "w", "r", "syndrome")}
        print(d, hdr, "total info %.3f bits (rank*log2 base = %.3f)" % (
            run["total_info"], run["r"] * (1 if d == "A" else LOG2_3)))
        for x in run["rows"]:
            print("   next %2d  info %.2e  worst %.3f  dist %.2e  gap %6.2f  bound %.2e" % (
                x["next"], x["info"], x["worst"], x["dist"], x["coarse_gap"], x["coarse_bound"]))
