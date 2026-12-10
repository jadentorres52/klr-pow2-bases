"""E3: coarse-digit leakage.  Skip a set K of u coarse digits in the reader's
base, read every other digit down to full depth, then bet on K.  The expected
information on K (bits) is u*log2(base) - H_rho(K | rest).
E4: syndrome equidistribution.  Read only digits at levels >= a (skip all
u = a-1 coarser ones); expected total variation of the syndrome's conditional
law from uniform, under lambda."""
import json, math
import numpy as np
from crossbase import Joint, random_matrix, entropy_rows, LOG2_3

J = Joint(20, 12)
rng = np.random.default_rng(3)
out = {"E3A": [], "E3B": [], "E4A": [], "E4B": []}

def info_on(J, base, skip, mask):
    read = [i for i in range(1, J.depth[base] + 1) if i not in skip]
    tab = J.table(base, read, list(skip), mask)
    tot = tab.sum(1); live = tot > 0
    p = tab[live] / tot[live, None]
    w = tot[live] / tot.sum()
    return len(skip) * math.log2(base) - float((w * entropy_rows(p)).sum())

# E3A: binary band bits 12..17, ternary reader (ternary 7.6..10.7 in scale)
S = list(range(12, 18))
for r in [1, 2, 3, 4, 6]:
    B = random_matrix(rng, r, len(S), 2)
    syn = J.syndrome(2, S, B)
    s = int(rng.integers(0, 2 ** r))
    mask = (syn == s).astype(np.float64)
    for K in [(7,), (6,), (4,), (1,), (6, 7), (1, 2), (1, 4), (5, 6, 7), (1, 2, 3), (4, 5, 6, 7), (1, 2, 3, 4)]:
        I = info_on(J, 3, K, mask)
        out["E3A"].append({"r": r, "skip": K, "u": len(K), "info": I,
                           "min(u log2 3, r)": min(len(K) * LOG2_3, r)})
# E3B: Z/3 band ternary 7..9, binary reader (bits 11.1..14.3 in scale)
S3 = [7, 8, 9]
for r in [1, 2, 3]:
    B = random_matrix(rng, r, len(S3), 3)
    syn = J.syndrome(3, S3, B)
    s = int(rng.integers(0, 3 ** r))
    mask = (syn == s).astype(np.float64)
    for K in [(10,), (9,), (5,), (1,), (9, 10), (1, 2), (8, 9, 10), (1, 2, 3), (7, 8, 9, 10), (1, 2, 3, 4), (1, 2, 3, 4, 5)]:
        I = info_on(J, 2, K, mask)
        out["E3B"].append({"r": r, "skip": K, "u": len(K), "info": I,
                           "min(u, r log2 3)": min(len(K), r * LOG2_3)})

# E4A: ternary reads at levels >= a; syndrome of binary band bits 12..17.
for r in [2, 4, 6]:
    B = random_matrix(rng, r, len(S), 2)
    syn = J.syndrome(2, S, B)
    for a in range(1, 9):
        read = list(range(a, 13))
        kr = J.key(3, read)
        tab = np.bincount(kr * (2 ** r) + syn, weights=J.length,
                          minlength=3 ** len(read) * 2 ** r).reshape(-1, 2 ** r)
        tot = tab.sum(1); live = tot > 0
        p = tab[live] / tot[live, None]
        w = tot[live] / tot.sum()
        tv = float((w * 0.5 * np.abs(p - 2.0 ** -r).sum(1)).sum())
        out["E4A"].append({"r": r, "u": a - 1, "tv": tv, "sqrt(2^r/3^u)": math.sqrt(2 ** r / 3 ** (a - 1))})
# E4B: binary reads at levels >= a; syndrome of Z/3 band ternary 7..9.
for r in [1, 2, 3]:
    B = random_matrix(rng, r, len(S3), 3)
    syn = J.syndrome(3, S3, B)
    for a in range(1, 13):
        read = list(range(a, 21))
        kr = J.key(2, read)
        tab = np.bincount(kr * (3 ** r) + syn, weights=J.length,
                          minlength=2 ** len(read) * 3 ** r).reshape(-1, 3 ** r)
        tot = tab.sum(1); live = tot > 0
        p = tab[live] / tot[live, None]
        w = tot[live] / tot.sum()
        tv = float((w * 0.5 * np.abs(p - 3.0 ** -r).sum(1)).sum())
        out["E4B"].append({"r": r, "u": a - 1, "tv": tv, "sqrt(3^r/2^u)": math.sqrt(3 ** r / 2 ** (a - 1))})

json.dump(out, open("out/e3_e4.json", "w"), indent=1)
print("E3A (binary band 12..17, ternary reader): info on skipped coarse digits")
for x in out["E3A"]:
    print("  r=%d skip=%-14s info %.3f  min(u log2 3, r)=%.3f" % (x["r"], x["skip"], x["info"], x["min(u log2 3, r)"]))
print("E3B (Z/3 band 7..9, binary reader)")
for x in out["E3B"]:
    print("  r=%d skip=%-18s info %.3f  min(u, r log2 3)=%.3f" % (x["r"], x["skip"], x["info"], x["min(u, r log2 3)"]))
print("E4A syndrome TV given ternary reads below level u")
for x in out["E4A"]:
    print("  r=%d u=%d tv %.4f  sqrt(2^r/3^u) %.4f" % (x["r"], x["u"], x["tv"], x["sqrt(2^r/3^u)"]))
print("E4B")
for x in out["E4B"]:
    print("  r=%d u=%d tv %.4f  sqrt(3^r/2^u) %.4f" % (x["r"], x["u"], x["tv"], x["sqrt(3^r/2^u)"]))
