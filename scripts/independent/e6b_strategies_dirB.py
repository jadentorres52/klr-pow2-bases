"""E6 (direction B): Z/3 candidates on a pool of ternary positions 4..10
(support size 3, rank 2, full rank on the finest 2 columns, random syndrome),
against binary reading orders over bits 1..20: prefix, band-first (bits 7..20,
then the coarse bits 1..6), and a fixed random order.  Footprint = average over
candidates of the probability that the next bit is near-forced (>= 0.9)."""
import json
import numpy as np
from crossbase import Joint, random_matrix, conditional_stats

J = Joint(20, 12)
rng = np.random.default_rng(7)
pool = list(range(4, 11))
K, ms, r = 48, 3, 2
cands = []
for _ in range(K):
    S = sorted(rng.choice(pool, size=ms, replace=False).tolist())
    B = random_matrix(rng, r, ms, 3)
    s = int(rng.integers(0, 3 ** r))
    cands.append((S, B, s))
orders = {"prefix": list(range(1, 21)),
          "band_first": list(range(7, 21)) + list(range(1, 7)),
          "random": (rng.permutation(20) + 1).tolist()}

def near_forced_prob(tab, thr=0.9):
    tot = tab.sum(1); live = tot > 0
    p = tab[live] / tot[live, None]
    return float((tot[live] * (p.max(1) >= thr)).sum() / tot.sum())

out = {"orders": orders, "results": {}}
for name, order in orders.items():
    info = np.zeros((K, 20)); forced = np.zeros((K, 20))
    for c, (S, B, s) in enumerate(cands):
        mask = (J.syndrome(3, S, B) == s).astype(np.float64)
        for t, j in enumerate(order):
            tab = J.table(2, order[:t], [j], mask)
            info[c, j - 1] = conditional_stats(tab)["info_bits"]
            forced[c, j - 1] = near_forced_prob(tab)
    out["results"][name] = {"info_per_position": info.mean(0).tolist(),
                            "forced_footprint": forced.mean(0).tolist(),
                            "max_footprint": float(forced.mean(0).max()),
                            "total_info_mean": float(info.sum(1).mean()),
                            "forced_mass_mean": float(forced.sum(1).mean())}
json.dump(out, open("out/e6b_strategies_dirB.json", "w"), indent=1)
for name, res in out["results"].items():
    print("%-10s total info/candidate %.3f bits; near-forced steps/candidate %.3f; max footprint %.3f" % (
        name, res["total_info_mean"], res["forced_mass_mean"], res["max_footprint"]))
    print("   footprint bits 1..20:", " ".join("%.2f" % v for v in res["forced_footprint"]))
