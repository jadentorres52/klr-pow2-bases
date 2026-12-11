"""E6: where three reading orders find near-forced digits, averaged over a
sparse candidate list (direction A).
Pool of binary positions 6..17; each candidate is a 4-element support with a
random rank-2 parity system (full rank on its finest 2 columns) and a random
syndrome.  Ternary reading orders over digits 1..12: prefix, band-first
(digits 4..12, then the coarse digits 1..3), and a fixed random order.
For each candidate and step we compute the expected information on the next
digit and the probability that it is near-forced (max conditional
probability >= 0.9).  The footprint of position j is the average over
candidates of that probability: a sparsity argument needs it small for every j."""
import json
import numpy as np
from crossbase import Joint, random_matrix, conditional_stats

J = Joint(20, 12)
rng = np.random.default_rng(6)
pool = list(range(6, 18))
K, ms, r = 48, 4, 2
cands = []
for _ in range(K):
    S = sorted(rng.choice(pool, size=ms, replace=False).tolist())
    B = random_matrix(rng, r, ms, 2)
    s = int(rng.integers(0, 2 ** r))
    cands.append((S, B, s))
orders = {"prefix": list(range(1, 13)),
          "band_first": list(range(4, 13)) + [1, 2, 3],
          "random": (rng.permutation(12) + 1).tolist()}

def near_forced_prob(tab, thr=0.9):
    tot = tab.sum(1); live = tot > 0
    p = tab[live] / tot[live, None]
    return float((tot[live] * (p.max(1) >= thr)).sum() / tot.sum())

out = {"orders": orders, "candidates": [(S, B.tolist(), s) for S, B, s in cands], "results": {}}
for name, order in orders.items():
    info = np.zeros((K, 12)); forced = np.zeros((K, 12))
    for c, (S, B, s) in enumerate(cands):
        mask = (J.syndrome(2, S, B) == s).astype(np.float64)
        for t, j in enumerate(order):
            tab = J.table(3, order[:t], [j], mask)
            info[c, j - 1] = conditional_stats(tab)["info_bits"]
            forced[c, j - 1] = near_forced_prob(tab)
    out["results"][name] = {"info_per_position": info.mean(0).tolist(),
                            "forced_footprint": forced.mean(0).tolist(),
                            "max_footprint": float(forced.mean(0).max()),
                            "total_info_mean": float(info.sum(1).mean()),
                            "forced_mass_mean": float(forced.sum(1).mean())}
json.dump(out, open("out/e6_strategies.json", "w"), indent=1)
for name, res in out["results"].items():
    print("%-10s total info/candidate %.3f bits; near-forced steps/candidate %.3f; max footprint %.3f" % (
        name, res["total_info_mean"], res["forced_mass_mean"], res["max_footprint"]))
    print("   footprint by ternary position 1..12:", " ".join("%.2f" % v for v in res["forced_footprint"]))
    print("   info by position             1..12:", " ".join("%.2f" % v for v in res["info_per_position"]))
