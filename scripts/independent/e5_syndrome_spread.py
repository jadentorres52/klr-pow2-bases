"""E5: how a bet on a leaked coarse digit fares across syndromes.
Binary band bits 12..17 with rank r; the reader skips one coarse ternary digit
K and reads every other ternary digit 1..12, then guesses t_K = g(transcript).
corr_s = rho_s(t_K = g) - 1/3.  Averaged over the 2^r syndromes corr_s is
exactly 0 (lambda is the average of the rho_s).  We measure the spread over s
for (i) a guess unrelated to the constraint and (ii) guesses that target a set
of syndromes of density phi, against the heuristic
corr ~ (1/3) * ((1 - (1-phi)^3)/phi - 1) on targeted syndromes."""
import json
import numpy as np
from crossbase import Joint, random_matrix

J = Joint(20, 12)
rng = np.random.default_rng(5)
S = list(range(12, 18))
out = []
for r in [4, 6]:
    for K in [5, 1]:
        B = random_matrix(rng, r, len(S), 2)
        syn = J.syndrome(2, S, B)
        read = [j for j in range(1, 13) if j != K]
        kr = J.key(3, read)
        tK = J.digits[3][K].astype(np.int64)
        ns = 2 ** r
        idx = (kr * 3 + tK) * ns + syn
        m = np.bincount(idx, weights=J.length, minlength=3 ** len(read) * 3 * ns)
        m = m.reshape(3 ** len(read), 3, ns) / J.total * ns   # rho_s(tau, v), each s sums to 1
        res = {"r": r, "K": K}
        # (i) unrelated guess: a fixed pseudo-random function of the transcript
        g = rng.integers(0, 3, size=m.shape[0])
        corr = m[np.arange(m.shape[0]), g, :].sum(0) - 1 / 3
        res["unrelated"] = {"mean": float(corr.mean()), "std": float(corr.std()),
                            "max": float(corr.max()), "min": float(corr.min())}
        # (ii) targeted guesses
        res["targeted"] = []
        for phi in [1 / 8, 1 / 4, 1 / 2, 3 / 4, 7 / 8]:
            T = rng.permutation(ns)[: max(1, int(round(phi * ns)))]
            inT = np.zeros(ns, bool); inT[T] = True
            score = m[:, :, inT].sum(2)            # mass landing in the target set
            g = score.argmax(1)
            corr = m[np.arange(m.shape[0]), g, :].sum(0) - 1 / 3
            pred = (1 / 3) * ((1 - (1 - phi) ** 3) / phi - 1)
            res["targeted"].append({"phi": phi, "mean_all": float(corr.mean()),
                                    "mean_in_target": float(corr[inT].mean()),
                                    "min_in_target": float(corr[inT].min()),
                                    "mean_outside": float(corr[~inT].mean()) if (~inT).any() else None,
                                    "heuristic": pred})
        # (iii) the informed guess for one syndrome s0 (Bayes for rho_s0)
        s0 = 0
        g = m[:, :, s0].argmax(1)
        corr = m[np.arange(m.shape[0]), g, :].sum(0) - 1 / 3
        res["informed_s0"] = {"corr_s0": float(corr[s0]), "mean_others": float(np.delete(corr, s0).mean()),
                              "max_others": float(np.delete(corr, s0).max())}
        out.append(res)
json.dump(out, open("out/e5_syndrome_spread.json", "w"), indent=1)
for res in out:
    print("r=%d skipped digit %d" % (res["r"], res["K"]))
    u = res["unrelated"]
    print("  unrelated guess: mean %.1e std %.4f max %.4f min %.4f" % (u["mean"], u["std"], u["max"], u["min"]))
    for t in res["targeted"]:
        print("  target phi=%.3f: mean(all) %.1e  in-target mean %.4f (min %.4f)  outside %s  heuristic %.4f" % (
            t["phi"], t["mean_all"], t["mean_in_target"], t["min_in_target"],
            "%.4f" % t["mean_outside"] if t["mean_outside"] is not None else "-", t["heuristic"]))
    i = res["informed_s0"]
    print("  informed for s0: corr_s0 %.4f, other syndromes mean %.4f max %.4f" % (i["corr_s0"], i["mean_others"], i["max_others"]))
