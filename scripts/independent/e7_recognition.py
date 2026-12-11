"""E7: blind-spot recognition (direction A).  Under rho = lambda conditioned on
a binary parity block (band bits 9..14, rank r, random matrix and syndrome), a
ternary reader leaves one coarse digit t_p unread and reads all others (depth
12).  For each value v of t_p, the hypothesis x_v = x + (v - t_p) 3^-p has
band bits computable from the transcript (we drop the rare transcripts where
the shifted atom straddles a level-14 dyadic boundary).
Measured exactly over all atoms:
  * distinct: rho-probability that the true system is satisfied by exactly one
    hypothesis (necessarily the true one);
  * false match: for random false systems (B', S', s') of rank r' on bits 8..15,
    rho-probability that the false system is satisfied by exactly one
    hypothesis and that hypothesis is wrong (the event that would mislead the
    attacker), against the prediction 2 * 2^-r'."""
import json
import numpy as np
from crossbase import Joint, random_matrix

J = Joint(20, 12)
rng = np.random.default_rng(8)
A, T = 1 << 20, 3 ** 12
N = 20
left = np.zeros(len(J.length), np.int64)
left[1:] = np.cumsum(J.length[:-1]).astype(np.int64)
right = left + J.length.astype(np.int64) - 1

def bits_at(k, positions):
    return [((k >> (N - i)) & 1).astype(np.uint8) for i in positions]

def syndrome_from_bits(bitlist, B):
    code = np.zeros(len(bitlist[0]), np.int64)
    for ri, row in enumerate(B):
        acc = np.zeros(len(bitlist[0]), np.int64)
        for c, b in zip(row, bitlist):
            if c:
                acc ^= b
        code |= acc << ri
    return code

out = []
for (r, p) in [(4, 3), (4, 5), (6, 2), (6, 4), (3, 4)]:
    S = list(range(9, 15))
    B = random_matrix(rng, r, len(S), 2)
    s = int(rng.integers(0, 2 ** r))
    true_syn = J.syndrome(2, S, B)
    w = J.length * (true_syn == s)          # rho, unnormalised
    W = w.sum()
    tp = J.digits[3][p].astype(np.int64)
    # bits of each hypothesis on positions 8..15 (enough for false systems too)
    pos = list(range(8, 16))
    hyp_bits, ok = [], np.ones(len(w), bool)
    for v in range(3):
        d = (v - tp) * 3 ** (12 - p) * A        # shift in atom units
        L = (left + d) % (A * T)
        R = (right + d) % (A * T)
        kL, kR = L // T, R // T
        same = ((kL >> (N - 15)) == (kR >> (N - 15)))  # same level-15 dyadic interval
        ok &= same
        hyp_bits.append(dict(zip(pos, bits_at(kL, pos))))
    def consistent(Bm, Sm, sm):
        return [syndrome_from_bits([hyp_bits[v][i] for i in Sm], Bm) == sm for v in range(3)]
    cons = consistent(B, S, s)
    exactly_one_true = sum((cons[v] & (tp == v)) for v in range(3)) & (sum(c.astype(int) for c in cons) == 1)
    res = {"r": r, "p": p,
           "ambiguous": float((w * ~ok).sum() / W),
           "distinct": float((w * (exactly_one_true & ok)).sum() / W),
           "false": []}
    for rp in [2, 3, 4, 6]:
        rates = []
        for _ in range(60):
            Sm = sorted(rng.choice(pos, size=max(rp, 4), replace=False).tolist())
            Bm = random_matrix(rng, rp, len(Sm), 2, finest_full_rank=False)
            sm = int(rng.integers(0, 2 ** rp))
            c = consistent(Bm, Sm, sm)
            one = (sum(x.astype(int) for x in c) == 1)
            wrong = one & ~sum((c[v] & (tp == v)) for v in range(3)).astype(bool)
            rates.append(float((w * (wrong & ok)).sum() / W))
        res["false"].append({"r_false": rp, "mean": float(np.mean(rates)), "max": float(np.max(rates)),
                             "pred": 2 * 2.0 ** -rp})
    out.append(res)
json.dump(out, open("out/e7_recognition.json", "w"), indent=1)
for res in out:
    print("true block rank %d, blind spot t_%d: P(exactly the true hypothesis fits) = %.4f, ambiguous %.4f" % (
        res["r"], res["p"], res["distinct"], res["ambiguous"]))
    for f in res["false"]:
        print("   false systems rank %d: misleading prob mean %.4f max %.4f (2*2^-r' = %.4f)" % (
            f["r_false"], f["mean"], f["max"], f["pred"]))
