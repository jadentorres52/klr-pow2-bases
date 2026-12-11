"""E8: blind-spot recognition against spread blocks (closer to Liu-Meng: r
equations on a support of 8 positions spread over bits 5..17).  Engine depth
N = 21 bits, M = 13 ternary digits.  For the true block (S, B, s) and a blind
spot t_p (p = 2 or 3, coarser than the support):
  distinct  = rho(exactly the true hypothesis satisfies (B, s));
  derived   = for each other syndrome s' on the same (S, B): rho(exactly one
              hypothesis satisfies (B, s') and it is a wrong one); we report
              the maximum over s' (the most misleading system an attacker could
              face that is derived from the true one) against 2 * 2^-r;
  random    = random systems of rank r' on 8 random positions of bits 5..17.
Transcripts whose shifted atom straddles a level-18 dyadic boundary are
counted as ambiguous and excluded."""
import json
import numpy as np
from crossbase import Joint, random_matrix

N, M = 21, 13
J = Joint(N, M)
rng = np.random.default_rng(9)
A, T = 1 << N, 3 ** M
left = np.zeros(len(J.length), np.int64)
left[1:] = np.cumsum(J.length[:-1]).astype(np.int64)
right = left + J.length.astype(np.int64) - 1
pos = list(range(5, 18))

def synd(bitsets, Sm, Bm):
    code = np.zeros(len(left), np.int64)
    for ri, row in enumerate(Bm):
        acc = np.zeros(len(left), np.int64)
        for c, i in zip(row, Sm):
            if c:
                acc ^= bitsets[i]
        code |= acc << ri
    return code

out = []
for trial, (r, p) in enumerate([(3, 2), (3, 3), (4, 2), (4, 3), (5, 3), (2, 3)]):
    S = sorted(rng.choice(pos, size=8, replace=False).tolist())
    B = random_matrix(rng, r, len(S), 2, finest_full_rank=False)
    s = int(rng.integers(0, 2 ** r))
    true_syn = J.syndrome(2, S, B)
    w = J.length * (true_syn == s)
    W = w.sum()
    tp = J.digits[3][p].astype(np.int64)
    hyp, ok = [], np.ones(len(left), bool)
    for v in range(3):
        d = (v - tp) * 3 ** (M - p) * A
        L = (left + d) % (A * T); R = (right + d) % (A * T)
        kL, kR = L // T, R // T
        ok &= (kL >> (N - 18)) == (kR >> (N - 18))
        hyp.append({i: ((kL >> (N - i)) & 1).astype(np.int64) for i in pos})
    hyp_syn = [synd(hyp[v], S, B) for v in range(3)]
    def misleading(sm, syns):
        c = [syns[v] == sm for v in range(3)]
        one = sum(x.astype(int) for x in c) == 1
        right_one = sum((c[v] & (tp == v)) for v in range(3)).astype(bool)
        return one & ~right_one, one & right_one
    _, good = misleading(s, hyp_syn)
    res = {"r": r, "p": p, "support": S,
           "ambiguous": float((w * ~ok).sum() / W),
           "distinct": float((w * (good & ok)).sum() / W)}
    der = []
    for sp in range(2 ** r):
        if sp == s:
            continue
        bad, _ = misleading(sp, hyp_syn)
        der.append(float((w * (bad & ok)).sum() / W))
    res["derived_max"], res["derived_mean"], res["derived_pred"] = max(der), float(np.mean(der)), 2 * 2.0 ** -r
    rnd = []
    for rp in [2, 3, 4, 6]:
        vals = []
        for _ in range(40):
            Sm = sorted(rng.choice(pos, size=8, replace=False).tolist())
            Bm = random_matrix(rng, rp, len(Sm), 2, finest_full_rank=False)
            sm = int(rng.integers(0, 2 ** rp))
            syns = [synd(hyp[v], Sm, Bm) for v in range(3)]
            bad, _ = misleading(sm, syns)
            vals.append(float((w * (bad & ok)).sum() / W))
        rnd.append({"r_false": rp, "mean": float(np.mean(vals)), "max": float(np.max(vals)), "pred": 2 * 2.0 ** -rp})
    res["random"] = rnd
    out.append(res)
    print("r=%d blind t_%d support %s: distinct %.4f ambiguous %.4f | derived max %.4f mean %.4f (2*2^-r %.4f)" % (
        r, p, S, res["distinct"], res["ambiguous"], res["derived_max"], res["derived_mean"], res["derived_pred"]))
    for f in rnd:
        print("     random rank %d: mean %.4f max %.4f (pred %.4f)" % (f["r_false"], f["mean"], f["max"], f["pred"]))
json.dump(out, open("out/e8_spread_blocks.json", "w"), indent=1)
