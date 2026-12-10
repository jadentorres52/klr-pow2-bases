"""E2: fine-side and two-sided decorrelation (direction A).
Binary band bits p..f (f = finest), rank r, full rank on the finest r columns.
Reads: ternary digits 1..a (coarse, gap g = (f-r+1) - a*log2 3) and b..12
(fine, gap g' = (b-1)*log2 3 - f).  Measure max |rho(C)/lambda(C) - 1| over the
cylinders C of the read set, against r*2^(1-g) + 2^(1-g')."""
import json, math
import numpy as np
from crossbase import Joint, random_matrix, distortion, LOG2_3

J = Joint(20, 12)
rng = np.random.default_rng(2)
out = []
for (p, f, r) in [(8, 10, 2), (8, 11, 3), (9, 12, 2), (7, 12, 4)]:
    S = list(range(p, f + 1))
    for trial in range(2):
        B = random_matrix(rng, r, len(S), 2)
        syn = J.syndrome(2, S, B)
        s = int(rng.integers(0, 2 ** r))
        mask = (syn == s).astype(np.float64)
        for a in range(0, 5):
            for b in range(7, 13):
                read = list(range(1, a + 1)) + list(range(b, 13))
                if len(read) > 11:
                    continue
                d = distortion(J, 3, read, mask)
                g = (f - r + 1) - a * LOG2_3
                gp = (b - 1) * LOG2_3 - f
                bound = (r * 2 ** (1 - g) if a > 0 else 0.0) + 2 ** (1 - gp)
                out.append({"p": p, "f": f, "r": r, "a": a, "b": b, "dist": d, "g": g, "g_fine": gp, "bound": bound})
json.dump(out, open("out/e2_two_sided.json", "w"), indent=1)
ok = [x for x in out if x["bound"] < 1]
print("cases with bound < 1:", len(ok), " max dist/bound = %.3f" % max(x["dist"] / x["bound"] for x in ok))
for x in out:
    if x["a"] in (0, 2) and x["p"] == 8 and x["f"] == 11:
        print("  a=%d b=%2d  g=%5.2f g'=%5.2f  dist %.2e  bound %.2e" % (x["a"], x["b"], x["g"], x["g_fine"], x["dist"], x["bound"]))
