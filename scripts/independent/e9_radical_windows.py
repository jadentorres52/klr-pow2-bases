"""E9: for b, q with rad(q) ⊆ rad(b), a base-q blind spot at position B shifts the real by
j / q^(B+1); at base-b position s the shift is b^(s+1) j / q^(B+1), whose fractional part is
F_s(j) = (b^(s+1) j mod q^(B+1)) / q^(B+1). It vanishes once q^(B+1) divides b^(s+1).
Count the positions s with all F_s(j) (0 < j < q) in [1/(2M), 1 - 1/(2M)]."""
import sys
from fractions import Fraction

def window_stats(b, q, B, M):
    N = q ** (B + 1)
    good = []
    nonzero = []
    s = 0
    while True:
        r = pow(b, s + 1, N)
        if r == 0:
            break
        fr = [(r * j % N) / N for j in range(1, q)]
        if any(f != 0 for f in fr):
            nonzero.append(s)
        if all(1 / (2 * M) <= f <= 1 - 1 / (2 * M) for f in fr):
            good.append(s)
        s += 1
    return nonzero, good

for (b, q, M) in [(6, 2, 2), (6, 4, 8), (12, 18, 40), (10, 4, 8), (6, 12, 32)]:
    for B in [50, 200, 800]:
        nz, gd = window_stats(b, q, B, M)
        lo = min(nz) if nz else None
        hi = max(nz) if nz else None
        print(f"b={b} q={q} B={B} M={M}: nonzero window [{lo},{hi}] size {len(nz)}, "
              f"good {len(gd)} ({len(gd)/max(1,len(nz)):.2f})")
