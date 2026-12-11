"""E10: provably good base-6 positions in the window of a binary blind spot.

For a binary blind spot at position B the shift 2^-(B+1) has, at base-6 position s < B,
the carry fraction F_s = frac(3^(s+1) / 2^(B-s)).  With N fixed and u = 3^(B+1-N) mod 2^N,
F_(B-N+t) = frac(6^t * u / 2^N).  Choosing B modulo 2^(N-2) chooses u in <3> (units = 1, 3 mod 8),
which fixes the first floor((N-3)/log2 6) base-6 digits of u/2^N.  Here the target digits are
all 2 (so every controlled F lies in [1/3, 2/3]); we verify the claim exactly.
"""
from fractions import Fraction
import math

def target_u(N, L):
    # smallest u in <3> mod 2^N with u/2^N in [theta, theta + 6^-L), theta = 0.22..2 (base 6, L digits)
    theta = sum(Fraction(2, 6 ** (k + 1)) for k in range(L))
    lo = math.ceil(theta * 2 ** N)
    hi = (theta + Fraction(1, 6 ** L)) * 2 ** N
    u = lo
    while u < hi:
        if u % 8 in (1, 3):
            return u
        u += 1
    return None

def dlog3(u, N):
    # least e with 3^e = u mod 2^N (u in <3>)
    x, e = 1, 0
    while x != u % (2 ** N):
        x = x * 3 % (2 ** N)
        e += 1
        if e > 2 ** N:
            return None
    return e

for N in (12, 16, 20, 24):
    L = (N - 3) * 1000 // 2585  # floor((N-3)/log2 6), conservative
    u = target_u(N, L)
    e = dlog3(u, N)
    period = 2 ** (N - 2)
    # B + 1 - N = e (mod period); take B large, e.g. the first such B >= 10 N
    B = N - 1 + e
    while B < 10 * N:
        B += period
    good = 0
    for t in range(L):
        s = B - N + t
        F = Fraction(3 ** (s + 1) % 2 ** (B - s), 2 ** (B - s))
        if Fraction(1, 3) <= F <= Fraction(2, 3):
            good += 1
    win = [s for s in range(B) if 6 ** (s + 1) >= 2 ** (B + 1) // 6]
    allgood = sum(1 for s in range(B) if Fraction(1, 4) <= Fraction(3 ** (s + 1) % 2 ** (B - s), 2 ** (B - s)) <= Fraction(3, 4))
    print(f"N={N} L={L} u={u} B={B}: controlled good {good}/{L}; all positions with F in [1/4,3/4]: {allgood}/{B}")
