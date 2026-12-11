"""Exact joint law of binary and ternary digits of a uniform x in [0,1).

The joint law of binary digits 1..N and ternary digits 1..M is carried by the
common refinement of the grids 2^-N Z and 3^-M Z on [0,1).  Scaling lengths by
2^N * 3^M makes every atom length an integer.  Since gcd(2^N, 3^M) = 1 the two
grids share only 0 and 1, so there are exactly 2^N + 3^M - 1 atoms.

Digit conventions: bit i (1 <= i <= N) is floor(2^i x) mod 2, ternary digit j
(1 <= j <= M) is floor(3^j x) mod 3; position 1 is the most significant.

All masses are sums of integer atom lengths below 2^53, so float64 bincount
sums are exact.
"""

from __future__ import annotations

import math

import numpy as np

LOG2_3 = math.log2(3)


class Joint:
    def __init__(self, N: int, M: int):
        self.N, self.M = N, M
        A, T = 1 << N, 3 ** M
        self.total = A * T
        assert self.total < 2 ** 53
        pts = np.union1d(np.arange(A + 1, dtype=np.int64) * T,
                         np.arange(T + 1, dtype=np.int64) * A)
        assert len(pts) == A + T  # atoms = A + T - 1
        left = pts[:-1]
        self.length = np.diff(pts).astype(np.float64)
        k = left // T
        l = left // A
        self.digits = {2: np.zeros((N + 1, len(left)), np.uint8),
                       3: np.zeros((M + 1, len(left)), np.uint8)}
        for i in range(1, N + 1):
            self.digits[2][i] = (k >> (N - i)) & 1
        for j in range(1, M + 1):
            self.digits[3][j] = (l // 3 ** (M - j)) % 3
        self.depth = {2: N, 3: M}

    # ----- constraints -------------------------------------------------
    def syndrome(self, base: int, positions, matrix) -> np.ndarray:
        """Syndrome code sum_row (B_row . d_S mod base) * base^row."""
        d = self.digits[base]
        code = np.zeros(d.shape[1], np.int64)
        for row_index, row in enumerate(matrix):
            acc = np.zeros(d.shape[1], np.int64)
            for coeff, pos in zip(row, positions):
                if coeff:
                    acc += int(coeff) * d[pos].astype(np.int64)
            code += (acc % base) * base ** row_index
        return code

    # ----- conditional laws --------------------------------------------
    def key(self, base: int, positions) -> np.ndarray:
        d = self.digits[base]
        k = np.zeros(d.shape[1], np.int64)
        for p in positions:
            k = k * base + d[p]
        return k

    def table(self, base: int, read, target, mask=None) -> np.ndarray:
        """Masses of (transcript on `read`, digit at `target`) as an array
        of shape (base^len(read), base^len(target))."""
        kr = self.key(base, read)
        kt = self.key(base, target)
        nt = base ** len(target)
        joint = kr * nt + kt
        w = self.length if mask is None else self.length * mask
        size = base ** len(read) * nt
        return np.bincount(joint, weights=w, minlength=size).reshape(-1, nt)


def entropy_rows(p: np.ndarray) -> np.ndarray:
    with np.errstate(divide="ignore", invalid="ignore"):
        h = -np.where(p > 0, p * np.log2(p), 0.0)
    return h.sum(axis=1)


def conditional_stats(tab: np.ndarray) -> dict:
    """tab[transcript, value] = mass.  Returns the expected information
    (bits) an informed bettor gains on the target, the mass-weighted total
    variation from uniform, and the worst-case max |p - 1/q|."""
    q = tab.shape[1]
    tot = tab.sum(axis=1)
    Z = tot.sum()
    live = tot > 0
    p = tab[live] / tot[live, None]
    w = tot[live] / Z
    info = float((w * (math.log2(q) - entropy_rows(p))).sum())
    tv = float((w * 0.5 * np.abs(p - 1.0 / q).sum(axis=1)).sum())
    worst = float(np.abs(p - 1.0 / q).max()) if p.size else 0.0
    maxprob = float((w * p.max(axis=1)).sum())
    return {"info_bits": info, "tv": tv, "worst_bias": worst,
            "mean_max_prob": maxprob}


def distortion(J: Joint, base: int, read, mask) -> float:
    """max over cylinders C on `read` of |rho(C)/lambda(C) - 1|, where rho is
    lambda conditioned on mask."""
    lam = J.table(base, read, [])[:, 0]
    rho = J.table(base, read, [], mask)[:, 0]
    lam = lam / lam.sum()
    rho = rho / rho.sum()
    live = lam > 0
    return float(np.abs(rho[live] / lam[live] - 1).max())


# ----- random full-rank matrices over Z/p --------------------------------
def rank_mod(mat, p: int) -> int:
    m = [list(int(x) % p for x in row) for row in mat]
    rank, cols = 0, len(m[0]) if m else 0
    for c in range(cols):
        piv = next((r for r in range(rank, len(m)) if m[r][c]), None)
        if piv is None:
            continue
        m[rank], m[piv] = m[piv], m[rank]
        inv = pow(m[rank][c], -1, p)
        m[rank] = [(x * inv) % p for x in m[rank]]
        for r in range(len(m)):
            if r != rank and m[r][c]:
                f = m[r][c]
                m[r] = [(a - f * b) % p for a, b in zip(m[r], m[rank])]
        rank += 1
    return rank


def random_matrix(rng, r: int, w: int, p: int, finest_full_rank=True):
    """Random r x w matrix over Z/p; columns are ordered coarse -> fine.
    If finest_full_rank, the last r columns form an invertible block."""
    while True:
        B = rng.integers(0, p, size=(r, w))
        if finest_full_rank:
            if rank_mod(B[:, w - r:], p) == r:
                return B
        elif rank_mod(B, p) == r:
            return B
