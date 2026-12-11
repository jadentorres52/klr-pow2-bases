# Exact cross-base experiments (bases 2 and 3)

Requires Python 3 with numpy. Each script writes JSON to `out/` and prints a summary.

| script | experiment | runtime (2 cores) |
|---|---|---|
| `crossbase.py` | exact joint law of binary digits 1..N and ternary digits 1..M (library) | — |
| `e1_prefix.py` | prefix-reader profile, both directions, vs. coarse-side bound | ~70 s |
| `e2_two_sided.py` | reads on both sides of the band vs. r·2^{1−g} + 2^{1−g′} | ~12 s |
| `e3_leakage.py` | coarse-digit leakage (E3) and syndrome equidistribution (E4) | ~10 s |
| `e4b_spread_skips.py` | equidistribution for every skip set ⊂ {1..7} | ~15 s |
| `e5_syndrome_spread.py` | leaked-digit bets across all syndromes | ~6 s |
| `e6_strategies.py` | reading orders vs. a sparse candidate list (binary candidates) | ~60 s |
| `e6b_strategies_dirB.py` | the same with Z/3 candidates and binary readers | ~120 s |

Run from this directory: `python3 e1_prefix.py`, and so on. Findings are in `docs/independent-phase2.md`.
