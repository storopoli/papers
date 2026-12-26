"""The normal comparison curve of Figure 1.

X, Y independent standard normal, admitted when X + Y > c. With z = c / sqrt(2),
lam = phi(z) / (1 - Phi(z)) and delta = lam * (lam - z), the correlation among the admitted is
-delta / (2 - delta) and the share rejected is Phi(z). Writes data/gaussian.csv and compares
the formula with a simulation. Run: python3 gaussian.py  (standard library only)
"""

import csv
import random
from math import sqrt
from pathlib import Path
from statistics import NormalDist, correlation

N = NormalDist()


def corr(r):
    z = N.inv_cdf(r)
    lam = N.pdf(z) / (1 - r)
    delta = lam * (lam - z)
    return -delta / (2 - delta)


def simulate(r, n=1_000_000, seed=20261222):
    rng = random.Random(seed)
    c = sqrt(2) * N.inv_cdf(r)
    pairs = [(x, y) for x, y in ((rng.gauss(0, 1), rng.gauss(0, 1)) for _ in range(n)) if x + y > c]
    return correlation(*zip(*pairs)), len(pairs)


if __name__ == "__main__":
    out = Path(__file__).resolve().parent.parent / "data" / "gaussian.csv"
    grid = [0.0005, 0.001, 0.0025, 0.005] + [k / 100 for k in range(1, 100)]
    with out.open("w", newline="") as fh:
        wr = csv.writer(fh, lineterminator="\n")
        wr.writerow(["rejected", "worst_case", "gaussian"])
        for r in grid:
            wr.writerow([f"{r:g}", f"{sqrt(r):.5f}", f"{-corr(r):.5f}"])
    for r in (0.01, 0.05, 0.10, 0.25, 0.50):
        s, n = simulate(r)
        print(f"rejected {r:.2f}: bound {sqrt(r):.3f}, normal traits {corr(r):+.4f}, "
              f"simulated {s:+.4f} (standard error about {1 / sqrt(n):.4f})")
