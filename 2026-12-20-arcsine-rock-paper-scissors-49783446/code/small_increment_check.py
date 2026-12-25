"""Check the lemma on one small increment in notes/level-inequality-routes.tex.

For random vectors z with at most six entries, compare N_A(z, eps) - N_A(z, -eps) with
#{P^+ - T^+ = 1} - #{P^+ - T^+ = -1}, counted over all orderings.
Run with:  python3 small_increment_check.py   (needs numpy)
"""
import itertools
from collections import Counter

import numpy as np

rng = np.random.default_rng(1)


def margins(z):
    """P^+ - T^+ for every ordering of z."""
    perms = np.array(list(itertools.permutations(z)))
    sums = np.cumsum(perms, axis=1)
    pos = (sums > 0).sum(1)
    top = np.where(sums.max(1) > 0, sums.argmax(1) + 1, 0)
    return pos - top


bad, negative = 0, 0
for _ in range(600):
    m = int(rng.integers(2, 7))
    z = rng.normal(size=m) * np.exp(rng.integers(0, 2) * rng.normal(size=m)) + rng.integers(0, 2) * rng.normal()
    cnt = Counter(margins(z).tolist())
    jump = int(np.sign(margins(np.append(z, 1e-9))).sum() - np.sign(margins(np.append(z, -1e-9))).sum())
    bad += jump != cnt[1] - cnt[-1]
    negative += cnt[1] < cnt[-1]
print(f"{'ok  ' if bad == 0 else 'FAIL'} small-increment identity: {bad} failures in 600 vectors;"
      f" #(P-T=1) < #(P-T=-1) in {negative} of them")
raise SystemExit(0 if bad == 0 else 1)
