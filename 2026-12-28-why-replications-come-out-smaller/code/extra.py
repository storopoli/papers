"""Analyses added after the data were seen (see the end of ANALYSIS.md). Writes ../data/extra.csv."""
import numpy as np
import pandas as pd
from scipy.special import ndtr
from scipy.stats import t as student

import analysis
import method as m
import sources as s


def factor(d, step=0.01):
    """If every true effect in the replications is `f` times the one in the original, then y / f and x are
    interchangeable, and the test of method.py holds for them. Returns the factor whose test statistic is
    zero, the one closest to 1 if there are several, and the interval of factors around it that the test
    does not reject at the 5% level, two-sided."""
    d = m.significant(d)
    grid = np.arange(0.3, 2 + step / 2, step)
    value, limit = np.full(len(grid), np.nan), np.full(len(grid), np.nan)
    for i, f in enumerate(grid):
        r = m.test_successes(d.assign(y=d.y / f, sy=d.sy / f), draws=0)
        if r.get("clear_papers", 0) >= 5:
            value[i], limit[i] = r["t"], student.ppf(0.975, r["papers"] - 1)
    cross = [i for i in range(len(grid) - 1) if value[i] * value[i + 1] <= 0]
    if not cross:
        return dict(factor=np.nan)
    i = min(cross, key=lambda k: abs(grid[k] - 1))
    est = grid[i] + step * value[i] / (value[i] - value[i + 1]) if value[i] != value[i + 1] else grid[i]
    ok = np.abs(value) < limit
    a, b = i, i + 1
    while a > 0 and ok[a - 1]:
        a -= 1
    while b < len(grid) - 1 and ok[b + 1]:
        b += 1
    return dict(factor=est, factor_low=grid[a], factor_high=grid[b])


def observed_ratio(d):
    """Weighted mean of the replication estimates divided by that of the originals."""
    d = m.significant(d)
    w = m.weights(d)
    return np.sum(w * d.y) / np.sum(w * d.x)


def largest_share(rho, c, b=m.Z):
    """Largest probability, over all true effects, that a successful replication is smaller, for a replication
    whose standard error is rho times that of the original."""
    theta = np.linspace(0, c + 6 + 6 * max(rho, 1), 300)[:, None]
    node, weight = np.polynomial.legendre.leggauss(300)

    def both(sign):  # x above c, y above its bar, and y < x
        low, high = np.maximum(c, sign * theta - 9), np.maximum(c, sign * theta + 9)
        x = (high + low) / 2 + (high - low) / 2 * node
        phi = np.exp(-((x - sign * theta) ** 2) / 2) / np.sqrt(2 * np.pi)
        less = np.maximum(ndtr((x - sign * theta) / rho) - ndtr(b - sign * theta / rho), 0)
        return np.sum((high - low) / 2 * weight * phi * less, axis=1)

    success = ndtr(theta - c) * ndtr(theta / rho - b) + ndtr(-theta - c) * ndtr(-theta / rho - b)
    return np.max((both(1) + both(-1)) / success[:, 0])


def worst_case(d, draws=2000, seed=1):
    """All successful replications, whatever their precision. One pair for each paper is drawn, and the number of smaller
    replications is compared with the largest one that selection allows. Twice the median p value."""
    d = m.significant(d)
    d = d[d.known & (d.y >= m.Z * d.sy)].reset_index(drop=True)
    q = np.array([largest_share(r, c) for r, c in zip(d.sy / d.sx, d.bar)])
    small, papers = (d.y < d.x).to_numpy(), [g.index.to_numpy() for _, g in d.groupby("paper")]
    rng = np.random.default_rng(seed)
    p = []
    for _ in range(draws):
        k = np.array([rng.choice(g) for g in papers])
        dist = np.array([1.0])
        for a in q[k]:
            dist = np.convolve(dist, [1 - a, a])
        p.append(dist[small[k].sum():].sum())
    return dict(all_successes=len(d), all_smaller=int(small.sum()), all_success_papers=len(papers),
                expected_at_most=np.mean(q), worst_p=min(1.0, 2 * np.median(p)))


def without_one(d):
    """Smallest and largest share when one paper is left out."""
    k = m.significant(d)
    k = k[k.sy <= k.sx]
    top = k[k.y >= k.bar * k.sx].paper.unique()
    r = [m.test_successes(k[k.paper != p], draws=0).get("share", np.nan) for p in top]
    return dict(share_without_one_low=np.nanmin(r), share_without_one_high=np.nanmax(r))


if __name__ == "__main__":
    rows = []
    for name, kind, d in analysis.groups():
        if kind != "check":
            row = dict(name=name, observed_ratio=observed_ratio(d)) | factor(d)
            row |= worst_case(d, 2000 if name.startswith("Cancer") else 100)
            if len(d) < 1500:
                row |= without_one(d)
            rows.append(row)
    r = pd.DataFrame(rows)
    r.to_csv(s.HERE.parent / "data" / "extra.csv", index=False, float_format="%.6g")
    print(r.round(3).to_string(index=False))
