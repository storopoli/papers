"""Analyses added after the data were seen (see the end of ANALYSIS.md). Writes ../data/extra.csv."""
import numpy as np
import pandas as pd
from scipy.sparse import coo_array
from scipy.sparse.csgraph import connected_components
from scipy.stats import norm, t as student

import analysis
import method as m
import sources as s


def factor(d, bar=None, step=0.01):
    """If every true effect in the replications is `f` times the one in the original, then y / f and x are
    interchangeable, and the test of method.py holds for them. Returns the factor whose test statistic is
    zero, the one closest to 1 if there are several, and the interval of factors around it that the test
    does not reject at the 5% level, two-sided."""
    d = m.significant(d, bar)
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


def means(d, width=1.0):
    """Mean estimates of all pairs, successful or not. If originals are selected by the bar alone, their mean
    exceeds the mean of their true effects by the square of the standard error times the density of the published
    estimates at the bar (see the paper). The density is estimated from the estimates less than `width` standard
    errors above the bar, with weights that leave no error if it is a quadratic function there. Returns the ratio
    of the mean replication to the mean original, the ratio to expect if both have the same true effects, and the
    ratio of the two, which estimates the ratio of the mean true effects, with a 95% interval."""
    d = m.significant(d)
    w = m.weights(d)
    x, y, sx = d.x.to_numpy(), d.y.to_numpy(), d.sx.to_numpy()
    u = (x / sx - d.bar.to_numpy()) / width
    true = x - sx * np.where(u <= 1, 9 - 36 * u + 30 * u**2, 0) / width
    ratio = np.sum(w * y) / np.sum(w * true)
    se = m.mean_se(d, w, y - ratio * true) / np.sum(w * true)
    k = student.ppf(0.975, d.paper.nunique() - 1)
    return dict(observed_ratio=np.sum(w * y) / np.sum(w * x), selection_ratio=np.sum(w * true) / np.sum(w * x),
                mean_factor=ratio, mean_factor_low=ratio - k * se, mean_factor_high=ratio + k * se)


def capped(d, cap):
    """The share of smaller replications among the pairs in which both estimates are above the bar and below `cap`
    standard errors of the original. It is one half under selection alone also if the size of the replication was
    planned from the estimate of the original, as long as every original below the cap got a replication that is at
    least as precise."""
    d = m.significant(d)
    d = d[(d.sy <= d.sx * (1 + 1e-9)) & (d.x <= cap * d.sx)]
    w = m.weights(d)
    small, large = m.success_parts(d)
    large = large - m.success_parts(d.assign(x=cap * d.sx))[1]  # the part above the cap
    q = np.sum(w * small) / np.sum(w * (small + large))
    se = m.mean_se(d, w, small - q * (small + large)) / np.sum(w * (small + large))
    return dict(capped=q, capped_low=q - 1.96 * se, capped_high=q + 1.96 * se)


def without_one(d):
    """Smallest and largest share when one paper is left out."""
    k = m.significant(d)
    k = k[k.sy <= k.sx]
    top = k[k.y >= k.bar * k.sx].paper.unique()
    r = [m.test_successes(k[k.paper != p], draws=0).get("share", np.nan) for p in top]
    return dict(without_one_low=np.nanmin(r), without_one_high=np.nanmax(r))


def grouped(d, group):
    """The main test with the weights of the papers and with standard errors for other groups of dependent pairs."""
    d = m.significant(d)
    d = d[d.sy <= d.sx * (1 + 1e-9)]
    w = m.weights(d)
    small, large = m.success_parts(d)
    total = np.sum(w * (small + large))
    q = np.sum(w * small) / total
    g = d.assign(paper=group(d))
    k = student.ppf(0.975, g.paper.nunique() - 1)
    se = m.mean_se(g, w, small - q * (small + large)) / total
    stat = np.sum(w * (small - large)) / m.mean_se(g, w, small - large)
    return dict(share=q, share_low=q - k * se, share_high=q + k * se, p=student.sf(stat, g.paper.nunique() - 1))


def connected(d):
    """Pairs that share an original paper or a report of replications, directly or through other pairs."""
    a, b = (pd.factorize(v)[0] for v in (d.paper, d.report.fillna("in " + d.paper)))
    n = a.max() + 1
    links = coo_array((np.ones(len(d)), (a, n + b)), shape=(n + b.max() + 1,) * 2)
    return connected_components(links, directed=False)[1][a]


def in_random_order(source, draws=200):
    """Follow-up studies: the results when studies of the same year are in random order, and when the years are
    permuted within each meta-analysis, so that the later study is later by chance only."""
    rng, out = np.random.default_rng(5), {}
    for name, shuffle in (("ties", False), ("shuffled", True)):
        r = []
        for _ in range(draws):
            d = source(rng, shuffle)
            a = m.significant(d)
            w = m.weights(a)
            r.append((m.test_successes(d, draws=0)["share"], np.sum(w * a.y) / np.sum(w * a.x), np.sum(w * (a.y < a.x)), np.sum(w * (a.y >= m.Z * a.sy))))
        for k, v in zip(("share", "ratio", "smaller", "success"), np.transpose(r)):
            out[f"{name}_{k}"], out[f"{name}_{k}_low"], out[f"{name}_{k}_high"] = v.mean(), *np.quantile(v, (0.025, 0.975))
    return out


def main():
    rows = []
    for name, kind, d in analysis.groups():
        if kind == "check":
            continue
        z = d.assign(y=d.y / d.sx, sy=d.sy / d.sx, x=d.x / d.sx, sx=1.0) if name == "Genetics" else d  # traits have different units
        row = dict(name=name) | means(z) | factor(d) | capped(d, 5)
        row |= {f"mean_factor_width{k}": means(z, k)["mean_factor"] for k in (0.5, 2)}
        if len(d) < 1500:
            row |= without_one(d)
        if name.startswith("Social and medical"):
            for p in (0.01, 0.005, 0.001):
                row |= {f"{k}.bar{p:g}": v for k, v in factor(d, norm.isf(p / 2)).items()}
            row |= {"connected_" + k: v for k, v in grouped(d, connected).items()}
            for c in (4, 3):
                row |= {f"{k}{c}": v for k, v in capped(d, c).items()}
        if name == "Genetics":
            row |= {"study_" + k: v for k, v in grouped(d, lambda d: d.study).items()}
        if kind == "follow-up":
            row |= in_random_order(s.trials if name == "Clinical trials" else s.ecology)
        rows.append(row)
    # Other rules for what is in two databases, and the signs as they are in the Replication Database
    f, c = s.database(), s.score()
    f = f[f.signed]
    for rule in ("plan", "pair", "report"):
        o = s.observatory(rule)
        o = o[o.signed]
        for name, d in ((f"Observatory, overlap by {rule}", o), (f"Pooled, overlap by {rule}", pd.concat([f, c, o]))):
            r = m.test_successes(d, draws=0)
            rows.append(dict(name=name, share=r["share"], share_low=r["low"], share_high=r["high"], p=r["p"]) | factor(d))
    r = m.test_successes(f.assign(y=f.coded), draws=0)
    rows.append(dict(name="Replication Database, signs as coded", share=r["share"], share_low=r["low"], share_high=r["high"], p=r["p"]))
    r = pd.DataFrame(rows).set_index("name")
    r.to_csv(s.HERE.parent / "data" / "extra.csv", float_format="%.6g")
    print(r.T.round(3).to_string())


if __name__ == "__main__":
    main()
