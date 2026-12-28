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


def ratio(d, w, a, b):
    """Weighted mean of a over weighted mean of b, with a 95% interval for independent papers."""
    r = np.sum(w * a) / np.sum(w * b)
    k = student.ppf(0.975, d.paper.nunique() - 1) * m.mean_se(d, w, a - r * b) / np.sum(w * b)
    return r, r - k, r + k


def edge(u, width=1.0):
    """Kernel that estimates a density at zero from the values between 0 and `width`, without error if the density is
    a quadratic function there."""
    u = u / width
    return np.where((u >= 0) & (u <= 1), 9 - 36 * u + 30 * u**2, 0) / width


def corrected(d, bar=None, width=1.0):
    """The pairs with a significant original, and what each adds to the mean of the true effects of the originals.
    If originals are selected by the bar alone, their mean exceeds the mean of their true effects by the square of the
    standard error times the density of the published estimates at the bar (see the paper). This needs the standard
    error of the original itself, which is in the column `own` where the main test uses another one."""
    d = m.significant(d.assign(sx=d.own) if "own" in d else d, bar)
    return d, (d.x - d.sx * edge(d.x / d.sx - d.bar, width)).to_numpy()


def means(d, bar=None, width=1.0, by_pair=False, group=None):
    """Mean estimates of all pairs, successful or not: the ratio of the mean replication to the mean original, the
    ratio to expect if both have the same true effects, and the ratio of the two, which estimates the ratio of the
    mean true effects. The intervals treat papers as independent, or the groups that `group` gives."""
    d, true = corrected(d, bar, width)
    w = m.weights(d, by_pair)
    g = d if group is None else d.assign(paper=group(d))
    x, y = d.x.to_numpy(), d.y.to_numpy()
    out = {}
    for name, a, b in (("observed_ratio", y, x), ("selection_ratio", true, x), ("mean_factor", y, true)):
        out[name], out[name + "_low"], out[name + "_high"] = ratio(g, w, a, b)
    return out


def by_outcome(d, bar=None):
    """The ratios of `means` for the pairs whose replication succeeds and for those whose replication fails. Given
    the true effects, success does not depend on the size of the original, so the correction for its selection stays
    the same. The replications of each group are themselves selected by their own bar, from below or from above, and
    are corrected in the same way. `failed_part` is the part of the difference between the mean true effects that is in
    the failed pairs."""
    d, true = corrected(d, bar)
    w = m.weights(d)
    x, z, sy = d.x.to_numpy(), (d.y / d.sy).to_numpy(), d.sy.to_numpy()
    success = z >= m.Z
    y = sy * (z - np.where(success, edge(z - m.Z), -edge(m.Z - z)))
    gap = true - y
    out = {}
    for name, a, b in (("success_selection", success * true, success * x), ("success_true", success * y, success * true),
                       ("failed_true", ~success * y, ~success * true), ("failed_part", ~success * gap, gap)):
        out[name], out[name + "_low"], out[name + "_high"] = ratio(d, w, a, b)
    return out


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


def periods(d):
    """The share for the four quarters of the pairs in the test, by the year of the original."""
    k = m.significant(d)
    k = k[k.sy <= k.sx * (1 + 1e-9)]
    out = {}
    for i, (years, q) in enumerate(k.groupby(pd.qcut(k.year, 4)), 1):
        r = m.test_successes(q, draws=0)
        out |= {f"quarter{i}_last": q.year.max(), f"quarter{i}_share": r["share"], f"quarter{i}_share_low": r["low"], f"quarter{i}_share_high": r["high"]}
    return out


def small_samples(effects=(1, 2, 4), size=200_000):
    """Ratio of the means in simulated studies with the numbers of observations of the cancer biology project. The
    originals are selected by a t test, and both studies of a pair have the same true effect, drawn from an exponential
    distribution. Standardized mean differences from so few observations are too large on average."""
    rng = np.random.default_rng(6)
    n = pd.read_csv(s.RAW / "cancer.csv")[["origN", "repN"]].dropna().to_numpy(int)
    n = n[(n >= 4).all(axis=1)]
    out = []
    for mean in effects:
        effect, (n1, n2) = rng.exponential(mean, size), n[rng.integers(len(n), size=size)].T
        d = []
        for g in (n1 // 2, n2 // 2):
            t = (effect * np.sqrt(g / 2) + rng.normal(size=size)) / np.sqrt(rng.chisquare(2 * g - 2) / (2 * g - 2))
            d.append(t * np.sqrt(2 / g))
        ok = np.abs(d[0] * np.sqrt((n1 // 2) / 2)) >= student.isf(0.025, 2 * (n1 // 2) - 2)
        x, y = (s.stable(k[ok], 1)[0] for k in d)
        out.append(np.sum(y * np.sign(x)) / np.sum(np.abs(x)))
    return dict(simulated_ratio_low=min(out), simulated_ratio_high=max(out))


def in_units(d):
    """Both estimates in units of the standard error of the original."""
    return d.assign(y=d.y / d.sx, sy=d.sy / d.sx, x=d.x / d.sx, sx=1.0)


def main():
    rows = []
    for name, kind, d in analysis.groups():
        if kind == "check":
            continue
        genetics, pooled, trials = name == "Genetics", name.startswith("Social and medical"), name == "Clinical trials"
        z = in_units(d) if genetics else d  # traits have different units
        study = (lambda d: d.study) if genetics else None
        row = dict(name=name) | means(z, group=study) | factor(d) | capped(d, 5)
        row |= {f"mean_factor_width{k}": means(z, width=k)["mean_factor"] for k in (0.5, 2)}
        if len(d) < 1500:
            row |= without_one(d)
        for p in analysis.BARS[1:]:
            row |= {f"{k}.bar{p:g}": v for k, v in means(analysis.at_level(name, z, p), group=study).items()}
        if pooled:
            row |= by_outcome(d)
            for p in analysis.BARS[1:]:
                row |= {f"{k}.bar{p:g}": v for k, v in factor(analysis.at_level(name, d, p)).items()}
            row |= {"connected_" + k: v for k, v in (grouped(d, connected) | means(d, group=connected)).items()}
            row |= {"by_pair_" + k: v for k, v in means(d, by_pair=True).items()} | {"units_" + k: v for k, v in means(in_units(d)).items()}
            for c in (4, 3):
                row |= {k.replace("capped", f"capped{c}"): v for k, v in capped(d, c).items()}
        if genetics:
            row |= {"study_" + k: v for k, v in grouped(d, study).items()}
            strict = z.bar >= norm.isf(5.1e-7 / 2)  # thresholds up to 5e-7
            for k, v in (("strict", z[strict]), ("lenient", z[~strict])):
                row |= {f"{k}_{a}": b for a, b in means(v, group=study).items()} | {f"{k}_studies": m.significant(v).study.nunique()}
        if trials:
            row |= periods(d)
        if kind == "follow-up":
            row |= in_random_order(s.trials if trials else s.ecology)
        if name.startswith("Cancer"):
            row |= small_samples()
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
    o = s.observatory()
    d = pd.concat([f[~f.ratio], c, o[o.signed & ~o.ratio]])
    row = dict(name="Pooled, without odds, hazard and risk ratios")
    for p in analysis.BARS:
        r = m.test_successes(d, norm.isf(p / 2), draws=0)
        row |= {k + ("" if p == 0.05 else f".bar{p:g}"): r[v] for k, v in (("share", "share"), ("share_low", "low"), ("share_high", "high"), ("p", "p"))}
    rows.append(row | factor(d) | means(d))
    r = m.test_successes(f.assign(y=f.coded), draws=0)
    rows.append(dict(name="Replication Database, signs as coded", share=r["share"], share_low=r["low"], share_high=r["high"], p=r["p"]))
    r = pd.DataFrame(rows).set_index("name")
    r.to_csv(s.HERE.parent / "data" / "extra.csv", float_format="%.6g")
    print(r.T.round(3).to_string())


if __name__ == "__main__":
    main()
