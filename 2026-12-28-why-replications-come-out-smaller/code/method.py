"""Shares, ranges and the test on successful replications. The definitions and proofs are in ../paper.tex.

A table of pairs has one row per pair and the columns
  paper   group of dependent pairs, usually the original paper
  x, sx   estimate and standard error of the original, signed so that x > 0
  y, sy   estimate and standard error of the replication, positive in the direction of the original
  bar     the original counts as significant if x >= bar * sx
  known   False if the direction of the replication is not known; y is then its absolute value
"""
import numpy as np
from scipy.optimize import minimize_scalar
from scipy.special import ndtr, owens_t
from scipy.stats import binom, norm, t as student

Z = norm.isf(0.025)  # the bar of a replication: 5% level, two-sided


def significant(d, bar=None):
    """The pairs whose original clears the bar (its own, or a stricter one given in standard errors)."""
    c = d.bar if bar is None else np.maximum(d.bar, bar)
    return d.assign(bar=c)[d.x >= c * d.sx]


def weights(d, by_pair=False):
    """One weight for each paper, shared by its pairs, or one weight for each pair. They sum to one."""
    w = np.ones(len(d)) if by_pair else 1 / d.groupby("paper").paper.transform("size").to_numpy(float)
    return w / w.sum()


def mean_se(d, w, v):
    """Standard error of the weighted mean of v, with papers as independent groups."""
    e = d.assign(e=w * (v - np.sum(w * v))).groupby("paper").e.sum()
    n = len(e)
    return np.sqrt(n / (n - 1) * np.sum(e**2)) if n > 1 else np.nan


# Shares of all pairs ------------------------------------------------------------------------------

def curve(theta, rho, c, b=Z):
    """Probabilities (success, smaller replication) given a significant original, for the true effect
    theta. The original has standard error 1 and bar c, the replication rho and bar b * rho."""
    plus, minus = c - theta, c + theta
    a = ndtr(-plus) + ndtr(-minus)
    r = (ndtr(-plus) * ndtr(theta / rho - b) + ndtr(-minus) * ndtr(-theta / rho - b)) / a
    s = 0.5 + (owens_t(plus, 1 / rho) + owens_t(minus, 1 / rho)) / a
    return r, s


def share_range(rho, c, w, R):
    """Smallest and largest expected share of smaller replications when the expected share of successes
    is R, whatever the true effects are."""
    keys = np.column_stack([np.round(np.log(rho) / 0.02) * 0.02, np.round(c, 2)])
    keys, where = np.unique(keys, axis=0, return_inverse=True)
    w = np.bincount(where.ravel(), w)
    curves = []
    for (log_rho, bar), v in zip(keys, w):
        p = np.exp(log_rho)
        theta = np.linspace(0, bar + 6 + 6 * max(p, 1), 400)
        curves.append((v, *curve(theta, p, bar)))
    v = np.array([k[0] for k in curves])
    r = np.array([k[1] for k in curves])
    s = np.array([k[2] for k in curves])
    top = lambda m: np.sum(v * np.max(s + m * (r - R), axis=1))
    bottom = lambda m: -np.sum(v * np.min(s + m * (r - R), axis=1))
    solve = lambda f: minimize_scalar(f, bounds=(-20, 20), method="bounded", options={"xatol": 1e-6}).fun
    return -solve(bottom), solve(top)


def shares(d, by_pair=False):
    """Shares of successful and of smaller replications against 1 - R/2 and the possible range.
    A pair of unknown direction counts as smaller only if its absolute value is, and never as a success."""
    d = significant(d)
    w = weights(d, by_pair)
    success = (d.known & (d.y >= Z * d.sy)).to_numpy(float)
    smaller = (d.y < d.x).to_numpy(float)
    R, S = np.sum(w * success), np.sum(w * smaller)
    rho, c = (d.sy / d.sx).to_numpy(), d.bar.to_numpy()
    low, high = share_range(rho, c, w, R)
    step = 0.02 if R < 0.9 else -0.02
    slope = (share_range(rho, c, w, R + step)[1] - high) / step
    return dict(pairs=len(d), papers=d.paper.nunique(), success=R, success_se=mean_se(d, w, success),
                smaller=S, smaller_se=mean_se(d, w, smaller), formula=1 - R / 2,
                excess=S - (1 - R / 2), excess_se=mean_se(d, w, smaller + success / 2),
                low=low, high=high, above=S - high, above_se=mean_se(d, w, smaller - slope * success))


# Successful replications only ---------------------------------------------------------------------

def success_parts(d):
    """For each pair, the probabilities that the replication, with noise added until it is as imprecise
    as the original, (i) clears the bar of the original and is smaller, (ii) is at least as large."""
    s = np.sqrt(np.maximum(d.sx**2 - d.sy**2, 0)).to_numpy()
    x, a = d.x.to_numpy(), (d.bar * d.sx).to_numpy()

    def above(level, y):
        with np.errstate(divide="ignore", invalid="ignore"):
            return np.where(s > 0, ndtr((y - level) / np.where(s > 0, s, 1)), y >= level)

    def parts(y):
        return above(a, y) - above(x, y), above(x, y)

    y, known = d.y.to_numpy(), d.known.to_numpy()
    small, large = parts(y)
    small_, large_ = parts(-y)
    other = ~known & (small_ - large_ < small - large)  # unknown direction: the less favourable one
    return np.where(other, small_, small), np.where(other, large_, large)


def test_successes(d, bar=None, by_pair=False, draws=1000, seed=1):
    """Test that half of the successful replications are smaller, at equal precision.
    Uses the pairs whose replication is at least as precise as the original."""
    d = significant(d, bar)
    d = d[d.sy <= d.sx * (1 + 1e-9)]
    if len(d) == 0:
        return dict(pairs=0, papers=0)
    w = weights(d, by_pair)
    small, large = success_parts(d)
    total = np.sum(w * (small + large))
    clear = d[d.known & (d.y >= d.bar * d.sx)]
    out = dict(pairs=len(d), papers=d.paper.nunique(), successes=np.sum(small + large), clear=len(clear), clear_papers=clear.paper.nunique())
    if total > 0:
        q = np.sum(w * small) / total
        se = mean_se(d, w, small - q * (small + large)) / total
        n = d.paper.nunique()
        k = student.ppf(0.975, max(n - 1, 1))
        se0 = mean_se(d, w, small - large)
        out.update(share=q, low=max(q - k * se, 0), high=min(q + k * se, 1),
                   t=np.sum(w * (small - large)) / se0 if se0 > 0 else np.nan)
        out["p"] = student.sf(out["t"], max(n - 1, 1))
        if draws:
            out["exact"], out["exact_papers"] = exact(d, draws, seed)
    return out


def exact(d, draws, seed):
    """One pair for each paper, noise drawn, and the sign test: twice the median p value over many draws,
    which is a valid p value. Also the median number of papers that enter the sign test."""
    rng = np.random.default_rng(seed)
    paper = d.paper.astype("category").cat.codes.to_numpy()
    x, y, a = d.x.to_numpy(), np.where(d.known, d.y, 0), (d.bar * d.sx).to_numpy()
    s = np.sqrt(np.maximum(d.sx**2 - d.sy**2, 0)).to_numpy()
    p, n = np.empty(draws), np.empty(draws)
    for i in range(draws):
        order = rng.permutation(len(d))
        pick = order[np.unique(paper[order], return_index=True)[1]]
        z = y[pick] + s[pick] * rng.standard_normal(len(pick))
        ok = z >= a[pick]
        n[i] = ok.sum()
        p[i] = binom.sf(np.sum(z[ok] < x[pick][ok]) - 1, n[i], 0.5)
    return min(1.0, 2 * np.median(p)), int(np.median(n))
