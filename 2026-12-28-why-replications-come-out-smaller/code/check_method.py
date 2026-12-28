"""Checks method.py and extra.py on simulated pairs, where the answer is known. Takes about two minutes.
Writes the numbers that the paper quotes to ../data/simulations.csv."""
import numpy as np
import pandas as pd
from scipy.stats import norm

import extra
import method as m
import sources

rng = np.random.default_rng(3)
quoted = {}


def world(papers, shrink=1.0, best_of=1, ratio=(0.3, 1.0), per_paper=3, spread=0.15, vanish=0.0, varied=False, planned=None, blur=0.0):
    """Pairs with random true effects. The effect of the replication is `shrink` times the original one, or
    zero for a share `vanish` of the pairs. If `varied`, the factor of each pair is uniform between 0 and twice `shrink`.
    The original is the best of `best_of` attempts. True effects vary with standard deviation `spread` from study to
    study. With `planned`, the size of the replication gives 90% power to detect this fraction of the estimate of the
    original. With `blur`, the bar that the original cleared is ours times a random factor with this standard deviation
    on the log scale. The columns `mx` and `my` are the true effects of the two studies."""
    n = papers * per_paper
    paper = np.repeat(np.arange(papers), per_paper)
    sx = rng.uniform(0.1, 0.4, n)
    centre = rng.exponential(0.3, papers)[paper]
    effects = centre + rng.normal(0, spread, (best_of, n))
    attempts = effects + sx * rng.normal(size=(best_of, n))
    best = np.argmax(attempts, axis=0)
    x, mx = (k[best, np.arange(n)] for k in (attempts, effects))
    sy = sx * rng.uniform(*ratio, n) if planned is None else planned * np.abs(x) / (m.Z + 1.2816)
    factor = shrink * (rng.random(n) >= vanish) * (rng.uniform(0, 2, n) if varied else 1)
    my = factor * (centre + rng.normal(0, spread, n))
    y = my + sy * rng.normal(size=n)
    d = pd.DataFrame(dict(paper=paper, x=np.abs(x), sx=sx, y=y * np.sign(x), sy=sy, bar=m.Z, known=True, mx=mx * np.sign(x), my=my * np.sign(x)))
    return d[d.x >= m.Z * d.sx * np.exp(blur * rng.normal(size=n))] if blur else d


def reject(repeats, **k):
    r = [m.test_successes(world(**k), draws=60) for _ in range(repeats)]
    r = pd.DataFrame(r)
    return (r.p < 0.05).mean(), (r.exact < 0.05).mean(), r.share.mean(), ((r.low < 0.5) & (r.high > 0.5)).mean()


# 1. The curves agree with a simulation, also for different bars.
for theta, rho, c in ((0.7, 0.6, m.Z), (2.0, 1.7, m.Z), (1.5, 0.8, 3.0)):
    x, y = theta + rng.normal(size=4_000_000), theta + rho * rng.normal(size=4_000_000)
    k = np.abs(x) >= c
    x, y = np.abs(x[k]), (y * np.sign(x))[k]
    got, want = m.curve(theta, rho, c), (np.mean(y >= m.Z * rho), np.mean(y < x))
    print(f"curve {theta, rho, round(c, 2)}: formula {np.round(got, 4)}, simulation {np.round(want, 4)}")
    assert np.allclose(got, want, atol=6 * 0.5 / np.sqrt(k.sum()))

# 2. With equal precision the range is the formula 1 - R/2.
low, high = m.share_range(np.ones(5), np.full(5, m.Z), np.full(5, 0.2), 0.4)
print("range at equal precision and R = 0.4:", low, high)
assert abs(low - 0.8) < 1e-4 and abs(high - 0.8) < 1e-4

# 3. The observed shares of a large simulated field lie in the range.
for ratio in ((0.3, 1.0), (1.0, 2.5), (0.4, 2.0)):
    s = m.shares(world(40_000, ratio=ratio))
    print(f"precision ratios {ratio}: smaller {s['smaller']:.3f}, range {s['low']:.3f} to {s['high']:.3f}, formula {s['formula']:.3f}")
    assert s["low"] - 0.01 < s["smaller"] < s["high"] + 0.01

# 4. The test keeps its level when only significance is selected, and finds real shrinkage.
for name, k in (("selection only, 200 papers", dict(papers=200)), ("selection only, 50 papers", dict(papers=50)),
                ("20 papers, about 6 above the bar", dict(papers=20)),
                ("replication effects half as large", dict(papers=200, shrink=0.5)),
                ("original is the best of five", dict(papers=200, best_of=5))):
    a, b, share, cover = reject(1000, **k)
    print(f"{name}: rejected {a:.3f} (t test), {b:.3f} (sign test); mean share {share:.3f}; interval holds 50% in {cover:.3f}")
    if "only" in name:
        assert a < 0.085 and b < 0.05 and cover > 0.91
    if "20 papers" in name:
        assert b < 0.05

# 5. Raw studies with 8 to 20 or 20 to 80 observations in two groups and random true effects, passed through
# the same scales as the data. Only significance is selected, so the share should be one half. With the usual
# standard error of a mean difference, which grows with the estimate, it is not.
def raw_study(effect, n, scale):
    g = n // 2
    t = (effect * np.sqrt(g / 2) + rng.normal(size=len(n))) / np.sqrt(rng.chisquare(2 * g - 2) / (2 * g - 2))
    if scale == "correlation":
        return sources.fisher(t / np.sqrt(t * t + 2 * g - 2), 2 * g)
    d = t * np.sqrt(2 / g)
    se = np.sqrt(2 / g + d * d / (4 * g))
    return sources.stable(d, se) if scale == "mean difference" else (d, se)


for scale in ("correlation", "mean difference", "mean difference, usual standard error"):
    for low, high in ((8, 20), (20, 80)):
        for ratio in (1, 3):
            size = 200_000
            effect, n1 = rng.exponential(0.5, size), rng.integers(low, high, size)
            n2 = (n1 * rng.uniform(1, ratio, size)).astype(int)
            pairs = sources.table("raw", np.arange(size), *raw_study(effect, n1, scale), *raw_study(effect, n2, scale))
            share = m.test_successes(pairs, draws=0)["share"]
            print(f"raw data, {scale}, {low} to {high} observations, replication up to {ratio} times as large: share {share:.3f}")
            if (low, ratio) == (20, 1):
                quoted[f"share, {scale}, same size"] = share
            assert "usual" in scale or abs(share - 0.5) < 0.03


# Raw studies with a binary outcome: two arms, the event rate `base` in the control arm, the same true effect in both
# studies, and originals selected by the usual test. (a) Log odds ratios turned into correlations as in the databases:
# the standard error of a correlation ignores how rare the events are, so the share moves away from one half.
# (b) Differences of probits as in the Cochrane reviews: the standard error depends on the estimate, which disturbs the
# ratio of the mean true effects at the bar of 1.96 and much less at stricter bars.
def binary_study(effect, n, base, link, density):
    g = n // 2
    e = [rng.binomial(g, link(base + k)) + 0.5 for k in (0, effect)]
    q = [k / (g + 1) for k in e]
    return q, [np.sqrt(k * (1 - k) / g) / density(k) for k in q]


logistic, logit = (lambda t: 1 / (1 + np.exp(-t))), (lambda q: np.log(q / (1 - q)))
size, odds, probits = 400_000, [], []
for rate in (0.5, 0.1, 0.05):
    for ratio in (1, 3):
        effect, n1 = rng.exponential(0.4, size), rng.integers(100, 1000, size)
        n2 = (n1 * rng.uniform(1, ratio, size)).astype(int)
        (q, s), (q2, _) = (binary_study(effect, n, logit(rate), logistic, lambda q: q * (1 - q)) for n in (n1, n2))
        a, b = (logit(k[1]) - logit(k[0]) for k in (q, q2))
        ok = np.abs(a) >= m.Z * np.hypot(*s)
        (x, sx), (y, sy) = (sources.fisher(d / np.sqrt(d * d + 4), n) for d, n in ((a * np.sqrt(3) / np.pi, n1), (b * np.sqrt(3) / np.pi, n2)))
        odds.append(m.test_successes(sources.table("odds", np.arange(size)[ok], x[ok], sx[ok], y[ok], sy[ok]), draws=0)["share"])
        print(f"raw data, odds ratios, {rate:.0%} events, replication up to {ratio} times as large: share {odds[-1]:.3f}")
for rate, scale in ((0.2, 0.15), (0.2, 0.3), (0.07, 0.3), (0.5, 0.3)):
    effect, (n1, n2) = rng.exponential(scale, size) * rng.choice([-1, 1], size), np.exp(rng.normal(np.log(100), 1, (2, size))).astype(int) + 10
    (q, s), (q2, s2) = (binary_study(effect, n, norm.ppf(rate), norm.cdf, lambda q: norm.pdf(norm.ppf(q))) for n in (n1, n2))
    a, b = (norm.ppf(k[1]) - norm.ppf(k[0]) for k in (q, q2))
    d = sources.table("probits", np.arange(size), a, np.hypot(*s), b, np.hypot(*s2))
    probits.append([extra.means(d, bar)["mean_factor"] for bar in (None, *(norm.isf(p / 2) for p in (0.01, 0.005, 0.001)))])
    print(f"raw data, probits, {rate:.0%} events, mean effect {scale}: ratio of the mean true effects by bar {np.round(probits[-1], 3)}")
probits = np.array(probits)
quoted |= {"odds ratios, smallest share": min(odds), "odds ratios, largest share": max(odds),
           "probits, largest ratio of the true effects at the main bar": probits[:, 0].max(),
           "probits, largest ratio of the true effects at the strictest bar": probits[:, 3].max()}
assert probits.min() > 0.98 and probits[:, 3].max() < 1.1

# 6. The factor between the true effects is found again, among the successful replications and by the means.
for f in (1.0, 0.88, 0.6):
    r = pd.DataFrame([extra.factor(world(400, shrink=f)) for _ in range(12)])
    print(f"true factor {f}: mean estimate {r.factor.mean():.3f}, interval holds it in {((r.factor_low <= f) & (r.factor_high >= f)).sum()} of {len(r)}")
    assert abs(r.factor.mean() - f) < 0.05
    r = pd.DataFrame([extra.means(world(400, shrink=f, spread=0)) for _ in range(400)])
    cover = ((r.mean_factor_low <= f) & (r.mean_factor_high >= f)).mean()
    print(f"  ratio of the mean true effects: mean estimate {r.mean_factor.mean():.3f}, interval holds it in {cover:.3f}")
    assert abs(r.mean_factor.mean() - f) < 0.03 and cover > 0.9
for name, k in (("selection only", dict(spread=0)), ("true effects vary", dict(spread=0.3)), ("half vanish", dict(spread=0, vanish=0.5)),
                ("factor 0.7", dict(spread=0, shrink=0.7)), ("random factor", dict(spread=0, shrink=0.7, varied=True))):
    d = m.significant(world(150_000, **k))
    got, w, ok, gap = extra.by_outcome(d), m.weights(d), (d.y >= m.Z * d.sy).to_numpy(), d.mx - d.my
    want = {c: np.sum(w * a) / np.sum(w * b) for c, a, b in (("success_selection", ok * d.mx, ok * d.x), ("success_true", ok * d.my, ok * d.mx),
                                                             ("failed_true", ~ok * d.my, ~ok * d.mx), ("failed_part", ~ok * gap, gap))
            if np.any(b)}  # with selection only there is no gap to divide
    print(f"by outcome, {name}: " + ", ".join(f"{c} {got[c]:.2f} (true value {v:.2f})" for c, v in want.items()))
    assert all(abs(got[c] - v) < 0.05 for c, v in want.items())

# 7. Failed replications that are never reported lower the share: little in a realistic mix, more if the
# true effects are weak.
for ratio in ((1, 1), (0.7, 1), (0.3, 1)):
    d = world(100_000, ratio=ratio, per_paper=1)
    every, reported = (m.test_successes(k, draws=0)["share"] for k in (d, d[d.y >= m.Z * d.sy]))
    print(f"precision ratios {ratio}: share {every:.3f}, without the failed replications {reported:.3f}")
    assert abs(reported - every) < 0.015
worst = 0.5
for effect in (0, 0.5, 1, 1.5, 2, 3):
    for ratio in (0.5, 0.7, 0.8, 0.9, 0.95):
        x, y = effect + rng.normal(size=2_000_000), effect + ratio * rng.normal(size=2_000_000)
        d = pd.DataFrame(dict(paper=np.arange(len(x)), x=np.abs(x), sx=1.0, y=y * np.sign(x), sy=ratio, bar=m.Z, known=True))
        d = d[(d.x >= m.Z) & (d.y >= m.Z * ratio)]
        share = m.test_successes(d, draws=0)["share"]
        assert share < 0.51
        worst = min(worst, share)
print(f"without the failed replications, one true effect: smallest share {worst:.3f}")
quoted["share, no failed replication reported, worst case"] = worst

# 8. What moves the share, the factor of the successful replications and the ratio of the mean true effects.
# Only significance is selected and both true effects are the same, unless the name says otherwise.
for name, k in (("selection only", dict(spread=0)),
                ("true effects vary from study to study", dict(spread=0.3)),
                ("half of the effects vanish", dict(spread=0, vanish=0.5)),
                ("true effects times a random factor", dict(spread=0, shrink=0.7, varied=True)),
                ("true effects 0.7 times as large", dict(spread=0, shrink=0.7)),
                ("original is the better of two attempts", dict(spread=0, best_of=2)),
                ("replication planned for the estimate", dict(spread=0, planned=1.0)),
                ("replication planned for three quarters of the estimate", dict(spread=0, planned=0.75))):
    d = world(60_000, **k)
    r = m.test_successes(d, draws=0) | extra.means(d) | extra.factor(d) | extra.capped(d, 3)
    print(f"{name}: share {r['share']:.3f}, with a cap {r['capped']:.3f}, factor {r['factor']:.2f}, "
          f"estimates {r['observed_ratio']:.2f}, by selection alone {r['selection_ratio']:.2f}, true effects {r['mean_factor']:.2f}")
    for c in ("share", "capped", "factor", "observed_ratio", "selection_ratio", "mean_factor"):
        quoted[f"{name}, {c}"] = r[c]
    if name == "selection only":
        assert abs(r["share"] - 0.5) < 0.01 and abs(r["mean_factor"] - 1) < 0.02
    if "0.7 times" in name:
        assert abs(r["mean_factor"] - 0.7) < 0.02
    if "planned" in name:
        assert r["share"] < 0.49 and abs(r["capped"] - 0.5) < 0.01 and abs(r["mean_factor"] - 1) < 0.02

# 9. The bar that the authors used differs from ours by a random factor. Nothing but selection is at work.
for name, k in (("10 percent", dict(blur=0.1)), ("20 percent", dict(blur=0.2)), ("30 percent", dict(blur=0.3))):
    d = world(60_000, spread=0, **k)
    r = [(m.test_successes(d, bar, draws=0)["share"], extra.means(d, bar)["mean_factor"]) for bar in (None, norm.isf(0.005), norm.isf(0.0005))]
    print(f"bars that differ by {name}: share and ratio of the mean true effects at the bars 0.05, 0.01 and 0.001: {np.round(r, 3).tolist()}")
    quoted[f"bars differ by {name}, share"], quoted[f"bars differ by {name}, mean_factor"] = r[0]
    quoted[f"bars differ by {name}, strictest share"], quoted[f"bars differ by {name}, strictest mean_factor"] = r[2]

# 10. A preference for large results that is strong enough to lower the ratio of the mean true effects as much as in the data.
d = world(60_000, spread=0, best_of=10)
share, ratio = m.test_successes(d, draws=0)["share"], extra.means(d)["mean_factor"]
print(f"original is the best of ten attempts: share {share:.3f}, ratio of the mean true effects {ratio:.3f}")
quoted["original is the best of ten attempts, share"], quoted["original is the best of ten attempts, mean_factor"] = share, ratio
assert share > 0.7

pd.Series(quoted, name="value").rename_axis("quantity").to_csv(sources.HERE.parent / "data" / "simulations.csv", float_format="%.4f")
