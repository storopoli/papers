"""Checks method.py on simulated pairs, where the answer is known. Takes about a minute."""
import numpy as np
import pandas as pd

import extra
import method as m
import sources

rng = np.random.default_rng(3)


def world(papers, shrink=1.0, best_of=1, ratio=(0.3, 1.0), per_paper=3):
    """Pairs with random true effects. The effect of the replication is `shrink` times the original one,
    and the original is the best of `best_of` attempts."""
    n = papers * per_paper
    paper = np.repeat(np.arange(papers), per_paper)
    sx = rng.uniform(0.1, 0.4, n)
    sy = sx * rng.uniform(*ratio, n)
    centre = rng.exponential(0.3, papers)[paper]
    x = np.max(centre + rng.normal(0, 0.15, (best_of, n)) + sx * rng.normal(size=(best_of, n)), axis=0)
    y = shrink * (centre + rng.normal(0, 0.15, n)) + sy * rng.normal(size=n)
    return pd.DataFrame(dict(paper=paper, x=np.abs(x), sx=sx, y=y * np.sign(x), sy=sy, bar=m.Z, known=True))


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
                ("20 papers, about 12 above the bar", dict(papers=20)),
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
            assert "usual" in scale or abs(share - 0.5) < 0.03

# 6. The factor between the true effects is found again.
for f in (1.0, 0.88, 0.6):
    r = pd.DataFrame([extra.factor(world(400, shrink=f)) for _ in range(12)])
    print(f"true factor {f}: mean estimate {r.factor.mean():.3f}, interval holds it in {((r.factor_low <= f) & (r.factor_high >= f)).sum()} of {len(r)}")
    assert abs(r.factor.mean() - f) < 0.05

# 7. Failed replications that are never reported move the share by about one point at most.
for ratio in ((1, 1), (0.7, 1), (0.3, 1)):
    d = world(100_000, ratio=ratio, per_paper=1)
    every, reported = (m.test_successes(k, draws=0)["share"] for k in (d, d[d.y >= m.Z * d.sy]))
    print(f"precision ratios {ratio}: share {every:.3f}, without the failed replications {reported:.3f}")
    assert abs(reported - every) < 0.015
