"""Exact checks of the theorems on random small populations.

Every number is a Fraction, so "0 violations" means the inequality held exactly each time.
The proofs do not depend on this script. Run: python3 check_bounds.py  (standard library only)
"""

import random
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as F
from itertools import product

RNG = random.Random()


def weights(n):
    w = [RNG.randint(1, 9) for _ in range(n)]
    return [F(x, sum(w)) for x in w]


def moments(mass, f, g):
    """Mass, var f, var g, cov of a table of (unnormalised) masses, times the total mass."""
    z = sum(map(sum, mass))
    if z == 0:
        return z, F(0), F(0), F(0)
    row = [sum(r) for r in mass]
    col = [sum(c) for c in zip(*mass)]
    ef = sum(m * x for m, x in zip(row, f))
    eg = sum(m * y for m, y in zip(col, g))
    vf = sum(m * x * x for m, x in zip(row, f)) - ef * ef / z
    vg = sum(m * y * y for m, y in zip(col, g)) - eg * eg / z
    fg = sum(mass[i][j] * f[i] * g[j] for i in range(len(f)) for j in range(len(g)))
    return z, vf, vg, fg - ef * eg / z


def admitted(px, py, w):
    return [[px[i] * py[j] * w[i][j] for j in range(len(py))] for i in range(len(px))]


def beta(px, w):
    return max(sum(p * r[j] for p, r in zip(px, w)) for j in range(len(w[0])))


def is_or_rule(w, f, g):
    """w = 1{x in G or y in H}, f constant on G and off G, g constant on H and off H."""
    ny = len(w[0])
    H = {j for j in range(ny) if all(r[j] == 1 for r in w)}
    G = {i for i, r in enumerate(w) if all(v == 1 for v in r)}
    return (
        all(w[i][j] == (i in G or j in H) for i in range(len(w)) for j in range(ny))
        and all(len({v for k, v in enumerate(h) if (k in S) == inside}) <= 1
                for h, S in ((f, G), (g, H)) for inside in (True, False))
    )


def theorem1(trials):
    cases = bad = attained = not_or = 0
    for _ in range(trials):
        nx, ny = RNG.randint(2, 4), RNG.randint(2, 4)
        px, py = weights(nx), weights(ny)
        levels = RNG.choice([[0, 4], [0, 0, 1, 2, 3, 4, 4], [0, 1, 1, 2]])
        w = [sorted(F(RNG.choice(levels), 4) for _ in range(ny)) for _ in range(nx)]
        m = admitted(px, py, w)
        alpha = sum(map(sum, m))
        if alpha == 0:
            continue
        b = beta(px, w)
        f = [F(RNG.randint(-3, 3)) for _ in range(nx)]
        g = [F(RNG.randint(-3, 3)) for _ in range(ny)]
        col, row = [sum(c) for c in zip(*m)], [sum(r) for r in m]
        # the best predictors of f(X) from Y and of g(Y) from X
        ef = [sum(m[i][j] * f[i] for i in range(nx)) / col[j] if col[j] else F(0) for j in range(ny)]
        eg = [sum(m[i][j] * g[j] for j in range(ny)) / row[i] if row[i] else F(0) for i in range(nx)]
        for ff, gg in ((f, g), (f, ef), (eg, g)):
            _, vf, vg, c = moments(m, ff, gg)
            if vf == 0 or vg == 0:
                continue
            cases += 1
            r2 = c * c / (vf * vg)
            bad += r2 > 1 - alpha / b
            if alpha < 1 and r2 == 1 - alpha:
                attained += 1
                not_or += not is_or_rule(w, ff, gg)
    return cases, bad, attained, not_or


def theorem1_vector(trials):
    """Y = (Y1, Y2) independent, the rule increasing in both."""
    cases = bad = 0
    for _ in range(trials):
        n1, n2, nx = RNG.randint(2, 3), RNG.randint(2, 3), RNG.randint(2, 3)
        px, p1, p2 = weights(nx), weights(n1), weights(n2)
        grid = list(product(range(n1), range(n2)))
        py = [p1[a] * p2[b] for a, b in grid]
        w = []
        for _ in range(nx):
            raw = {c: F(RNG.choice([0, 0, 0, 1, 2, 4]), 4) for c in grid}
            w.append([max(raw[a, b] for a in range(c + 1) for b in range(d + 1)) for c, d in grid])
        m = admitted(px, py, w)
        alpha = sum(map(sum, m))
        if alpha == 0:
            continue
        f = [F(RNG.randint(-3, 3)) for _ in range(nx)]
        col = [sum(c) for c in zip(*m)]
        ef = [sum(m[i][j] * f[i] for i in range(nx)) / c if c else F(0) for j, c in enumerate(col)]
        _, vf, vg, c = moments(m, f, ef)
        if vf == 0 or vg == 0:
            continue
        cases += 1
        bad += c * c / (vf * vg) > 1 - alpha / beta(px, w)
    return cases, bad


def mean(p, v):
    return sum(x * y for x, y in zip(p, v))


def theorem3(trials):
    """Also checks the lemma behind the proof and the identities for W in terms of p and q."""
    cases = bad = wrong = 0
    top = F(0)
    for _ in range(trials):
        nx, ny = RNG.randint(2, 3), RNG.randint(2, 3)
        px, py = weights(nx), weights(ny)
        w = [[F(RNG.choice([0, 0, 1, 2, 2]), 2) for _ in range(ny)] for _ in range(nx)]
        f = [F(RNG.randint(-3, 3)) for _ in range(nx)]
        g = [F(RNG.randint(-3, 3)) for _ in range(ny)]
        a, vf1, vg1, c1 = moments(admitted(px, py, w), f, g)
        _, vf0, vg0, c0 = moments(admitted(px, py, [[1 - v for v in r] for r in w]), f, g)
        rows, cols = [mean(py, r) for r in w], [mean(px, c) for c in zip(*w)]
        big, rs, cs = (a, rows, cols) if a >= F(1, 2) else (1 - a, [1 - v for v in rows], [1 - v for v in cols])
        wrong += mean(px, [v * v for v in rs]) * mean(py, [v * v for v in cs]) > big**3
        if a in (0, 1):
            continue
        s = a * (1 - a)
        mf, mg = mean(px, f), mean(py, g)
        p, q = mean(px, [x * v for x, v in zip(f, rows)]) - mf * a, mean(py, [y * v for y, v in zip(g, cols)]) - mg * a
        wrong += (c1 + c0, vf1 + vf0, vg1 + vg0) != (
            -p * q / s,
            mean(px, [x * x for x in f]) - mf**2 - p * p / s,
            mean(py, [y * y for y in g]) - mg**2 - q * q / s,
        )
        if vf1 + vf0 == 0 or vg1 + vg0 == 0:
            continue
        cases += 1
        ratio = (c1 + c0) ** 2 / ((vf1 + vf0) * (vg1 + vg0)) / max(a, 1 - a)
        bad += ratio > 1
        top = max(top, ratio)
    return cases, bad, top, wrong


def examples():
    ind = [F(0), F(1)]
    for s, t in ((F(1, 10), F(1, 10)), (F(1, 50), F(1, 2))):
        m = admitted([s, 1 - s], [t, 1 - t], [[F(0), F(1)], [F(1), F(1)]])
        a, vf, vg, c = moments(m, ind, ind)
        print(f"or-rule s={s}, t={t}: rejected {1 - a}, corr^2 = {c * c / (vf * vg)}, sign {'-' if c < 0 else '+'}")
    d = F(1, 100)
    m = admitted([1 - d, d], [1 - d, d], [[F(1), F(0)], [F(0), F(1)]])
    a, vf, vg, c = moments(m, ind, ind)
    print(f"admit iff X = Y, frequency {d}: rejected {1 - a}, corr^2 = {c * c / (vf * vg)}")


def seeded(job):
    fn, trials, seed = job
    RNG.seed(seed)
    return fn(trials)


if __name__ == "__main__":
    jobs = [(theorem1, 10_000, k) for k in range(4)]
    jobs += [(theorem1_vector, 12_000, 4), (theorem3, 20_000, 5), (theorem3, 20_000, 6)]
    with ProcessPoolExecutor(4) as pool:
        *t1, vec, t3a, t3b = pool.map(seeded, jobs)
    cases, bad, attained, not_or = map(sum, zip(*t1))
    print(f"Theorem 1: {cases} cases, {bad} violations of R2 <= 1 - alpha/beta")
    print(f"Theorem 2: R2 = 1 - alpha in {attained} of them, {not_or} not given by an or-rule")
    print(f"Theorem 1, two traits in Y: {vec[0]} cases, {vec[1]} violations")
    print(f"Theorem 3: {t3a[0] + t3b[0]} cases, {t3a[1] + t3b[1]} violations, "
          f"largest ratio to the bound {float(max(t3a[2], t3b[2])):.4f}")
    print(f"Lemma and identities behind Theorem 3: {t3a[3] + t3b[3]} failures in 40000 rules")
    examples()
