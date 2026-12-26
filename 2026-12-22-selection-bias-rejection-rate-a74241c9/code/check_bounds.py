"""Exact checks of the theorems on random small populations.

The tests use Fractions, so "0 violations" means the inequality held exactly each time.
The proofs do not depend on this script. Run: python3 check_bounds.py  (standard library only)
"""

import math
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
    cases = bad = attained = not_or = populations = 0
    for _ in range(trials):
        nx, ny = RNG.randint(2, 4), RNG.randint(2, 4)
        px, py = weights(nx), weights(ny)
        levels = RNG.choice([[0, 4], [0, 0, 1, 2, 3, 4, 4], [0, 1, 1, 2]])
        w = [sorted(F(RNG.choice(levels), 4) for _ in range(ny)) for _ in range(nx)]
        m = admitted(px, py, w)
        alpha = sum(map(sum, m))
        if alpha == 0:
            continue
        populations += 1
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
    return cases, bad, attained, not_or, populations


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
    cases = bad = wrong = identities = 0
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
        identities += 1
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
    return cases, bad, top, wrong, identities


def table_moments(mass, x, y):
    """var x, var y and cov(x, y) for a list of masses, which need not add up to 1."""
    z = sum(mass)
    mx, my = mean(mass, x) / z, mean(mass, y) / z
    return (
        sum(m * a * a for m, a in zip(mass, x)) / z - mx * mx,
        sum(m * b * b for m, b in zip(mass, y)) / z - my * my,
        sum(m * a * b for m, a, b in zip(mass, x, y)) / z - mx * my,
    )


def lemma6(trials):
    """Random pairs of variables, each with the largest c that the hypothesis allows.

    Pairs with c = 0 are skipped, since the lemma needs c > 0. Only negative covariances count,
    because the others cannot violate the bound."""
    cases = bad = 0
    for _ in range(trials):
        nx, ny = RNG.randint(2, 4), RNG.randint(2, 4)
        grid = list(product(range(nx), range(ny)))
        mass = [F(RNG.choice([0, 0, 1, 2, 5])) for _ in grid]
        if sum(mass) == 0:
            continue
        mass = [m / sum(mass) for m in mass]
        xs, ys = sorted(RNG.sample(range(-6, 7), nx)), sorted(RNG.sample(range(-6, 7), ny))
        c = F(1)
        for s, t in grid:
            p = sum(m for m, (i, j) in zip(mass, grid) if i >= s)
            r = sum(m for m, (i, j) in zip(mass, grid) if j >= t)
            if p * r:
                c = min(c, sum(m for m, (i, j) in zip(mass, grid) if i >= s and j >= t) / (p * r))
        if c == 0:
            continue
        vx, vy, cov = table_moments(mass, [xs[i] for i, _ in grid], [ys[j] for _, j in grid])
        if cov < 0:
            cases += 1
            bad += cov * cov > (1 - c) * vx * vy
    return cases, bad


def increasing(grid, values):
    """A random nondecreasing function on a grid."""
    raw = {c: RNG.choice(values) for c in grid}
    return [max(raw[d] for d in grid if all(a <= b for a, b in zip(d, c))) for c in grid]


def theorem5(trials):
    """Associated traits: nondecreasing functions of two or three independent numbers."""
    cases = bad = negative = 0
    for _ in range(trials):
        dims = [RNG.randint(2, 3) for _ in range(RNG.randint(2, 3))]
        grid = list(product(*map(range, dims)))
        laws = [weights(d) for d in dims]
        mass = [F(1)] * len(grid)
        for k, law in enumerate(laws):
            mass = [m * law[c[k]] for m, c in zip(mass, grid)]
        levels = [-9, -2, 0, 0, 0, 1, 1, 3]
        x, y = increasing(grid, levels), increasing(grid, levels)
        w = [F(v, 4) for v in increasing(grid, [0, 0, 0, 0, 1, 2, 4, 4])]
        kept = [m * v for m, v in zip(mass, w)]
        if sum(kept) == 0:
            continue
        vx, vy, cov = table_moments(kept, x, y)
        if vx * vy == 0:
            continue
        cases += 1
        if cov < 0:
            negative += 1
            bad += cov * cov > (1 - sum(kept) / max(w)) * vx * vy
    return cases, bad, negative


def worst_pair(trials):
    """Formulas (11) and (12), from q alone."""
    bad = 0
    for _ in range(trials):
        c = F(RNG.randint(1, 20), 20)
        v, v2 = sorted(F(RNG.randint(0, 30), 30) for _ in range(2))
        q, q2 = ((1 - t) / (1 - c * t) if t < 1 else F(0) for t in (v, v2))
        for u, t, qt in ((v, v2, q2), (v2, v, q)):
            bad += c * t * u + (1 - c * t) * max(u - qt, 0) != max(c * u * t, u + t - 1)
        bad += c * c * v * v2 * q2 + c * v * (q - q2) + 1 - q != c * v * v2 + (1 - c) * v
    return (bad,)


def examples_associated():
    d = F(1, 10)
    for big in (0, 1, 100):
        mass = [d * d, d * (1 - d), (1 - d) * d, (1 - d) ** 2]
        x, y = [-big, 0, 1, 1], [-big, 1, 0, 1]
        out = []
        for part in (slice(0, 4), slice(1, 4)):
            vx, vy, cov = table_moments(mass[part], x[part], y[part])
            out.append(float(cov) / float(vx * vy) ** 0.5)
        print(f"traits that go together, M={big}: correlation {out[0]:.4f}, "
              f"after rejecting {mass[0]}: {out[1]:.4f}")
    e, big = F(1, 200), 1000
    grid = list(product((0, 1), repeat=3))
    mass = [F(1, 2) * (e if i else 1 - e) * (e if j else 1 - e) for _, i, j in grid]
    x, y = [z - big * i for z, i, _ in grid], [z - big * j for z, _, j in grid]
    kept = [m if a >= 0 and b >= 0 else F(0) for m, a, b in zip(mass, x, y)]
    (vx, vy, c1), (kx, ky, c2) = table_moments(mass, x, y), table_moments(kept, x, y)
    print(f"no bound upwards: correlation {float(c1 / vx):.6f}, "
          f"after rejecting {float(1 - sum(kept)):.4f}: {float(c2 / kx):.4f}")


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


def examples_limits():
    """Two examples that show what the hypotheses are for."""
    ind = [F(0), F(1)]
    m = admitted([F(1, 2)] * 2, [F(1, 2)] * 2, [[F(0), F(1, 2)], [F(1), F(1)]])
    a, vf, vg, c = moments(m, ind, ind)
    print(f"equality for beta = 3/4 without an or-rule: alpha = {a}, corr^2 = {c * c / (vf * vg)}, "
          f"1 - alpha/beta = {1 - a / F(3, 4)}")
    mass, x, y = [F(1, 100), F(99, 200), F(99, 200)], [-100, 0, 1], [-100, 1, 0]
    for part, when in ((slice(0, 3), "before"), (slice(1, 3), "after rejecting 1/100")):
        vx, vy, cov = table_moments(mass[part], x[part], y[part])
        print(f"positively correlated but not associated, {when}: {float(cov) / float(vx * vy) ** 0.5:.4f}")
    d = F(1, 100)
    mass = [d * d, (1 - d) ** 2]  # X = 0, Y = 1 and X = 1, Y = 0, where P(X = 0) = P(Y = 1) = 1/100
    vx, vy, cov = table_moments(mass, [0, 1], [1, 0])
    print(f"independent, admit iff X != Y: rejected {1 - sum(mass)}, corr {float(cov) / float(vx * vy) ** 0.5:.4f}")


def examples_sections_4_and_7():
    alpha = 1 - 2 * F(1, 100) * F(99, 100)
    print(f"admit iff X = Y, frequency 1/100: mutual information at most {math.log(1 / alpha):.4f}")
    s, t = F(199, 200), F(198, 199)
    accept = [[F(0), F(1)], [F(1), F(1)]]
    reject = [[1 - v for v in r] for r in accept]
    parts = [moments(admitted([s, 1 - s], [t, 1 - t], w), [0, 1], [0, 1]) for w in (accept, reject)]
    vf, vg, c = (sum(p[k] for p in parts) for k in (1, 2, 3))
    print(f"or-rule that admits {parts[0][0]}: partial correlation {float(c) / float(vf * vg) ** 0.5:.4f}")
    w = [[1, 1, 1], [0, 0, 1], [0, 1, 1]]  # w[x][y]; f is the indicator of x = 2
    guess = [F(w[2][y], sum(r[y] for r in w)) for y in range(3)]
    print(f"prediction that is not monotone: {', '.join(map(str, guess))}")


def uk_biobank():
    """Invited and took part by area deprivation, Fry et al. (2017), Web Table 2."""
    invited, joined = [3137375, 2971606, 2645024], [260185, 159483, 82360]
    alpha, top = F(sum(joined), sum(invited)), F(joined[0], invited[0])
    rates = ", ".join(f"{100 * j / i:.2f}%" for i, j in zip(invited, joined))
    print(f"UK Biobank: {sum(invited)} invited, {100 * float(alpha):.2f}% took part, by group {rates}; "
          f"1 - alpha/beta = {float(1 - alpha / top):.4f}, root {float(1 - alpha / top) ** 0.5:.4f}")


def seeded(job):
    fn, trials, seed = job
    RNG.seed(seed)
    return fn(trials)


if __name__ == "__main__":
    jobs = [(theorem1, 10_000, k) for k in range(4)]
    jobs += [(theorem1_vector, 12_000, 4), (theorem3, 20_000, 5), (theorem3, 20_000, 6)]
    jobs += [(lemma6, 20_000, k) for k in (7, 8)] + [(theorem5, 12_000, k) for k in (9, 10)]
    jobs += [(worst_pair, 20_000, 11)]
    with ProcessPoolExecutor(4) as pool:
        *t1, vec, t3a, t3b, l6a, l6b, t5a, t5b, pair = pool.map(seeded, jobs)
    cases, bad, attained, not_or, populations = map(sum, zip(*t1))
    print(f"Theorem 1: {cases} cases from {populations} random populations, {bad} violations of R2 <= 1 - alpha/beta")
    print(f"Theorem 2: R2 = 1 - alpha in {attained} of them, {not_or} not given by an or-rule")
    print(f"Theorem 1, two traits in Y: {vec[0]} cases, {vec[1]} violations")
    print(f"Theorem 3: {t3a[0] + t3b[0]} cases, {t3a[1] + t3b[1]} violations, "
          f"largest ratio to the bound {float(max(t3a[2], t3b[2])):.4f}")
    print(f"Lemma 4 on 40000 rules, formula (9) on the {t3a[4] + t3b[4]} with 0 < alpha < 1: "
          f"{t3a[3] + t3b[3]} failures")
    print(f"Lemma 6: {l6a[0] + l6b[0]} cases, {l6a[1] + l6b[1]} violations")
    print(f"Theorem 5: {t5a[2] + t5b[2]} cases with a negative correlation, out of {t5a[0] + t5b[0]}, "
          f"{t5a[1] + t5b[1]} violations")
    print(f"Formulas for the worst pair: {pair[0]} failures in 20000 triples")
    examples()
    examples_associated()
    examples_limits()
    examples_sections_4_and_7()
    uk_biobank()
