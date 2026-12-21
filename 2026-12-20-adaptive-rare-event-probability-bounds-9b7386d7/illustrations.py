"""Reproduce the graphs and numerical examples in the paper.

Run python3 illustrations.py to verify the included coordinates, or pass
--write to regenerate the coordinates in main.tex. Only the standard library is needed.
Run from the local project directory alongside the other verification scripts.
"""
import argparse
from fractions import Fraction as Q
from math import ceil, comb, exp, expm1, isclose, log, sqrt
from pathlib import Path
from random import Random

from one_event import one_event
from verify import critical, crossing, mass, poisson, root, sensitivity


def paired(L):
    """Fixed and switched probabilities of at most one head, with 2L flips."""
    q = Q(L - 1, L) ** L
    b = Q(L - 1, L) ** (L - 1)
    fixed, switch = q*q + 2*q*b, q + q*b
    assert fixed == Q(L-1, L)**(2*L) + 2*Q(L-1, L)**(2*L-1)
    assert switch - fixed == q*(1-q-b)
    return float(fixed), float(switch)


def fair(n):
    """Underestimation by the binomial rule for two fair-coin designs."""
    assert n > 0 and not n % 2
    r = n // 2
    middle, neighbor = comb(n, r), comb(n, r+1)
    return (1 - middle / 2**n) / 2, (2**n - middle - neighbor) / 2**n


def fractional(m):
    """Lower tail at a=1 from the one-exponential interpolation integral."""
    if m == 0:
        return exp(-1)
    if m == 1:
        return 1.
    d = 1 - m
    return exp(-d / m) - exp(-1) * expm1(-d*d / m) / d


def inv_bin(n, k, prob):
    """Bisection for examples with moderate n and k."""
    if k == n:
        return 1.0
    def cdf(p):
        return sum(comb(n, i)*p**i*(1-p)**(n-i) for i in range(k+1))
    return root(cdf, prob)


def monitoring(figure):
    """Check all labels in the figure using a second Poisson recursion.

    At checkpoint j propagate paths that have survived prior checks
    and keep only states j+1,...,M. A path above M can never hit.
    """
    m = 100
    offsets = [root(lambda t: critical(i, t), .05) for i in range(m+1)]
    b = [i+x for i, x in enumerate(offsets)]
    alive, risk = [1.] + [0.]*m, 0.
    for j in range(m+1):
        gap = b[j]-(b[j-1] if j else 0.)
        increments = [mass(i, gap) for i in range(m-j+1)]
        alive = [0.]*j+[sum(alive[k]*increments[i-k] for k in range(j, i+1))
                         for i in range(j, m+1)]
        risk += alive[j]
        alive[j] = 0.
        if j in (0, 1, 2, 5, 10, 50, 100):
            assert abs(risk-crossing(b[:j+1])) < 2e-13
            correction = ceil(10000*offsets[j])/10000
            labels = f'/{j}/{risk:.6f}/{risk*100:.2f}/{correction:.4f}'
            assert labels in figure, labels
            print('Counts 0 through', j, 'worst miss', risk, 'common offset', correction)
    for m in (0, 1, 5, 10, 50, 100, 500):
        for x in (.1, 1., 2., 4., 8.):
            fixed, adapt = poisson(m, m+x), critical(m, x)
            assert fixed-1e-12 <= adapt <= 2*fixed+1e-12


def graph(name, points):
    out = ['\\newcommand{\\' + name + r'}[1]{\draw[#1] plot coordinates {']
    for i, (x, y) in enumerate(points):
        assert 0 <= y <= 1 + 1e-14
        if not i % 4:
            out.append(' ')
        out[-1] += ' (%.5f,%.5f)' % (x, y)
    out.append('};}')
    return '\n'.join(out)


def curves():
    # Physical drawing coordinates in cm. Axes and labels are in the TikZ pictures.
    s = ['% Coordinates for the probability curves.']
    for name, f in [('fixedcurve', lambda a: poisson(1, a)),
                    ('switchcurve', lambda a: critical(1, a - 1)),
                    ('freedcurve', lambda a: a*exp(1-a))]:
        s.append(graph(name, [(i/25, f(1+i/25)) for i in range(101)]))
    # Thin the dense end of the exact even-n grid for graphing only.
    lengths = [2*i for i in range(2, 1001)
               if i <= 50 or (i <= 150 and i % 4 == 0) or i % 20 == 0]
    for j, name in enumerate(('faircurve', 'lockcurve')):
        s.append(graph(name, [(log(n/4)/log(500), fair(n)[j]) for n in lengths]))
    for name, f in [('leftcurve', fractional), ('rightcurve', lambda u: exp(-u))]:
        s.append(graph(name, [(i/100, f(i/100)) for i in range(101)]))
    # The cap plot uses a vertical scale from 40 to 51 percent.
    caps = [(0., poisson(1, 2))]+[(i/400, one_event(2., i/400)) for i in range(1, 401)]
    assert all(v < w for (_, v), (_, w) in zip(caps, caps[1:]))
    assert isclose(caps[-1][1], critical(1, 1))
    s.append(graph('capcurve', [(r, (v-.4)/.11) for r, v in caps]))
    return '\n'.join(s)+'\n'


def checks():
    f, g = paired(100)
    assert (round(100*f, 2), round(100*g, 2)) == (40.46, 50.14)
    print('200 flips, first-half probabilities')
    q, b = (.99**100, .99**99)
    print(q, b, 1-q-b)
    print('200 flips, fixed, switched, difference', f, g, g-f)
    print('Limits, exponential bound', 3*exp(-2), exp(-1)+exp(-2), 2*exp(-1))
    assert isclose(critical(1, 1), exp(-1)+exp(-2))
    assert f < poisson(1, 2) < g < critical(1, 1) < 2*exp(-1)
    assert paired(2)[1] == 3/8
    for m in (0, 1, 2, 5, 10, 100):
        a = root(lambda a: poisson(m, a), .5)
        print('count, Poisson median exposure, slope', m, a, sensitivity(m, a))
    for n in (10, 100, 200, 2000):
        print('fair designs', n, *fair(n))
    assert tuple(round(100*z, 2) for z in fair(200)) == (47.18, 88.79)
    print('binomial median bounds for (n,m)=(200,99),(200,1),(1000,1)',
          inv_bin(200, 99, .5), inv_bin(200, 1, .5), inv_bin(1000, 1, .5))
    assert isclose(fractional(.5), 3*exp(-1)-2*exp(-1.5))
    print('fractional thresholds', fractional(.5), exp(-.5))
    assert [round(100*one_event(2., r), 3) for r in (.01, .5, 1.)] == [40.635, 43.084, 50.321]
    # Check closed forms independently against the rational enclosures.
    from bounded_checks import value_bounds, upper_bounds
    for i in range(101):
        m = Q(i, 100)
        lo, hi = value_bounds(1+m, Q(2))
        assert float(lo)-1e-12 <= fractional(float(m)) <= float(hi)+1e-12
        (lo, hi), _ = upper_bounds(1+m, Q(1))
        assert float(lo)-1e-12 <= exp(-float(m)) <= float(hi)+1e-12
    print('All 202 fractional graph points agree with the independent calculations.')


def simulate(seed=38207, runs=20000):
    """Independent Monte Carlo check. Different generator from the interactive lab."""
    rng = Random(seed)
    sums = [0]*4
    for _ in range(runs):
        h = sum(rng.random() < .01 for _ in range(100))
        j = sum(rng.random() < .01 for _ in range(100))
        sums[0] += h+j <= 1
        sums[1] += h == 0 or h+j <= 1
        heads = 0
        hit = False
        for i in range(1, 201):
            heads += rng.random() < .5
            hit |= i-2*heads == 2
        sums[2] += heads < 100
        sums[3] += hit
    print('200 flips, independent simulation check. Seed', seed, 'runs', runs)
    for seen, truth in zip(sums, paired(100)+fair(200)):
        print('observed %d/%d = %.6f, exact %.8f' % (seen, runs, seen/runs, truth))
        assert abs(seen/runs-truth) < 6*sqrt(truth*(1-truth)/runs)


def embedded(source, name):
    """Read exactly one delimited block from the manuscript."""
    start, end = f'% BEGIN {name}\n', f'% END {name}\n'
    assert source.count(start) == source.count(end) == 1
    return source.split(start, 1)[1].split(end, 1)[0]


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled.')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write', action='store_true', help='regenerate the TeX coordinates')
    opts = parser.parse_args()
    path = Path(__file__).resolve().with_name('main.tex')
    source = path.read_text(encoding='utf8')
    checks()
    monitoring(embedded(source, 'monitoring'))
    simulate()
    current, expected = embedded(source, 'curves'), curves()
    if opts.write and current != expected:
        first = source.index('% BEGIN curves\n') + len('% BEGIN curves\n')
        assert first + len(current) == source.index('% END curves\n')
        path.write_text(source[:first] + expected + source[first+len(current):], encoding='utf8')
    assert embedded(path.read_text(encoding='utf8'), 'curves') == expected
    print('Graph data and examples verified.')
