"""Independent checks for main.tex, using only Python's standard library.

The small-grid comparisons use exact rational numbers, including a rigorous
enclosure for exponential functions. Large-parameter checks use ordinary
floating point and illustrate the limits. They are not proofs.
"""
from decimal import Decimal as D, localcontext
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import ceil, comb, exp, factorial, isclose, sqrt
from statistics import NormalDist

from verify import critical, freedman, poisson, root, sensitivity

normal = NormalDist()


@lru_cache(None)
def exp_minus_bounds(x):
    """Bounds from alternating partial sums on [0,1], then powering."""
    assert isinstance(x, Q) and x >= 0
    n = max(1, ceil(x))
    power = total = Q(1)
    for i in range(1, 33):
        power *= -x / (n*i)
        total += power
    return (total-power)**n, total**n


def poisson_enclosure(levels, unit):
    """Independently integrate the arrival-time density over ordered simplexes.

    If V_k is the volume for k ordered arrivals below the first k deadlines,
    partition the full simplex up to deadline k at its first missed deadline.
    The exponential factor is constant at this last checkpoint.
    """
    c = [min(Q(levels[j], unit) - j + i for j in range(i, len(levels)))
         for i in range(len(levels))]
    if c[0] <= 0:
        return Q(1), Q(1)
    volumes = []
    lo = hi = Q(0)
    for k, x in enumerate(c):
        vol = x**k / factorial(k) - sum(
            v*(x-c[i])**(k-i)/factorial(k-i) for i, v in enumerate(volumes))
        assert vol > 0
        volumes.append(vol)
        l, h = exp_minus_bounds(x)
        lo += vol*l
        hi += vol*h
    assert 0 < lo <= hi and hi-lo < Q(1, 10**15)
    return lo, hi


def exact_grid(levels, unit):
    """True optimum on an exposure grid, with all actions and no reduction."""
    @lru_cache(None)
    def value(k, spent):
        if k == len(levels):
            return Q(0)
        if spent >= levels[k]:
            return Q(1)
        return max(((unit-h)*value(k, spent+h) + h*value(k+1, spent+h))/unit
                   for h in range(1, unit+1))
    return value(0, 0)


def test_crossing():
    # 7^3 boundaries, with arbitrary ties, reversals, gaps and negative offsets.
    # c_0 > 0 precisely when all three of the offsets are positive.
    positive = trivial = 0
    unit = 4
    for offsets in product((-1, 0, 1, 2, 4, 6, 8), repeat=3):
        b = tuple(i*unit+x for i, x in enumerate(offsets))
        grid = exact_grid(b, unit)
        lo, hi = poisson_enclosure(b, unit)
        if min(offsets) <= 0:
            assert grid == lo == hi == 1
            trivial += 1
        else:
            assert grid < lo
            assert hi-grid <= Q(b[-1], unit**2)
            positive += 1
    print(f'Rational grid versus Poisson enclosure: {positive} strict, {trivial} certain.')


def test_charged_lengths():
    # Units of 1/4. The path (p=3/4,success), (p=3/4,failure) violates
    # the old claim about charging every step before the last in full.
    c = (2, 6)
    x1, x2 = c[0], c[1]-3
    assert 3 > x1 and 3 < c[1] and x2 == 3
    assert min(3, x1) + min(3, x2) == 5 >= c[0]
    # Minimize cumulative charge over ALL reaches of each state.
    unit, total = 4, 0
    for start, d1, d2 in product(range(1, 9), (4, 5, 8), (4, 5, 8)):
        c = (start, start+d1, start+d1+d2)
        least = {(0, 0): 0}
        for spent in range(c[-1]+unit):
            for k in range(len(c)):
                if (spent, k) not in least:
                    continue
                charge = least[spent, k]
                if spent >= c[k]:
                    assert charge >= c[0]
                    total += 1
                    continue
                for h in range(1, unit+1):
                    new_charge = charge + min(h, c[k]-spent)
                    for success in (0, 1):
                        if (not success and h == unit) or k+success == len(c):
                            continue
                        state = (spent+h, k+success)
                        least[state] = min(least.get(state, new_charge), new_charge)
    print(f'Charge bound checked at {total} reachable hit states.')


def test_reflection():
    # Count the fair-coin prefixes that have not hit i-2S_i=2. These
    # are precisely the paths without a switch to deterministic trials.
    safe = {0: 1}
    for i in range(1, 201):
        nxt = {}
        for pos, count in safe.items():
            for dx in (1, -1):
                if pos+dx < 2:
                    nxt[pos+dx] = nxt.get(pos+dx, 0)+count
                else:
                    assert i % 2 == 0
                    for n in (i, i+2, i+100):
                        # Add (n-i)/2 certain successes on a hit.
                        assert (i-2)//2+(n-i)//2 == n//2-1
                        assert i//2+(n-i)//2 == n//2
        safe = nxt
        if i % 2 == 0:
            r = i//2
            assert sum(safe.values()) == comb(i, r)+comb(i, r+1)
    print('Reflection and deterministic completion checked for 100 even horizons.')


def exact_sensitivity(m, a):
    """Integrate each truncated polynomial by rational arithmetic."""
    return sum(Q(comb(m, j)*comb(m-j, l)*(-1)**l, 2) *
               (j*u**(j+l)/(j+l) - a*u**(j+l+1)/(j+l+1))
               for j in range(1, m+1) for u in (min(Q(j)/a, Q(1)),)
               for l in range(m-j+1))


def test_sensitivity():
    count = 0
    for m in range(17):
        for a in (Q(1, 4), Q(1), Q(3, 2), Q(m or 1), Q(m)+Q(2, 3), Q(33)):
            d = float(exact_sensitivity(m, a))
            assert isclose(d, sensitivity(m, float(a)), rel_tol=2e-13, abs_tol=1e-14)
            count += 1
    print(f'Positive-sum slope versus exact rational integral: {count} cases.')


def test_decimal_table():
    """Recheck Tables 1 and 2 without floating-point log masses or positive beta sums.

    At 88-digit precision direct summation of the alternating polynomial
    still has ample accuracy up to m=100. This is a numerical cross-check,
    separate from the rigorous rational comparisons on smaller grids.
    """
    def cdf(m, x, forest):
        if not forest:
            return (-x).exp()*sum(x**k/factorial(k) for k in range(m+1))
        q = (-D(1)).exp()
        return (-x).exp()*(1+sum(x*(x+k)**(k-1)/factorial(k)*q**k
                                 for k in range(1, m+1)))

    def derivative(m, a):
        return sum(
            comb(m, j)*comb(m-j, i)*(-1)**i*u**(j+i) *
            (D(j)/(j+i)-a*u/(j+i+1))
            for j in range(1, m+1) for u in (min(D(1), j/a),)
            for i in range(m-j+1))/D(2)

    with localcontext() as ctx:
        ctx.prec = 88
        h = D('1e-10')
        for alpha in (D('.50'), D('.05')):
            for m in (0, 1, 2, 5, 10, 100):
                a = D.from_float(root(lambda t: freedman(m, t), float(alpha)))
                def exponential_bound(t):
                    return (t/m)**m*(m-t).exp() if m else (-t).exp()
                assert exponential_bound(a-h) > alpha > exponential_bound(a+h)
                for forest, fn in ((False, poisson), (True, critical)):
                    x = D.from_float(root(lambda t: fn(m, t), float(alpha)))
                    assert cdf(m, x-h, forest) > alpha > cdf(m, x+h, forest)
                    if not forest:
                        d = D.from_float(sensitivity(m, float(x)))
                        assert abs(d-derivative(m, x)) < h
    print('Tables 1 and 2 roots and slopes checked with 88-digit decimal arithmetic.')


def parity_grid(a, r):
    # The terminal payoff is +1 for even counts, -1 for odd counts.
    # Optimize over every action for BOTH starting parities.
    unit = 4*r*r
    cap = unit//r
    v = [[1.0], [-1.0]]
    for t in range(1, a*unit+1):
        for same, opposite in (v, v[::-1]):
            same.append(max(same[t-h] + h/unit*(opposite[t-h]-same[t-h])
                            for h in range(1, min(cap, t)+1)))
    return v[0][-1], v[1][-1]


def test_nonlinear():
    a = 1
    q = exp(-2*a)
    target = ((1-q)/2-a*q, (1-q)/2+a*q)
    print('Parity payoff and its negative, predicted slopes:', *target)
    for r in (4, 8, 16, 32):
        pos, neg = parity_grid(a, r)
        approx = ((pos-q)*r, (neg+q)*r)
        print(f'  cap 1/{r}:', *approx)
        # Numerical diagnostic, deliberately stronger than the theorem.
        assert all(abs(v-b) < 1/r for v, b in zip(approx, target))


def feedback_row(kmax, unit, cap):
    """Conditional feedback rule without the smoothing shift.

    r ticks of residual exposure, j more events allowed. For favorable
    states use the largest step, otherwise use one tick. This is a feasible
    policy lower bound, not a Bellman optimization.
    """
    prev = [0.]*(kmax+1)
    for j in range(kmax+1):
        row = [1.]*(kmax+1)
        for t in range(j+1, kmax+1):
            h = min(cap, t) if t < j*unit else 1
            row[t] = row[t-h] + (h/unit)*(prev[t-h]-row[t-h])
        yield row
        prev = row


def test_diffusion():
    rho = .5
    s = sqrt(1-rho)
    limits = (2*normal.cdf(-1)/(1+s), 1/(1+s), 1-2*s*normal.cdf(-1/s)/(1+s))
    print('Fixed-cap limit at y = -1, 0, +1:', *limits)
    for unit in (4, 8, 16, 32):
        a = unit**2
        ticks = a*unit
        vals = []
        for j, row in enumerate(feedback_row(ticks, unit, unit//2)):
            if j in (a-unit, a, a+unit):
                vals.append(row[ticks])
            if j == a+unit:
                break
        print(f'  budget {a}:', *vals)
        assert all(abs(u-v) < 1/unit for u, v in zip(limits, vals))


def test_asymptotics():
    for alpha in (.5, .05):
        z, z0 = normal.inv_cdf(1-alpha/2), normal.inv_cdf(1-alpha)
        print('Threshold expansions, alpha =', alpha)
        for m in (10, 100, 1000):
            x = root(lambda t: critical(m, t), alpha)
            a = root(lambda t: poisson(m, t), alpha)
            err = sqrt(m)*(x-z*sqrt(m)-z*z/3)
            slope = sensitivity(m, a)/sqrt(m)
            target = alpha/(4*normal.pdf(z0))
            print(f'  m={m}: rescaled error={err:.8f}, slope={slope:.8f} vs {target:.8f}')
            assert abs(err) < 1 and abs(target-slope) < 1/sqrt(m)
            assert abs(sqrt(m)*(1-critical(m, 1))-2*normal.pdf(0)) < 2/m
    for m in range(1, 16):
        for x in (.1, 1., 5., 20.):
            a = m+x
            assert poisson(m, a) < critical(m, x) < (a/m)**m * exp(-x)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled.')
    test_charged_lengths()
    test_reflection()
    test_crossing()
    test_sensitivity()
    test_decimal_table()
    test_nonlinear()
    test_asymptotics()
    test_diffusion()
    print('Additional checks passed.')
