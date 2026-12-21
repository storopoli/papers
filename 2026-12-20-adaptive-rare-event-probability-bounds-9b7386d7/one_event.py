"""Exact one-event formula and independent grid checks for main.tex.

Run python3 one_event.py with assertions enabled. Uses the standard library
and the other verification scripts in this directory.
"""
from fractions import Fraction as Q
from math import e, exp, expm1, isclose
from random import Random

from proof_checks import exp_minus_bounds
from verify import critical, grid_value, root


def step(p, w):
    return exp(p)*(1 + (1-p)*(w-1))


def slope_threshold(p):
    return 2. if not p else 1 - expm1(-p)/p


def best_block(a, rho):
    """Return optimal total spent on the final block and its normalized value.

    Keep the number of cap-sized steps as an integer to avoid accumulating
    errors by adding rho to the spent amount.
    """
    assert a >= 0 and 0 < rho <= 1
    w, k = 1., 0
    cutoff = slope_threshold(rho)
    while k*rho < a and w < cutoff:
        if (k+1)*rho > a:
            return a, step(a-k*rho, w)
        w, k = step(rho, w), k+1
    if w >= 2 or k*rho >= a:
        return min(a, k*rho), w
    high = min(rho, a-k*rho)
    if w <= slope_threshold(high):
        return k*rho+high, step(high, w)
    low = 0.
    for _ in range(60):
        p = (low+high)/2
        if slope_threshold(p) > w:
            low = p
        else:
            high = p
    p = (low+high)/2
    return k*rho+p, step(p, w)


def one_event(a, rho):
    """Supremum of P(S <= 1) with arbitrary finite horizons, p_i <= rho."""
    s, w = best_block(a, rho)
    return exp(-a)*(a-s+w)


def certify_one_percent():
    """Enclose the value and both confidence limits without an optimizer.

    At rho=1/100 all 100 cap steps increase the gain. No further step
    increases it. Enclose exp(-rho), exp(-2) using alternating polynomials.
    """
    r = Q(1, 100)
    el, eh = exp_minus_bounds(r)
    h_lo, h_hi = 1+(1-eh)/r, 1+(1-el)/r
    lo = hi = Q(1)
    for k in range(100):
        assert hi < h_lo
        lo, hi = ((1-r)*lo+r)/eh, ((1-r)*hi+r)/el
        if k == 98:
            print('w_99 and h(0.01)', float(hi), float(h_lo))
    assert 2 < lo and h_hi < 2
    print('w_100', float(lo))
    pl, ph = exp_minus_bounds(Q(2))
    bounds = pl*(1+lo), ph*(1+hi)
    assert Q('0.4063464560359') < bounds[0] <= bounds[1] < Q('0.4063464560360')
    assert abs(one_event(2., .01)-float(bounds[0])) < 2e-14
    print('0.4063464560359 < R_0.01(1,2) < 0.4063464560360 (rational enclosure)')
    for alpha, label, left, right in [
        (Q(1,2), '50%', '1.67984474562', '1.67984474563'),
        (Q(1,20), '95%', '4.74439487740', '4.74439487741'),
    ]:
        # On [1, infinity) exp(-a)*(a-1+w_100) decreases strictly.
        l, r = Q(left), Q(right)
        assert exp_minus_bounds(l)[0]*(l-1+lo) > alpha
        assert exp_minus_bounds(r)[1]*(r-1+hi) < alpha
        print(left, '<', label, 'exposure limit <', right, '(rational enclosure)')
        a = root(lambda t: one_event(t, .01), float(alpha))
        assert l < a < r


def test_inverses():
    """Check both sides of each numerically inverted limit."""
    for rho in (.001, .01, .1, .2, .4, .55, .8, 1.):
        for alpha in (.5, .25, .1, .05, .01, .001):
            a = root(lambda t: one_event(t, rho), alpha)
            assert one_event(a-1e-8, rho) > alpha > one_event(a+1e-8, rho)
            assert abs(one_event(a, rho)-alpha) < 1e-12
    print('48 numerical inversions bracketed at eight caps and six coverage levels.')


def relaxed_grid(unit, cap, ticks):
    """Ordinary probabilities, no ordering or block restriction.

    Each move can be a single Bernoulli trial of any allowed grid size,
    or a Poisson block of one tick. After one head the probability of
    no further heads is allowed to be exp(-remaining budget).
    """
    h = 1./unit
    zero = [exp(-k*h) for k in range(ticks+1)]
    values = [1.]
    for k in range(1, ticks+1):
        # A Poisson block adds zero or one head on a successful path.
        best = zero[1]*(values[-1]+h*zero[k-1])
        for j in range(1, min(k, cap)+1):
            p = j*h
            best = max(best, (1-p)*values[k-j]+p*zero[k-j])
        values.append(best)
    return values


def compare_grids():
    cases = 0
    for unit in (4, 8, 16, 32, 64):
        for cap in range(1, unit+1):
            rho = cap/unit
            for k, v in enumerate(relaxed_grid(unit, cap, 3*unit)):
                a = k/unit
                sharp = one_event(a, rho)
                # If the optimal intermediate step is interior, the
                # derivative vanishes and the second derivative has
                # magnitude <= e. Round to the nearest grid point.
                assert -2e-13 <= sharp-v <= exp(-a)*e/(8*unit**2)+2e-13, (a, rho, sharp, v)
                cases += 1
    print(cases, 'grid comparisons with arbitrary Bernoulli and Poisson moves')
    for rho in (1., .6, .4, .25, .1, .01):
        vals = [grid_value(1, 2*u, round(rho*u), u) for u in (100, 200, 400, 800)]
        sharp = one_event(2., rho)
        assert all(x < y for x, y in zip(vals, vals[1:]+[sharp]))
        assert sharp-vals[-1] < 2/800
        print('Two units, cap', rho, 'Bernoulli grid', *vals, 'limit', sharp)


def test_steps():
    rng = Random(62114)
    for _ in range(5000):
        rho = rng.uniform(.002, 1.)
        a = rng.uniform(.0, 4.)
        v = one_event(a, rho)
        assert exp(-a)*(1+a) <= v+1e-12 and v <= 1+1e-12
        if a <= rho:
            assert isclose(v, 1.)
        assert isclose(one_event(a, 1.), 1. if a <= 1 else critical(1, a-1), abs_tol=2e-14)
        assert one_event(a, (1+rho)/2)+1e-12 >= v
        assert one_event(a+.01, rho) <= v+1e-12
        p = rng.random()*min(rho, a)
        assert (1-p)*one_event(a-p, rho) + p*exp(p-a) <= v+1e-12
        t = rng.random()*a
        assert exp(-t)*(one_event(a-t, rho)+t*exp(t-a)) <= v+1e-12
    print('5000 seeded parameter pairs passed one-step and monotonicity checks.')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled.')
    certify_one_percent()
    test_inverses()
    compare_grids()
    test_steps()
    print('All one-event checks passed.')

