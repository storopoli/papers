"""Check the real-valued cutoff proof in main.tex.

Run with python3 bounded_checks.py. Uses the standard library only.
All comparisons in this file use rational arithmetic. The only transcendental
function needed is exp(-x), enclosed between alternating series bounds.
"""
from fractions import Fraction as Q
from functools import lru_cache
from math import ceil, comb, factorial

from proof_checks import exp_minus_bounds


@lru_cache(None)
def integral_bounds(j, x, rate):
    """Enclose the integral of exp(-rate*s)*(x-s)^j for s in [0,x]."""
    if not rate:
        value = x**(j+1)/(j+1)
        return value, value
    if not j:
        lo, hi = exp_minus_bounds(rate*x)
        return (1-hi)/rate, (1-lo)/rate
    lo, hi = integral_bounds(j-1, x, rate)
    return (x**j-j*hi)/rate, (x**j-j*lo)/rate


@lru_cache(None)
def value_bounds(r, t):
    """B(r,t) via one exponential wait followed by the branching formula."""
    assert isinstance(r, Q) and isinstance(t, Q) and r >= 0
    if t <= r:
        return Q(1), Q(1)
    if r == 0:
        return Q(0), Q(0)
    k = ceil(r)-1
    theta, x = r-k, t-r
    rate = 1/theta-1
    lo, hi = exp_minus_bounds(x/theta)
    # H_{k-1}(theta+x-s) is an exponential times a polynomial in x-s.
    # Expand each term with nonnegative coefficients before integrating.
    for j in range(k):
        coeff = [Q(0)]*(j+1)
        if j == 0:
            coeff[0] = Q(1)
        else:
            for i in range(j):
                c = comb(j-1, i)*(theta+j)**(j-1-i)/factorial(j)
                coeff[i] += theta*c
                coeff[i+1] += c
        el, eh = exp_minus_bounds(x+theta+j)
        for i, c in enumerate(coeff):
            il, ih = integral_bounds(i, x, rate)
            assert il > 0
            lo += c*el*il/theta
            hi += c*eh*ih/theta
    assert Q(0) < lo <= hi and hi-lo < Q(1, 10**17)
    return lo, hi


def check_slopes():
    """Check all allowed chords on an eighth-grid, including integer seams."""
    total = ties = 0
    for i in range(1, 41):
        r = Q(i, 8)
        k = Q(ceil(r)-1)
        theta = r-k
        for j in range(33):
            t = r+Q(j, 8)
            lo, hi = value_bounds(r, t)
            kl, kh = value_bounds(k, t)
            ql, qh = (lo-kh)/theta, (hi-kl)/theta
            assert ql > 0
            for d in range(1, min(i, 8)+1):
                u = Q(d, 8)
                left, right = value_bounds(r-u, t)
                if u == theta:  # equality by the defining differential equation
                    assert left <= hi-u*ql and right >= lo-u*qh
                    ties += 1
                else:
                    assert right < lo-u*qh, (r, t, u)
                total += 1
    print(f'Chords checked: {total}, of which {ties} are defining equalities.')


@lru_cache(None)
def extreme_laws(max_outcome, p, unit):
    """Extreme distributions for mean p ticks on outcomes in quarter units.

    The probability simplex is cut by a single mean constraint. Its extreme
    points use one or two outcomes. Neither endpoint has to be zero.
    """
    assert unit % 4 == 0
    step = unit//4
    result = []
    for i in range(max_outcome+1):
        if i*step == p:
            result.append((i, i, Q(0)))
        for j in range(i+1, max_outcome+1):
            if i*step < p < j*step:
                result.append((i, j, Q(p-i*step, (j-i)*step)))
    assert result
    return result


def check_controls(unit):
    """Solve two different optimization problems, including overshooting steps.

    First impose a hard cap on the realized sum and maximize the chance
    of reaching the compensator threshold. Then impose a deterministic
    final compensator and maximize the chance of a small sum. Use no
    cutoff reduction and optimize over every conditional law on the grid.
    """
    checked = one_step = overshoot = 0
    gaps = []
    step = unit//4
    for hard_cap in (True, False):
        rows = []
        for i in range(0, 17 if hard_cap else 13):
            row = []
            rows.append(row)
            m = Q(i, 4)
            extra = int(not hard_cap)
            r = m+extra
            bound = min(4, i) if hard_cap else 4
            # Use a common maximum t. A large outcome can reduce the
            # allowance by more than its mean reduces the target.
            for j in range((7 if hard_cap else 6)*unit+1):
                a = Q(j, unit)
                t = a+extra
                if a <= m:
                    # A deterministic fill is feasible for multiples of 1/4.
                    # For a smaller fractional remainder randomize between
                    # adjacent quarter outcomes, both within the allowance.
                    row.append(Q(1))
                    continue
                if not bound:
                    row.append(Q(0))
                    continue
                lo, hi = value_bounds(r, t)
                best = Q(0)
                for p in range(1, min(bound*step, j)+1):
                    for x, y, w in extreme_laws(bound, p, unit):
                        def future(d):
                            return Q(0) if d > i else rows[i-d][j-p]

                        val = (1-w)*future(x)+w*future(y)
                        best = max(best, val)
                        if hard_cap:
                            # Direct one-step check at the proposed value,
                            # even if this action is never near the maximum.
                            s = t-Q(p, unit)
                            ux = value_bounds(r-Q(x, 4), s)[1]
                            uy = value_bounds(r-Q(y, 4), s)[1]
                            assert (1-w)*ux+w*uy < lo, (r, t, p, x, y)
                            one_step += 1
                            overshoot += s < r
                assert 0 <= best < lo, (hard_cap, r, t)
                row.append(best)
                checked += 1
                gaps.append(hi-best)
    print(f'Mean grid 1/{unit}: {checked} optima below the enclosure, '
          f'{one_step} one-step tests ({overshoot} overshoots).')
    return gaps


def check_examples():
    for r in range(1, 7):
        for x in (Q(1, 4), Q(1), Q(2), Q(4)):
            lo, hi = value_bounds(Q(r), r+x)
            # Compare the solution obtained via the integral with the
            # integer branching series, then with the coarser total-risk bound.
            l = h = Q(0)
            for j in range(r):
                c = x*(x+j)**(j-1)/factorial(j)
                el, eh = exp_minus_bounds(x+j)
                l += c*el
                h += c*eh
            assert lo <= h and l <= hi
            if r > 1:
                assert hi < exp_minus_bounds(x/r)[0]
    lo, hi = value_bounds(Q(3, 2), Q(2))
    l1, h1 = exp_minus_bounds(Q(1))
    l2, h2 = exp_minus_bounds(Q(3, 2))
    assert lo <= 3*h1-2*l2 and hi >= 3*l1-2*h2
    print('Integer identities, strict total-risk comparisons and fractional example passed.')


@lru_cache(None)
def gamma_call(k, a):
    """Bounds on E[(a-T_k)_+] and its right derivative for arrival times T_k."""
    if k == 0:
        return (a, a), (Q(1), Q(1))
    el, eh = exp_minus_bounds(a)
    weights = [a**i/factorial(i) for i in range(k)]
    poly = sum((k-i)*p for i, p in enumerate(weights))
    return ((a-k+el*poly, a-k+eh*poly),
            (1-eh*sum(weights), 1-el*sum(weights)))


@lru_cache(None)
def upper_bounds(r, a):
    """U(r,a) from arrival times, subtracting paths at their first missed gate.

    This calculation uses the branching law, independently of the Bellman
    recursion. Return an enclosure for U and for its derivative from inside
    [0,r]. At r=0 or a>r the derivative is unused.
    """
    assert isinstance(r, Q) and isinstance(a, Q) and min(r, a) >= 0
    if not r or a > r:
        return (Q(1), Q(1)), (None, None)
    k = ceil(r)-1
    theta = r-k
    (l, h), (dl, dh) = gamma_call(k, a)
    for j in range(k):
        x = theta+j
        if a <= x:
            break
        el, eh = exp_minus_bounds(x)
        c = theta*x**(j-1)/factorial(j)
        (v, w), (dv, dw) = gamma_call(k-j, a-x)
        assert min(v, dv) >= 0
        l -= c*eh*w
        h -= c*el*v
        dl -= c*eh*dw
        dh -= c*el*dv
    assert 0 <= h-l < theta*Q(1, 10**17)
    return (l/theta, h/theta), (dl/theta, dh/theta)


def check_upper_slopes():
    total = ties = match = 0
    for i in range(1, 41):
        r = Q(i, 8)
        k = Q(ceil(r)-1)
        # Two different representations for the common boundary slope.
        l, h = value_bounds(k, r)
        (vl, vh), (dl, dh) = upper_bounds(r, r)
        assert vl <= 1 <= vh and dl <= (1-l)/(r-k) and dh >= (1-h)/(r-k)
        match += 1
        for j in range(i):
            t = Q(j, 8)
            (l, h), (dl, dh) = upper_bounds(r, t)
            assert 0 <= l <= h < 1 and 0 <= dl <= dh
            for d in range(1, min(i, 8)+1):
                u = Q(d, 8)
                (left, right), _ = upper_bounds(r-u, t)
                if right >= l+u*dl:
                    # Check all possible equality cases explicitly.
                    assert left <= h+u*dh, (r, t, u)
                    assert (t == 0 and r > 1 or t == r-u or
                            u == 1 and t <= r-1 or
                            r <= 1 and t == 0 and u == r), (r, t, u)
                    ties += 1
                total += 1
    print(f'Upper chords: {total} ({ties} equalities), common slopes: {match}.')


def check_upper_controls(unit):
    """Upper-tail optimization, including distributions that overshoot the target."""
    step = unit//4
    rows = []
    gaps = []
    for i in range(17):
        row = []
        rows.append(row)
        r = Q(i, 4)
        for j in range(4*unit+1):
            a = Q(j, unit)
            if a >= r:
                row.append(Q(1))
                continue
            if not j:
                row.append(Q(0))
                continue
            best = max(
                (1-w)*rows[max(0, i-x)][j-p]+w*rows[max(0, i-y)][j-p]
                for p in range(1, min(j, unit)+1)
                for x, y, w in extreme_laws(4, p, unit))
            row.append(best)
            (lo, hi), _ = upper_bounds(r, a)
            if r <= 1:
                assert lo == best == hi == a/r
            else:
                assert best < lo, (r, a, best)
            if j % step == 0:
                gaps.append(hi-best)
    print(f'Upper tail with mean grid 1/{unit}: {sum(i*step-1 for i in range(1,17))} optima checked.')
    return gaps


def check_fixed_horizons():
    """Finite Bernoulli budgets, all stakes in eighths and horizons 1 to 7.

    Check upper and lower bounds on the exact optimum, using complementation
    of the binary process. The direct recursion never uses the Poisson formula.
    """
    unit = 8

    @lru_cache(None)
    def win(n, k, b):
        assert 0 <= b <= unit*n
        if k <= 0:
            return Q(1)
        if k > n:
            return Q(0)
        return max(((unit-p)*win(n-1, k, b-p)+p*win(n-1, k-1, b-p))/unit
                   for p in range(max(0, b-unit*(n-1)), min(unit, b)+1))

    count = 0
    for n in range(1, 8):
        for k in range(1, n+1):
            for b in range(1, k*unit):
                a = Q(b, unit)
                w = win(n, k, b)
                # The upper formula with k heads required. Its complementary
                # lower-tail problem permits n-k tails at budget n-a.
                (lo, hi), _ = upper_bounds(Q(k), a)
                low, _ = value_bounds(Q(n-k+1), n-a+1)
                assert w <= lo and w < low
                if k == 1:
                    assert w == hi == a
                if k == n:
                    # The best all-heads product splits grid ticks evenly.
                    p, rem = divmod(b, n)
                    assert w == Q(p**(n-rem)*(p+1)**rem, unit**n)
                count += 1
    assert win(3, 2, 12) == Q(5, 8)
    # A joint event cannot be substituted for an almost sure cap on S.
    example = Q(1, 4)+Q(1, 2)*Q(1, 4)
    assert win(4, 3, 16) >= example == Q(3, 8) > exp_minus_bounds(Q(1))[1]
    print(f'Fixed horizons: {count} optima compared to both infinite-horizon bounds.')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled.')
    check_examples()
    check_slopes()
    coarse, fine = check_controls(4), check_controls(8)
    # Match the same states on the two grids. With the finer mean mesh
    # the feasible strategies contain all actions from the coarser mesh.
    assert len(fine) == 2*len(coarse)
    assert all(f <= c for c, f in zip(coarse, fine[1::2]))
    check_upper_slopes()
    coarse, fine = check_upper_controls(4), check_upper_controls(8)
    assert len(coarse) == len(fine)
    assert all(f <= c for c, f in zip(coarse, fine))
    check_fixed_horizons()
    print('All bounded-observation checks passed.')
