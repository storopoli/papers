"""Exact finite-horizon checks for the binomial comparison in main.tex.

Use python3 finite_horizon.py with assertions enabled. All arithmetic
after the choice of integer grids is rational. No TeX installation needed.
"""
from fractions import Fraction as Q
from functools import lru_cache
from math import ceil, comb

from bounded_checks import extreme_laws


def call(n, k, a):
    """E[(B-k)_+] for B binomial with n trials and mean a."""
    p = a/n
    return sum((j-k)*comb(n, j)*p**j*(1-p)**(n-j) for j in range(k+1, n+1))


def first_hit(n, k, a, theta):
    """Reach k successes and spend all that remains in a final trial."""
    p = a/n
    return sum(comb(j-1, k-1)*p**k*(1-p)**(j-k) * ((n-j)*p/theta)
               for j in range(k, n))


def slope(n, theta):
    return (1-(1-theta/n)**n)/theta


def two(n, theta, a):
    if a >= 1+theta:
        return Q(1)
    if a <= theta*n/(n-1):
        return (a-1+(1-a/n)**n)/theta
    return 1-slope(n-1, theta)*(1+theta-a)


def check_strategy():
    """Compare two expressions for the success probability without optimization."""
    checked = 0
    for n in range(2, 15):
        for k in range(1, n):
            for theta in (Q(1,7), Q(1,3), Q(5,8), Q(1)):
                limit = n*theta/(n-k)
                for j in range(11):
                    a = limit*j/10
                    assert (n-k)*a/n <= theta
                    assert first_hit(n, k, a, theta) == call(n, k, a)/theta
                    checked += 1
        for i in range(1, 21):
            theta = Q(i, 20)
            t = n*theta/(n-1)
            assert two(n, theta, t) == 1-slope(n-1, theta)*(1+theta-t)
            assert slope(n, theta) <= slope(n-1, theta) <= 1
            if i > 1:
                assert slope(n, theta) < slope(n, theta-Q(1,20))
            for j in range(11):
                a = theta+Q(j,10)
                assert 1-two(n, theta, a) >= slope(n, theta)*(1+theta-a)
        assert two(n, Q(1), Q(1)) == Q(n-1,n)**n
        assert two(n, Q(1,2), Q(1)) == (1-Q(1,2*(n-1)))**(n-1)
    print(checked, 'first-hit identities. All joins and auxiliary slope bounds passed.')


def check_ties():
    """Fractional first moves can give equality in the convex comparison.

    With two steps, take X_1 = z and X_2 Bernoulli(z). For z >= 1/2
    the chance of reaching 1.5 equals z and the expected excess over
    one is z**2, exactly the binomial moment. Only the endpoint z = 1/2
    also attains the probability bound for this threshold.
    """
    for j in range(50, 76):
        z = Q(j, 100)
        assert call(2, 1, 2*z) == z*z
        assert z <= two(2, Q(1,2), 2*z) <= 2*z*z
        if j == 50:
            assert z == two(2, Q(1,2), 2*z) == 2*z*z
        else:
            assert z < two(2, Q(1,2), 2*z) < 2*z*z
    print('26 fractional first moves with equality in the convex comparison checked.')


def check_catalogues():
    """Independently optimize both policies for the same finite catalogues."""
    for n in range(2, 16):
        # A project costing j ticks has independent success probability j/n.
        coins = (1,)*n + tuple(range(1, n))

        @lru_cache(None)
        def adapt(coins, left, need):
            if not need:
                return Q(1)
            best = Q(0)
            for i, j in enumerate(coins):
                if j > left:
                    break
                if i and coins[i-1] == j:
                    continue
                tail = coins[:i]+coins[i+1:]
                val = (j*adapt(tail,left-j,need-1)+(n-j)*adapt(tail,left-j,need))/n
                best = max(best, val)
            return best

        def fixed(coins, left, p0, p1):
            best = 1-p0-p1
            for i, j in enumerate(coins):
                if j > left:
                    break
                if i and coins[i-1] == j:
                    continue
                p = Q(j,n)
                best = max(best, fixed(coins[i+1:], left-j,
                                       (1-p)*p0, (1-p)*p1+p*p0))
            return best

        q = Q(n-1,n)
        assert adapt(coins,n,2) == q**n
        assert fixed(coins,n,Q(1),Q(0)) == 1-q**n-q**(n-1)
    print('All fixed and adaptive optima on 14 project catalogues agree.')


def grid_check(unit, horizon):
    """Optimize by dynamic programming, without assuming the optimal policy.

    Targets and possible outcomes are in quarters. At each state consider
    every allowed mean in units of 1/unit, then every extreme distribution
    with that mean. This permits random positive outcomes strictly below one.
    """
    @lru_cache(None)
    def value(n, i, b):
        if i <= 0:
            return Q(1)
        if i > 4*n or b == 0:
            return Q(0)
        best = Q(0)
        for p in range(max(0, b-(n-1)*unit), min(unit, b)+1):
            q = b-p
            for x, y, w in extreme_laws(4, p, unit):
                v0 = value(n-1, i-x, q)
                val = v0+w*(value(n-1, i-y, q)-v0)
                best = max(best, val)
        return best

    checked = reached = strict = second = 0
    for n in range(2, horizon+1):
        for i in range(5, 4*n+1):
            r = Q(i, 4)
            k = ceil(r)-1
            th = r-k
            seam = n*th/(n-k)
            for b in range(i*unit//4+1):
                a = Q(b, unit)
                v = value(n, i, b)
                bound = call(n, k, a)/th
                assert v <= bound, (n,r,a,v,bound)
                checked += 1
                if a <= seam:
                    if b % n == 0:
                        assert v == bound
                        reached += 1
                else:
                    assert v < bound
                    strict += 1
                if k == 1:
                    sharp = two(n,th,a)
                    assert v <= sharp, (n,r,a,v,sharp)
                    if a > seam and (th*unit/(n-1)).denominator == 1:
                        assert v == sharp, (n,r,a,v,sharp)
                        second += 1
    print('Grid 1/%d:'%unit, checked, 'optima,', reached,
          'attainable first branches,', strict, 'strict comparisons,',
          second, 'attainable second branches.')
    return checked, reached, strict, second


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled.')
    check_strategy()
    check_ties()
    check_catalogues()
    stats = [grid_check(u,n) for u,n in ((8,7),(12,6),(24,5))]
    print('Total counts', *map(sum, zip(*stats)))
    print('All finite-horizon checks passed.')

