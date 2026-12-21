"""Reproduce the tables and test identities in the note. Python 3, standard library."""
from math import exp, log, log1p, lgamma, fsum, sqrt
from statistics import NormalDist


def mass(k, a):
    if k < 0:
        return 0.
    if not a:
        return float(k == 0)
    return exp(k*log(a)-a-lgamma(k+1))


def poisson(m, a):
    return fsum(mass(k, a) for k in range(m+1))


def crossing(b):
    """First-hit recursion for a finite set of thresholds, including the reduction."""
    m = len(b)-1
    c = list(b)
    for k in reversed(range(m)):
        c[k] = min(c[k], c[k+1]-1)
    if c[0] <= 0:
        return 1.
    hit = []
    for k, t in enumerate(c):
        hit.append(mass(k,t)-fsum(h*mass(k-i,t-c[i]) for i,h in enumerate(hit)))
    return fsum(hit)


def critical(m, x):
    if x == 0:
        return 1.
    return fsum(x/(x+k)*mass(k,x+k) for k in range(m+1))


def freedman(m, a):
    """1973 exponential inequality for the lower tail."""
    if a <= m:
        return 1.
    return exp(m*log(a/m)+m-a) if m else exp(-a)


def root(f, alpha):
    lo, hi = 0., 1.
    while f(hi) > alpha:
        hi *= 2
    for _ in range(60):
        mid = (lo+hi)/2
        if f(mid) > alpha:
            lo = mid
        else:
            hi = mid
    return (lo+hi)/2


def sensitivity(m, a):
    """Evaluate the binomial integral using only nonnegative summands.

    With u = j/a < 1, substitute t = u*s in the term for j and
    expand (1-u*s)^(m-j) as ((1-u)+u*(1-s))^(m-j). Termwise beta
    integration gives E[(K-j+1)_+/(K+1)] for K ~ Bin(m,u).
    When j >= a, integrate the whole beta polynomial on [0,1].
    """
    logfac = [lgamma(k+1) for k in range(m+1)]

    def contribution(j):
        if j >= a:
            return 1-a/(m+1)
        u = j/a
        if u == 1:  # roundoff at the endpoint
            return (m-j+1)/(m+1)
        lp, lq = log(u), log1p(-u)
        return fsum((k-j+1)/(k+1) * exp(logfac[m]-logfac[k]-logfac[m-k]
                                       + k*lp+(m-k)*lq)
                    for k in range(j, m+1))

    return .5*fsum(contribution(j) for j in range(1, m+1))


def grid_value(m, ticks, cap, unit):
    """Floating-point Bellman optimization on a grid, independent of the formula.
    ticks = total integer budget, cap = maximum integer stake, unit = ticks per 1.
    For each possible number of further events allowed, solve in increasing budget.
    """
    prev = [0.]*(ticks+1)
    for _ in range(m+1):
        curr = [1.]
        for t in range(1,ticks+1):
            curr.append(max(curr[t-h]+(h/unit)*(prev[t-h]-curr[t-h])
                            for h in range(1,min(cap,t)+1)))
        prev = curr
    return prev[-1]


def grid_crossing(levels, unit):
    """Grid control for possibly irregular boundaries, optimizing every stake."""
    top = max(levels)
    nxt = [0.]*(top+unit+1)
    for goal in reversed(levels):
        v = [1.]*(top+unit+1)
        for t in reversed(range(goal)):
            v[t] = max(v[t+h]+(h/unit)*(nxt[t+h]-v[t+h])
                       for h in range(1,unit+1))
        nxt = v
    return nxt[0]


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled.')
    assert abs(.7**2 + .3*.35**2 - .52675) < 1e-14
    print('alpha m poisson adaptive freedman offset second_order sensitivity')
    for alpha in (.5,.05):
        z = NormalDist().inv_cdf(1-alpha/2)
        for m in (0,1,2,5,10,100,1000):
            a = root(lambda t: poisson(m,t),alpha)
            x = root(lambda t: critical(m,t),alpha)
            upper = root(lambda t: freedman(m,t),alpha)
            assert (m == 0 and abs(upper-x) < 1e-14) or a < m+x < upper
            if m <= 10:
                assert abs(crossing([m+x]*(m+1))-alpha) < 2e-13
            print(alpha,m,*('%0.7f'%v for v in (a,m+x,upper,x,z*sqrt(m)+z*z/3,
                                                sensitivity(m,a))))
    print('irregular boundaries, exact, grid values')
    for b in [[1.5,2.,4.5,5.25],[1.,2.25,4.],[3.,5.,4.],[1.,3.,1.5]]:
        r = crossing(b)
        g = [grid_crossing([round(x*n) for x in b],n) for n in (16,64,256)]
        print(b,r,*g)
        assert all(g[i] <= g[i+1]+1e-12 for i in range(2))
        assert g[-1] <= r+1e-12 and r-g[-1]<.004
    print('m a cap mesh grid optimum scaled change predicted limit')
    for m,a in [(1,2),(2,3)]:
        base = poisson(m,a)
        target = sensitivity(m,a)*mass(m,a)
        last = 1.
        for r in (4,8,16,32):
            u = r*r*4
            val = grid_value(m,a*u,u//r,u)
            scaled = (val-base)*r
            print(m,a,1/r,1/u,'%.9f %.8f %.8f'%(val,scaled,target))
            assert abs(scaled-target) < last
            last = abs(scaled-target)
        assert last < .002
    print('Checks passed.')
    from random import Random
    rng = Random(621)
    for _ in range(60):
        b = [i+rng.randint(-1,15)/4 for i in range(rng.randint(1,7))]
        exact = crossing(b)
        coarse, fine = (grid_crossing([int(t*n) for t in b],n) for n in (16,64))
        assert coarse <= fine+1e-12 and fine <= exact+1e-12
        assert exact-fine < .02
    for m in range(21):
        for x in (.01,.5,1.5,4.0,12.):
            assert abs(critical(m,x)-crossing([m+x]*(m+1))) < 1e-12
    print('60 seeded boundary optimizations and 105 branching identities passed.')
