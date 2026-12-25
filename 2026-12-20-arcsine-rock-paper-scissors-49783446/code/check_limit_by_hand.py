"""Numerical check of every step in Appendix C of the paper (p_1, p_2 > 1/2 by hand).

The proof does not use this script, and the bounds are also proved in
ArcsineCycle/ArcsineCycle/Limit.lean. It is a safeguard against slips in the text.
Run with:  python3 check_limit_by_hand.py   (needs mpmath, numpy and sympy)
"""
import mpmath as mp
import numpy as np
import sympy as sp

mp.mp.dps = 20
pi = mp.pi
ok = True


def report(name, value, target, tol=1e-9):
    """Compare a quadrature value with the closed form in the text."""
    global ok
    good = abs(value - target) < tol
    ok &= good
    print(f"{'ok  ' if good else 'FAIL'} {name}: {mp.nstr(value, 12)} vs {mp.nstr(target, 12)}")


def holds(name, slack):
    """Check that an array of slacks (right side minus left side) is non-negative."""
    global ok
    m = float(np.min(slack))
    good = m >= -1e-12
    ok &= good
    print(f"{'ok  ' if good else 'FAIL'} {name}: smallest slack {m:.3e}")


def exact(name, expr):
    """Check that a symbolic expression vanishes identically."""
    global ok
    good = sp.simplify(expr) == 0
    ok &= good
    print(f"{'ok  ' if good else 'FAIL'} {name}: exact identity")


# ---------------------------------------------------------------- grids and notation
v = np.concatenate([np.geomspace(1e-3, 0.1, 40), np.linspace(0.1, 5, 150),
                    np.geomspace(5, 1e3, 60)])[:, None]
u = np.concatenate([np.geomspace(1e-3, 0.05, 40), np.linspace(0.05, 12, 1200)])[None, :]
r, w = np.sqrt(1 + v**2), np.sqrt(2 + v**2)
q, s = 1 / r, v / r
a = w / r
x = u / r
sh, cm1 = np.sinh(x), 2 * np.sinh(x / 2)**2  # cm1 = cosh x - 1 without cancellation
ch = 1 + cm1
K1 = v**2 * sh / ((1 + v**2) * (ch**2 + v**2 * sh**2))
K2 = (v**2 * cm1 + ch) / ((1 + v**2) * (ch**2 + v**2 * sh**2))
holds("K1 in terms of r and s", 1e-12 - abs(K1 * (1 + r**2 * sh**2) / (s**2 * sh) - 1))
holds("K2 in terms of r and q", 1e-12 - abs(K2 * (1 + r**2 * sh**2) / (q**2 * (r**2 * cm1 + 1)) - 1))

# ---------------------------------------------------------------- game A
C, S = np.cosh(w * x), np.sinh(w * x)
Cm1 = 2 * np.sinh(w * x / 2)**2
R1 = (w * S + Cm1 + w**2) / (w * (w * C + S))
holds("R1 <= 1/w + (1-1/w) sech", 1e-12 + 1 / w + (1 - 1 / w) / C - R1)
holds("difference in closed form", 1e-12 - abs(1 / w + (1 - 1 / w) / C - R1
                                               - (w - 1) * np.exp(-w * x) * Cm1 / (w * C * (w * C + S))))
holds("K1 sech <= s^2 x (relative)", s**2 * x * C / K1 - 1)
holds("K1 <= s^2/(2r)", s**2 / (2 * r) - K1)
z = np.linspace(0, 20, 4001)
holds("arctan sinh z >= z - z^3/6", np.arctan(np.sinh(z)) - z + z**3 / 6)


def funcs(vv):
    """K1, K2, R1, R2 as mpmath functions of x."""
    rr, ww = mp.sqrt(1 + vv**2), mp.sqrt(2 + vv**2)
    den = lambda t: (1 + vv**2) * (mp.cosh(t)**2 + vv**2 * mp.sinh(t)**2)
    k1 = lambda t: vv**2 * mp.sinh(t) / den(t)
    k2 = lambda t: (vv**2 * (mp.cosh(t) - 1) + mp.cosh(t)) / den(t)
    r1 = lambda t: (ww * mp.sinh(ww * t) + mp.cosh(ww * t) - 1 + ww**2) / (ww * (ww * mp.cosh(ww * t) + mp.sinh(ww * t)))
    r2 = lambda t: ww / (ww * mp.cosh(ww * t) + mp.sinh(ww * t))
    return rr, ww, k1, k2, r1, r2


cells = [0, 0.5, 1, 2, 4, 8, 16, 40]  # in units of 1/r
slackA = []
for vv in (mp.mpf("0.05"), mp.mpf("0.3"), mp.mpf(1), mp.mpf(3), mp.mpf(12), mp.mpf(80)):
    rr, ww, k1, k2, r1, r2 = funcs(vv)
    pts = [c / rr for c in cells]
    report(f"int K1 dx at v={mp.nstr(vv, 3)}", mp.quad(k1, pts + [40]), vv * mp.asinh(vv) / rr**3)
    inner = mp.quad(lambda t: k1(t) / mp.cosh(ww * t), pts)
    slackA.append(float((vv**2 / rr**4) * (pi / 4 * rr / ww - mp.mpf("0.109")) - inner))
    report(f"int R2 dx at v={mp.nstr(vv, 3)}", mp.quad(r2, pts), (pi / 2 - mp.atan(1 / rr)) / rr)
holds("inner integral of J", np.array(slackA))
half = [0, 0.5, 1, 2, 5, 20, 100, 1000, mp.inf]
F = lambda t: mp.atan(t / mp.sqrt(2 + t**2)) + mp.asinh(t / mp.sqrt(2)) - mp.sqrt((2 + t**2) / (1 + t**2)) * mp.asinh(t)
for vv in (mp.mpf("0.3"), mp.mpf(2), mp.mpf(9)):
    report(f"antiderivative for L at v={mp.nstr(vv, 3)}", mp.diff(F, vv),
           vv * mp.asinh(vv) / (mp.sqrt(1 + vv**2)**3 * mp.sqrt(2 + vv**2)))
report("L", mp.quad(lambda t: t * mp.asinh(t) / (mp.sqrt(1 + t**2)**3 * mp.sqrt(2 + t**2)), half), pi / 4 - mp.log(2) / 2, 1e-7)
tt = np.linspace(0, 1, 2001)
holds("h upper bound", 5 / 7 + 2 * tt / 7 - 1 / np.sqrt(2 - tt))
holds("h^2 lower bound", 1 / (2 - tt) - (0.5 + tt / 4 + tt**2 / 8))
T, U = sp.symbols("t u")
exact("(5+2t)^2(2-t)-49", (5 + 2 * T)**2 * (2 - T) - 49 - (1 - T) * (1 + 16 * T + 4 * T**2))
report("int s^2 q^2 dv", mp.quad(lambda t: t**2 / (1 + t**2)**2, half), pi / 4)
report("int s^4 q^2 dv", mp.quad(lambda t: t**4 / (1 + t**2)**3, half), 3 * pi / 16)
d = mp.mpf("0.109")
J = 13 * pi**2 / 224 - d * pi / 4 - 197 * pi / 3360 + d * 31 / 105
major = lambda t: (lambda S2, Q: S2 * Q**2 * (pi / 4 * (5 + 2 * S2) / 7 - d)
                   - S2 * Q**3 * (pi / 4 * (mp.mpf(1) / 2 + S2 / 4 + S2**2 / 8) - d * (5 + 2 * S2) / 7))(
                       t**2 / (1 + t**2), 1 / mp.sqrt(1 + t**2))
report("bound for J", mp.quad(major, half), J)
L = pi / 4 - mp.log(2) / 2
holds("J < 0.33517, L < 0.43883, sum <= 0.774", np.array([float(0.33517 - J), float(0.43883 - L), float(0.774 - J - L)]))
holds("p_1 > 0.507", np.array([float(1 - 2 / pi * mp.mpf("0.774") - 0.507)]))

# ---------------------------------------------------------------- game B
e = (1 - r**2 * cm1**2) / (1 + r**2 * sh**2)
# 1 + e loses about five digits to cancellation at the right end of the grid
holds("K2 = q^2 (1+e)/2", 1e-9 - abs(K2 / (q**2 * (1 + e) / 2) - 1))
Cu, Su = np.cosh(u), np.sinh(u)
D = np.cosh(a * u) + q / a * np.sinh(a * u)
R2 = w / (w * C + S)
holds("R2 = 1/D", 1e-10 - abs(R2 * D - 1))
Y = u**2 / 4 * np.exp(u)
holds("bound for e", 1 / ((1 + u**2) * (1 + q**2 * u**4 / 4)) - e)
holds("lower bound for D (relative)", D / (Cu + q * Su + q**2 * u / 2 * Su) - 1)
holds("(u/2) S + (u^4/4) C >= Y (relative)", (u / 2 * Su + u**4 / 4 * Cu) / Y - 1)
holds("first lemma", 1 / ((1 + u**2) * (Cu + q * Su + q**2 * Y)) - e / D)
holds("chord lemma", (1 - q) / Cu + q / (np.exp(u) + Y) - 1 / (Cu + q * Su + q**2 * Y))
holds("bound for K2 R2 (relative)", q**2 / 2 * (1 / D + (1 - q) / ((1 + u**2) * (1 + u**2 / 2))
                                               + q * np.exp(-u) / ((1 + u**2) * (1 + u**2 / 4))) / (K2 * R2) - 1)
beta = pi - pi / mp.sqrt(2)
report("beta", mp.quad(lambda t: 1 / ((1 + t**2) * (1 + t**2 / 2)), half), beta)
P = 10 + 8 * U + 9 * U**2 + 6 * U**3
poly = sp.expand(10 * (sp.Rational(57, 10) * (P + sp.diff(P, U)) * (1 + U**2) * (4 + U**2) - 4 * P**2))
exact("degree 7 polynomial", poly - (104 - 472 * U + 1526 * U**2 - 1782 * U**3 + 1641 * U**4
                                     - 1128 * U**5 + 99 * U**6 + 342 * U**7))
V = 1 - U
exact("form on [0,1]", sp.expand(poly - (104 * V**7 + 256 * U * V**6 + 878 * U**2 * V**5 + 2408 * U**3 * V**4
                                         + 3973 * U**4 * V**3 + 3467 * U**5 * V**2 + 1164 * U**6 * V + 330 * U**7)))
exact("form on [1,oo)", sp.expand(poly.subs(U, 1 + T) - (330 + 1146 * T + 3413 * T**2 + 7452 * T**3 + 9456 * T**4
                                                       + 6648 * T**5 + 2493 * T**6 + 342 * T**7)))
Q1 = mp.quad(lambda t: mp.exp(-t) / ((1 + t**2) * (1 + t**2 / 4)), [0, 1, 3, 10, 50])
holds(f"third integral {mp.nstr(Q1, 6)} <= 0.57", np.array([float(mp.mpf("0.57") - Q1)]))
report("int (pi/2 - arctan q) q^3 dv",
       mp.quad(lambda t: (pi / 2 - mp.atan(1 / mp.sqrt(1 + t**2))) / mp.sqrt(1 + t**2)**3, half), beta)
B = beta - pi / 8 * (beta - mp.mpf("0.57"))
holds("bound for I_2 < 0.7827", np.array([float(mp.mpf("0.7827") - B)]))
holds("p_2 > 0.501", np.array([float(1 - 2 / pi * mp.mpf("0.7827") - 0.501)]))

# ---------------------------------------------------------------- the actual integrals, for comparison
nodes, weights = np.polynomial.legendre.leggauss(300)
phi, wphi = (nodes + 1) * np.pi / 4, weights * np.pi / 4  # v = tan(phi)
t, wt = (nodes + 1) / 2, weights / 2
uu, wu = t / (1 - t), wt / (1 - t)**2
I1 = I2 = 0.0
for p, wp in zip(phi, wphi):
    qq = np.cos(p)
    ww = np.sqrt(1 + qq**2) / qq
    y, Z = np.minimum(qq * uu, 300), np.minimum(ww * qq * uu, 300)
    I1 += wp * np.sum(wu * qq * (1 - qq**2) * np.sinh(y) / (np.sinh(y)**2 + qq**2)
                      * (ww * np.sinh(Z) + np.cosh(Z) - 1 + ww**2) / (ww * (ww * np.cosh(Z) + np.sinh(Z))))
    I2 += wp * np.sum(wu * qq * (2 * np.sinh(y / 2)**2 + qq**2) / (np.sinh(y)**2 + qq**2)
                      * ww / (ww * np.cosh(Z) + np.sinh(Z)))
holds("bounds exceed the integrals", np.array([0.774 - I1, 0.7827 - I2]))
print(f"     I_1 = {I1:.6f}, I_2 = {I2:.6f}")
print("ALL CHECKS PASSED" if ok else "SOME CHECK FAILED")
raise SystemExit(0 if ok else 1)
