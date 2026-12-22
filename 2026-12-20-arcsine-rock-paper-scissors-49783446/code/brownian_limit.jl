# High-accuracy (non-certified) evaluation of the limit constants
#   p1 = P(A > U) = 1 - (2/π) I1,   p2 = P(U > 1 - A) = 1 - (2/π) I2
# by composite Gauss-Legendre quadrature (see certified_bounds.jl for rigorous enclosures).
# Usage: julia brownian_limit.jl [nodes per panel]
using LinearAlgebra, Printf
function gauss_legendre(n)
    β = [k / sqrt(4k^2 - 1) for k in 1:n-1]
    E = eigen(SymTridiagonal(zeros(n), β))
    E.values, 2 .* E.vectors[1, :] .^ 2
end
const NODES = length(ARGS) >= 1 ? parse(Int, ARGS[1]) : 24
const XS, WS = gauss_legendre(NODES)
function quad(f, brk)
    s = 0.0
    for i in 1:length(brk)-1
        a, b = brk[i], brk[i+1]; h = (b - a) / 2; c = (a + b) / 2
        for (x, w) in zip(XS, WS); s += w * h * f(c + h * x); end
    end
    s
end
# inner variable φ = arctan(w) or arctan(v), panels refined geometrically toward both endpoints
const PB = sort!(unique!(vcat(0.0, [(pi/4) * 2.0^k for k in -40:0], [pi/2 - (pi/4) * 2.0^k for k in -40:-1], pi/2)))
const XB = vcat(0.0, [2.0^k for k in -30:6])
R1(x, ω) = (X = ω*x; a = -expm1(-2X); b = -expm1(-X); E = exp(-X); (a/ω + b^2/ω^2 + 2E) / ((1 + E^2) + a/ω))
R2(x, ω) = (X = ω*x; a = -expm1(-2X); E = exp(-X); 2E / ((1 + E^2) + a/ω))
function inner1(x)            # ∫ w^2/((t^2+w^2)(1+w^2)) R1 dw, with w = tan φ
    t = tanh(x)
    quad(PB) do φ
        w = tan(φ); (isfinite(w) && w < 1e150) || return 0.0
        w^2 / (t^2 + w^2) * R1(x, sqrt(2 + (w/t)^2))
    end / cosh(x)
end
function inner2(x)            # ∫ (v^2(cosh x-1)+cosh x)/((1+v^2)(cosh^2 x+v^2 sinh^2 x)) R2 dv, with v = tan φ
    c = cosh(x); th = tanh(x)
    quad(PB) do φ
        v = tan(φ); (isfinite(v) && v < 1e150) || return 0.0
        (v^2 * (1 - 1/c) + 1) / (c * (1 + v^2 * th^2)) * R2(x, sqrt(2 + v^2))
    end
end
I1 = quad(inner1, XB); I2 = quad(inner2, XB)
@printf("nodes per panel: %d\n", NODES)
@printf("I1 = %.12f   p1 = P(A > U)     = %.12f\n", I1, 1 - 2I1/pi)
@printf("I2 = %.12f   p2 = P(U > 1 - A) = %.12f\n", I2, 1 - 2I2/pi)
@printf("closed forms: 1 - 1/pi = %.12f,  2 - 2 ln 2 = %.12f\n", 1 - 1/pi, 2 - 2log(2))
# local time L and maximum M at time 1: joint law from the excursions at an exponential time
LM = quad(l -> (1 + tanh(l/2)) * exp(-l * (1 + coth(l)) / 2) / 2, XB)
@printf("P(L > M) = %.12f\n", LM)
