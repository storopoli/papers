# Certified enclosures for the two limit integrals
#   I1 = ∫∫ w^2 / ((t^2+w^2)(1+w^2) cosh x) * R1(x, ω) dw dx,   t = tanh x, ω = sqrt(2 + w^2/t^2)
#   I2 = ∫∫ (v^2 (cosh x - 1) + cosh x) / ((1+v^2)(cosh^2 x + v^2 sinh^2 x)) * R2(x, ω) dv dx,   ω = sqrt(2 + v^2)
# with  R1(x,ω) = [sinh(ωx)/ω + (cosh(ωx)-1)/ω^2 + 1] / [cosh(ωx) + sinh(ωx)/ω],
#       R2(x,ω) = 1 / [cosh(ωx) + sinh(ωx)/ω],
# so that p1 = 1 - (2/π) I1 and p2 = 1 - (2/π) I2.
#
# Method: upper and lower Riemann sums on a geometric grid. Every factor of each integrand is monotone
# in each variable (see the paper, Appendix A), so on each box the integrand is bounded above and below
# by evaluating the factors at suitable corners. All formulas are written without subtractive
# cancellation; the sums are inflated/deflated by a relative 1e-9 to absorb floating-point rounding.
using Printf
R1(x, ω) = (X = ω*x; a = -expm1(-2X); b = -expm1(-X); E = exp(-X);
            (a/ω + b^2/ω^2 + 2E) / ((1 + E^2) + a/ω))
R2(x, ω) = (X = ω*x; a = -expm1(-2X); E = exp(-X); 2E / ((1 + E^2) + a/ω))
geo(lo, hi, ρ) = (n = ceil(Int, log(hi/lo)/log(ρ)); [lo * (hi/lo)^(k/n) for k in 0:n])

function bounds_I1(ρ; xmin=1e-8, xmax=45.0, wmin=1e-8, wmax=1e6)
    xs = geo(xmin, xmax, ρ); ws = geo(wmin, wmax, ρ)
    up = zeros(length(xs)-1); lo = zeros(length(xs)-1)
    Threads.@threads for i in 1:length(xs)-1
        x0, x1 = xs[i], xs[i+1]; t0, t1 = tanh(x0), tanh(x1); ic0, ic1 = 1/cosh(x0), 1/cosh(x1)
        u = 0.0; l = 0.0
        for j in 1:length(ws)-1
            w0, w1 = ws[j], ws[j+1]; dw = w1 - w0
            u += dw * (w1^2/(t0^2 + w1^2)) / (1 + w0^2) * ic0 * R1(x0, sqrt(2 + (w0/t1)^2))
            l += dw * (w0^2/(t1^2 + w0^2)) / (1 + w1^2) * ic1 * R1(x1, sqrt(2 + (w1/t0)^2))
        end
        up[i] = u*(x1-x0); lo[i] = l*(x1-x0)
    end
    # tails for the upper bound: integrand <= 1/((1+w^2) cosh x)
    tail = xmin*(pi/2) + wmin*(pi/2) + (pi/2)/wmax + pi*exp(-xmax)
    return sum(lo)*(1-1e-9), sum(up)*(1+1e-9) + tail
end

function bounds_I2(ρ; xmin=1e-8, xmax=35.0, vmin=1e-8, vmax=2e3)
    xs = geo(xmin, xmax, ρ); vs = geo(vmin, vmax, ρ)
    up = zeros(length(xs)-1); lo = zeros(length(xs)-1)
    Threads.@threads for i in 1:length(xs)-1
        x0, x1 = xs[i], xs[i+1]
        c0, c1 = cosh(x0), cosh(x1); s0, s1 = sinh(x0), sinh(x1)
        cm0, cm1 = 2sinh(x0/2)^2, 2sinh(x1/2)^2          # cosh x - 1
        u = 0.0; l = 0.0
        for j in 1:length(vs)-1
            v0, v1 = vs[j], vs[j+1]; dv = v1 - v0
            u += dv * (v1^2*cm1 + c1) / ((1 + v0^2) * (c0^2 + v0^2*s0^2)) * R2(x0, sqrt(2 + v0^2))
            l += dv * (v0^2*cm0 + c0) / ((1 + v1^2) * (c1^2 + v1^2*s1^2)) * R2(x1, sqrt(2 + v1^2))
        end
        up[i] = u*(x1-x0); lo[i] = l*(x1-x0)
    end
    # tails for the upper bound: integrand <= 2 exp(-ω x)/(1+v^2), ω >= max(v, sqrt 2)
    tail = xmin*(pi/2) + vmin*pi/(2sqrt(2)) + 1/vmax^2 + (pi/sqrt(2))*exp(-sqrt(2)*xmax)
    return sum(lo)*(1-1e-9), sum(up)*(1+1e-9) + tail
end

ρ = length(ARGS) >= 1 ? parse(Float64, ARGS[1]) : 1.002
for (name, f) in (("I1", bounds_I1), ("I2", bounds_I2))
    lo, up = f(ρ)
    @printf("%s in [%.6f, %.6f]   =>   p = 1 - (2/pi) %s in [%.6f, %.6f]\n", name, lo, up, name, 1 - 2up/pi, 1 - 2lo/pi)
end
