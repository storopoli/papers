# How two random balls meet, for standard Gaussian points in dimension d.
#
# Part 1 computes the probabilities by numerical integration. (A-B)/√2, (C-D)/√2 and
# (A+B-C-D)/2 are independent standard Gaussian vectors. If their lengths are r, s and w, the
# balls are disjoint iff √2 w > r + s and nested iff √2 w < |r - s|.
# Part 2 is a check by simulation. It draws the points and does not use the reduction above. The
# "boxes meet" column is the frequency with which the axis-parallel boxes with opposite corners
# A, B and C, D meet, to be compared with (2/3)^d.
#
# Run with:  julia -t4 gaussian_table.jl      (under a minute, Julia 1.13.4)
using Random, Printf

# log(2^(d/2-1) Γ(d/2)), the normalising constant of the chi density
logc(d) = (d / 2 - 1) * log(2) +
          (iseven(d) ? sum(log, 1:d÷2-1; init = 0.0) : log(π) / 2 + sum(log, 0.5:1:(d-2)/2; init = 0.0))
χ(d, x) = exp((d - 1) * log(x) - x^2 / 2 - logc(d))

# midpoint rule on [0, R]² for (r, s), with the distribution function of w on a matching grid
function integrate(d; R = 14.0, n = 5600)
    h = R / n
    p = [χ(d, (i - 0.5) * h) * h for i in 1:n]
    k = h / √2
    F = cumsum([0; [sum(χ(d, (i - 1 + (j - 0.5) / 8) * k) for j in 1:8) * k / 8 for i in 1:2n]])
    dis = nes = 0.0
    for i in 1:n, j in 1:n              # r + s = (i+j-1)h and |r - s| = |i-j|h
        dis += p[i] * p[j] * (1 - F[i+j])
        nes += p[i] * p[j] * F[abs(i - j)+1]
    end
    dis, nes
end

println("numerical integration")
println("  d  disjoint    nested     cross")
for d in (1, 2, 3, 5, 10, 20)
    D, S = integrate(d)
    @printf("%3d  %.6f  %.6f  %.6f\n", d, D, S, 1 - D - S)
end
θ = acos(1 / 3)
@printf("closed form, d = 2:  disjoint %.6f  nested %.6f  cross %.6f\n\n",
    1 / 2 - θ / (4 * sqrt(2)), 1 / 2 - (π - θ) / (4 * sqrt(2)), π / (4 * sqrt(2)))

function run(d, n, seed)
    rng = Xoshiro(seed)
    dis = nes = box = 0
    a, b, c, e = (zeros(d) for _ in 1:4)
    for _ in 1:n
        randn!(rng, a); randn!(rng, b); randn!(rng, c); randn!(rng, e)
        m = p = q = 0.0
        meet = true
        @inbounds for i in 1:d
            m += (a[i] + b[i] - c[i] - e[i])^2
            p += (a[i] - b[i])^2
            q += (c[i] - e[i])^2
            meet &= max(min(a[i], b[i]), min(c[i], e[i])) ≤ min(max(a[i], b[i]), max(c[i], e[i]))
        end
        m, p, q = sqrt(m), sqrt(p), sqrt(q)
        dis += m > p + q
        nes += m < abs(p - q)
        box += meet
    end
    (dis, nes, box)
end

const T = 40                 # independent streams, so the result does not depend on -t
const N = 250_000            # samples per stream
println("simulation, samples per dimension: ", T * N, ", standard error at most ", round(0.5 / sqrt(T * N), sigdigits = 2))
println("  d  disjoint   nested    cross   balls meet  boxes meet  (2/3)^d")
for d in (1, 2, 3, 5, 10, 20)
    res = Vector{NTuple{3,Int}}(undef, T)
    Threads.@threads for t in 1:T
        res[t] = run(d, N, 1000d + t)
    end
    D, S, B = (sum(r[i] for r in res) / (T * N) for i in 1:3)
    @printf("%3d   %.4f    %.4f   %.4f    %.4f      %.4f     %.4f\n", d, D, S, 1 - D - S, 1 - D, B, (2 / 3)^d)
end
