# How two random balls meet, for standard Gaussian points in dimension d.
#
# Points are drawn directly from the definition; "disjoint" and "nested" are decided from
# |a+b-c-d|, |a-b| and |c-d|. For d = 1 and d = 2 the exact values are printed as well. The last
# column is the frequency with which the axis-parallel boxes with opposite corners A, B and
# C, D meet, to be compared with (2/3)^d.
#
# Run with:  julia -t4 gaussian_table.jl      (about twenty seconds)
using Random, Printf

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
println("samples per dimension: ", T * N, ", standard error at most ", round(0.5 / sqrt(T * N), sigdigits = 2))
println("  d  disjoint   nested    cross   balls meet  boxes meet  (2/3)^d")
for d in (1, 2, 3, 5, 10, 20)
    res = Vector{NTuple{3,Int}}(undef, T)
    Threads.@threads for t in 1:T
        res[t] = run(d, N, 1000d + t)
    end
    D, S, B = (sum(r[i] for r in res) / (T * N) for i in 1:3)
    @printf("%3d   %.4f    %.4f   %.4f    %.4f      %.4f     %.4f\n", d, D, S, 1 - D - S, 1 - D, B, (2 / 3)^d)
end
θ = acos(1 / 3)
@printf("exact, d = 2:  disjoint %.6f  nested %.6f  cross %.6f\n",
    1 / 2 - θ / (4 * sqrt(2)), 1 / 2 - (π - θ) / (4 * sqrt(2)), π / (4 * sqrt(2)))
