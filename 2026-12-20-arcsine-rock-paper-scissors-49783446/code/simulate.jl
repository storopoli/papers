# Monte Carlo for the tournament among six statistics of an n-step symmetric random walk:
#   P+ = #{k : S_k > 0},  Tmax = first index of the maximum,  P- = #{k : S_k < 0},
#   Tmin = first index of the minimum,  G = last index at which the walk is at / crosses zero,  n - G.
# Usage: julia -t auto simulate.jl
using Random, Printf
const NAMES = ("P+", "Tmax", "P-", "Tmin", "G", "n-G")
@inline function step(rng, kind)
    kind == 1 && return rand(rng, Bool) ? 1.0 : -1.0          # simple random walk
    kind == 2 && return randn(rng)                             # Gaussian
    kind == 3 && return tan(pi*(rand(rng) - 0.5))              # Cauchy
    kind == 4 && return 2rand(rng) - 1                         # uniform on [-1,1]
    u = rand(rng); return (rand(rng, Bool) ? 1.0 : -1.0) / u^2 # very heavy tail (index 1/2)
end
@inline function onewalk(n, rng, kind)
    s = 0.0; M = 0.0; m = 0.0; U = 0; V = 0; pp = 0; pn = 0; G = 0
    for k in 1:n
        p = s
        s += step(rng, kind)
        if s > M; M = s; U = k; end
        if s < m; m = s; V = k; end
        pp += s > 0; pn += s < 0
        if s == 0 || (p != 0 && (p < 0) != (s < 0)); G = k; end
    end
    (pp, U, pn, V, G, n - G)
end
function tournament(n, N, kind)
    nt = Threads.nthreads()
    Ws = [zeros(Int, 6, 6) for _ in 1:nt]
    Threads.@threads for t in 1:nt
        local rng = Xoshiro(hash((n, kind, t))); local Wt = Ws[t]
        for _ in 1:(N ÷ nt)
            x = onewalk(n, rng, kind)
            for i in 1:6, j in 1:6; Wt[i, j] += x[i] > x[j]; end
        end
    end
    sum(Ws), (N ÷ nt) * nt
end
const KIND = ("simple", "Gaussian", "Cauchy", "uniform", "heavy(1/2)")
function report(n, N, kind; full=false)
    W, tot = tournament(n, N, kind)
    sh(i, j) = W[i, j] / (W[i, j] + W[j, i])
    @printf("%-10s n=%-6d N=%.1e  P+>Tmax %.4f  Tmax>P- %.4f  P->Tmin %.4f  Tmin>P+ %.4f  (shares of decisive games; s.e. %.4f)\n",
            KIND[kind], n, tot, sh(1,2), sh(2,3), sh(3,4), sh(4,1), 0.5/sqrt(tot))
    if full
        @printf("%8s", ""); for b in NAMES; @printf("%8s", b); end; println()
        for i in 1:6
            @printf("%8s", NAMES[i])
            for j in 1:6; i == j ? @printf("%8s", "-") : @printf("%8.4f", sh(i, j)); end
            println()
        end
    end
end
println("== small n, continuous symmetric step laws (universality check) ==")
for kind in (2, 3, 4, 5), n in (2, 3, 4, 5, 10, 30)
    report(n, 24_000_000, kind)
end
println("== large n ==")
report(10_000, 2_400_000, 1; full=true)
report(10_000, 2_400_000, 2; full=true)
report(10_000, 2_400_000, 3; full=true)
