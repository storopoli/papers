# Secondary checks for the benchmarks: ESS and R-hat, the per-run rule, bias against the
# posteriordb reference draws, and timing. Reads the dumps written by est_worker.jl.
# R-hat is sqrt(1 + B/W), without the factor (n-1)/n in front of W, which changes it by 0.0005 at n = 1000.
# With SELFTEST=1 in the environment it also tries the bulk ESS on series with known ESS.
# usage: julia check.jl <draws dir> <dump dir> <reference dir> <index.tsv> <out.tsv> <chains>
using Serialization, Statistics, Printf
const DR, DU, RE, IDX, OUT, NCH = ARGS[1], ARGS[2], ARGS[3], ARGS[4], ARGS[5], parse(Int, ARGS[6])
# worst-coordinate ESS per 1,000 draws from all chains pooled, same batch-means formula as first/ess.jl
bm(x) = (b = 250; v = var([mean(@view x[(i-1)*b+1:i*b]) for i in 1:length(x)÷b]) * b; var(x) / v * 1000)
# what a user sees after one run: bulk ESS (rank-normalised, split halves, Geyer truncation), as in Stan
function Φinv(p)  # normal quantiles by P. J. Acklam's rational approximation, relative error below 1.2e-9
    a = (-39.69683028665376, 220.9460984245205, -275.9285104469687, 138.3577518672690, -30.66479806614716, 2.506628277459239)
    b = (-54.47609879822406, 161.5858368580409, -155.6989798598866, 66.80131188771972, -13.28068155288572, 1.0)
    c = (-0.007784894002430293, -0.3223964580411365, -2.400758277161838, -2.549732539343734, 4.374664141464968, 2.938163982698783)
    d = (0.007784695709041462, 0.3224671290700398, 2.445134137142996, 3.754408661907416, 1.0)
    tail(q) = evalpoly(q, reverse(c)) / evalpoly(q, reverse(d))
    p < 0.02425 && return tail(sqrt(-2log(p))); p > 1 - 0.02425 && return -tail(sqrt(-2log(1 - p)))
    q = p - 0.5; r = q * q; return q * evalpoly(r, reverse(a)) / evalpoly(r, reverse(b))
end
function bulkess(x)
    n = length(x); z = zeros(n); z[sortperm(x)] = [Φinv((i - 0.375) / (n + 0.25)) for i in 1:n]
    h = n ÷ 2; Z = (z[1:h], z[h+1:2h]); μ = mean.(Z); W = mean(var.(Z)); W > 0 || return 1.0
    V = (h - 1) / h * W + var(μ)
    ac(t) = mean(sum((Z[c][i] - μ[c]) * (Z[c][i+t] - μ[c]) for i in 1:h-t) / h for c in 1:2)
    ρ(t) = 1 - (W - ac(t) * h / (h - 1)) / V
    τ = 1.0 + 2ρ(1); prev = 1 + ρ(1); prev < 0 && return 2h * log10(2h); t = 2
    while t + 1 < h - 1
        P = ρ(t) + ρ(t + 1); P < 0 && break; P = min(P, prev); τ += 2P; prev = P; t += 2
    end
    return min(2h / max(τ, 1 / log10(2h)), 2h * log10(2h))
end
open(OUT, "w") do io
    println(io, "posterior\td\tess_pooled\trhat\tess_run_median\tess_run_min\tdivergences\tmaxtree\twarmup_s\tsampling_s\tcorrection_s_per_coord\tgrads_per_draw\tcoordinate\tlevel\tp_actual\tvar_plain\tvar_corrected\tvar_rule\truns_corrected\tz_corr_vs_plain\tp_reference\tz_corr_vs_reference\tz_plain_vs_reference")
    for l in eachline(IDX)
        n = split(l, '\t')[1]; isfile("$DU/$n.jls") || (println("missing $n"); continue)
        ch = [deserialize("$DR/$n.$c.jls") for c in 1:NCH if isfile("$DR/$n.$c.jls")]; X = reduce(hcat, c.Q for c in ch); d = size(X, 1); D = deserialize("$DU/$n.jls")
        ess = minimum(bm(X[j, :]) for j in 1:d); rh = maximum(j -> sqrt(1 + var([mean(c.Q[j, :]) for c in ch]) / mean(var(c.Q[j, :]) for c in ch)), 1:d)
        er = [minimum(bulkess(c.Q[j, :]) for j in 1:d) for c in ch]; ok = er .>= 100
        ref = isfile("$RE/$n.jls") ? deserialize("$RE/$n.jls") : nothing
        for D1 in D, (k, lev) in ((3, "q05"), (4, "q50"), (5, "q95"))
            p, g = D1.E[1, k, :], D1.E[3, k, :]; rule = ifelse.(ok, g, p); Δ = g .- p; R = length(p); pa = mean(X[D1.j, :] .<= D1.qs[k-2])
            zp = mean(Δ) / (std(Δ) / sqrt(R)); pr = zr = zq = NaN
            if ref !== nothing
                y = Float64.(ref[D1.j, :] .<= D1.qs[k-2]); pr = mean(y); sr = max(var([mean(@view y[(i-1)*100+1:i*100]) for i in 1:length(y)÷100]) / (length(y) ÷ 100), 1e-12)
                zr = (mean(g) - pr) / sqrt(sr + var(g) / R); zq = (mean(p) - pr) / sqrt(sr + var(p) / R)
            end
            @printf(io, "%s\t%d\t%.0f\t%.4f\t%.0f\t%.0f\t%d\t%d\t%.4g\t%.4g\t%.4g\t%.1f\t%d\t%s\t%.4f\t%.4g\t%.4g\t%.4g\t%d\t%.2f\t%.4f\t%.2f\t%.2f\n", n, d, ess, rh, median(er), minimum(er), sum(c.div for c in ch), sum(c.maxtree for c in ch),
                mean(c.warm for c in ch), mean(c.samp for c in ch), median(D1.tc), sum(c.gs for c in ch) / size(X, 2), D1.j, lev, pa, var(p), var(g), var(rule), sum(ok), zp, pr, zr, zq)
        end
    end
end
if get(ENV, "SELFTEST", "") == "1"   # AR(1) with ρ=0.8: ESS should be n(1-ρ)/(1+ρ) = n/9
    using Random; rng = Xoshiro(1); e = Float64[]
    for _ in 1:200; x = zeros(1000); x[1] = randn(rng) / 0.6; for i in 2:1000; x[i] = 0.8x[i-1] + randn(rng); end; push!(e, bulkess(x)); end
    @printf("bulk ESS self-test: mean %.0f, expected about 111; iid %.0f, expected about 1000\n", mean(e), mean(bulkess(randn(rng, 1000)) for _ in 1:200))
end
