# Known answers. Two families of posteriors in the benchmark have marginal distributions in closed form: coins with
# uniform priors (Beta) and normal linear regressions with flat priors on (β, σ), where β has Student's t marginals
# and SSE/σ² has a χ² distribution, both with n - k - 1 degrees of freedom. Compares the estimates of the benchmark
# with them, at the benchmark's own points q.
# Columns: ..., exact probability, bias and sd over the chains of both estimates, ratios of variances and of mean squares.
# The design matrices follow Stan programs from posteriordb, Copyright (c) 2011-2024, Stan Developers and their Assignees,
# BSD 3-Clause licence (THIRD_PARTY.md in the benchmark repository).
# usage: julia --project=../turing exact.jl <dump dir> <data dir> <index.tsv> <out.tsv> <out.toml>
using Serialization, Statistics, Printf, LinearAlgebra, JSON, Turing.Distributions
centre(v) = v .- mean(v); one1(v) = ones(length(v))
"Response and design matrix, as in the Stan program; nothing if the posterior has no closed form."
function design(model, D)
    v(k) = Float64.(D[k]); y(k, f = identity) = f.(v(k)); L(k) = log.(v(k))
    model == "earn_height" && return y("earn"), [one1(v("earn")) v("height")]
    model == "log10earn_height" && return y("earn", log10), [one1(v("earn")) v("height")]
    model == "logearn_height" && return L("earn"), [one1(v("earn")) v("height")]
    model == "logearn_height_male" && return L("earn"), [one1(v("earn")) v("height") v("male")]
    model == "logearn_logheight_male" && return L("earn"), [one1(v("earn")) L("height") v("male")]
    model == "logearn_interaction" && return L("earn"), [one1(v("earn")) v("height") v("male") v("height") .* v("male")]
    if model == "logearn_interaction_z"; h = centre(v("height")) ./ std(v("height")); return L("earn"), [one1(h) h v("male") h .* v("male")]; end
    if model in ("kidscore_interaction_c", "kidscore_interaction_c2", "kidscore_interaction_z")
        a, b = v("mom_hs"), v("mom_iq")
        a, b = endswith(model, "c2") ? (a .- 0.5, b .- 100) : endswith(model, "z") ? (centre(a) ./ 2std(a), centre(b) ./ 2std(b)) : (centre(a), centre(b))
        return y("kid_score"), [one1(a) a b a .* b]
    end
    if model == "kidscore_mom_work"; w = v("mom_work"); return y("kid_score"), [one1(w) w .== 2 w .== 3 w .== 4]; end
    if model == "nes"; a = v("age_discrete"); return y("partyid7"), [one1(a) v("real_ideo") v("race_adj") a .== 2 a .== 3 a .== 4 v("educ1") v("gender") v("income")]; end
    model == "sesame_one_pred_a" && return y("watched"), [one1(v("watched")) v("encouraged")]
    model == "mesquite" && return y("weight"), [one1(v("weight")) v("diam1") v("diam2") v("canopy_height") v("total_height") v("density") v("group")]
    startswith(model, "logmesquite") || return nothing
    model == "logmesquite" && return L("weight"), [one1(v("weight")) L("diam1") L("diam2") L("canopy_height") L("total_height") L("density") v("group")]
    vol, area, shape = L("diam1") .+ L("diam2") .+ L("canopy_height"), L("diam1") .+ L("diam2"), L("diam1") .- L("diam2"); o = one1(vol)
    model == "logmesquite_logvolume" && return L("weight"), [o vol]
    model == "logmesquite_logva" && return L("weight"), [o vol area v("group")]
    model == "logmesquite_logvas" && return L("weight"), [o vol area shape L("total_height") L("density") v("group")]
    model == "logmesquite_logvash" && return L("weight"), [o vol area shape L("total_height") v("group")]
end
"P(x_j ≤ q) on the unconstrained scale, as a function of (j, q); nothing if unknown."
function exactcdf(model, D)
    logistic(q) = 1 / (1 + exp(-q)); coin(k, n) = Beta(1 + k, 1 + n - k)
    model == "Rate_1_model" && return (j, q) -> cdf(coin(D["k"], D["n"]), logistic(q))
    model == "Rate_2_model" && return (j, q) -> cdf(coin(D["k$j"], D["n$j"]), logistic(q))
    model in ("Rate_3_model", "Rate_5_model") && return (j, q) -> cdf(coin(D["k1"] + D["k2"], D["n1"] + D["n2"]), logistic(q))
    r = design(model, D); r === nothing && return nothing
    y, X = r; k = size(X, 2); ν = length(y) - k - 1; Q = qr(Matrix{Float64}(X)); b = Q \ y; sse = sum(abs2, y - X * b); Ri = inv(UpperTriangular(Q.R)); s = [sqrt(sse / ν * sum(abs2, Ri[i, :])) for i in 1:k]
    (j, q) -> j <= k ? cdf(TDist(ν), (q - b[j]) / s[j]) : ccdf(Chisq(ν), sse / exp(2q))
end
if abspath(PROGRAM_FILE) == @__FILE__            # so that other scripts can include the functions
const DU, DATA, IDX, OUT, NUM = ARGS; rows = []
open(OUT, "w") do io
    println(io, "posterior\tcoordinate\tlevel\tkind\texact\tbias_plain\tsd_plain\tbias_corrected\tsd_corrected\tgain_variance\tgain_mse\tz_plain\tz_corrected")
    for l in eachline(IDX)
        n, model = String.(split(l, '\t')[1:2]); f = joinpath(DU, "$n.jls"); isfile(f) || continue
        F = exactcdf(model, JSON.parsefile(joinpath(DATA, "$n.data.json"))); F === nothing && continue; D = deserialize(f); d = maximum(o.j for o in D)
        for o in D, (k, lev) in ((3, "0.05"), (4, "0.50"), (5, "0.95"))
            t = F(o.j, o.qs[k-2]); p, g = o.E[1, k, :] .- t, o.E[3, k, :] .- t; R = length(p); kind = startswith(model, "Rate") ? "coin" : o.j == d ? "log sigma" : "coefficient"
            push!(rows, (; n, kind, lev, t, p, g, gv = var(p) / var(g), gm = mean(abs2, p) / mean(abs2, g), zp = mean(p) / (std(p) / sqrt(R)), zg = mean(g) / (std(g) / sqrt(R))))
            @printf(io, "%s\t%d\t%s\t%s\t%.8f\t%.3g\t%.3g\t%.3g\t%.3g\t%.5g\t%.5g\t%.2f\t%.2f\n", n, o.j, lev, kind, t, mean(p), std(p), mean(g), std(g), rows[end].gv, rows[end].gm, rows[end].zp, rows[end].zg)
        end
    end
end
rmse(v) = sqrt(mean(abs2, v)); r = rows
open(NUM, "w") do io
    p(k, v) = println(io, k, " = ", v isa Integer ? v : @sprintf("%.4g", v)); p("posteriors", length(unique(x.n for x in r))); p("regressions", length(unique(x.n for x in r if x.kind != "coin"))); p("quantiles", length(r))
    p("gain_variance_median", median(x.gv for x in r)); p("gain_mse_median", median(x.gm for x in r)); p("ratio_median", median(x.gv / x.gm for x in r)); p("ratio_max", maximum(x.gv / x.gm for x in r)); p("mse_worse", count(x -> x.gm < 1, r))
    p("corrected_over2", count(x -> abs(x.zg) > 2, r)); p("plain_over2", count(x -> abs(x.zp) > 2, r)); p("bias_max", maximum(abs(mean(x.g)) for x in r)); p("bias_over_sd_max", maximum(abs(mean(x.g)) / std(x.g) for x in r))
    for k in ("coin", "coefficient", "log sigma"); q = [x for x in r if x.kind == k]; s = replace(k, ' ' => '_')
        p("$(s)_quantiles", length(q)); p("$(s)_rmse_plain", median(rmse(x.p) for x in q)); p("$(s)_rmse_corrected", median(rmse(x.g) for x in q)); p("$(s)_rmse_corrected_max", maximum(rmse(x.g) for x in q)); p("$(s)_bias_max", maximum(abs(mean(x.g)) for x in q)); p("$(s)_gain_mse", median(x.gm for x in q)); end
end
end
