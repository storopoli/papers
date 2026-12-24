# Stan against Turing on the posteriors that mix well with both, and the one quantile where the corrected and
# the plain estimate differ by more than four standard errors: the median of log σ in a regression with flat
# priors (Turing), where the exact answer is known.
# usage: julia --project=../turing compare.jl <stan_by_posterior.tsv> <turing_by_posterior.tsv> <data dir> <Turing dump dir> <out.toml>
using Statistics, LinearAlgebra, Serialization, Printf, JSON, Turing.Distributions
function table(f)
    L = [split(l, '\t') for l in eachline(f)]; h = Dict(String(k) => i for (i, k) in enumerate(L[1]))
    Dict(String(r[1]) => (gain = parse(Float64, r[h["gain_geomean"]]), group = r[h["group"]]) for r in L[2:end])
end
S, T = table(ARGS[1]), table(ARGS[2]); both = [n for n in keys(T) if T[n].group == "good" && S[n].group == "good"]
ratio = [T[n].gain / S[n].gain for n in both]
out = ["common" => length(both), "stan_median" => median(S[n].gain for n in both), "turing_median" => median(T[n].gain for n in both),
    "ratio_median" => median(ratio), "ratio_min" => minimum(ratio), "ratio_max" => maximum(ratio), "log_correlation" => cor([log(T[n].gain) for n in both], [log(S[n].gain) for n in both])]
# p(σ | y) ∝ σ^-n exp(-SSE/2σ²) after a flat prior on (β, σ), so SSE/σ² has a χ² distribution with n - k - 1 degrees of freedom
D = JSON.parsefile(joinpath(ARGS[3], "earnings-logearn_interaction.data.json")); v(k) = Float64.(D[k])
y = log.(v("earn")); X = [ones(length(y)) v("height") v("male") v("height") .* v("male")]; sse = sum(abs2, y - X * (qr(X) \ y))
o = last(deserialize(joinpath(ARGS[4], "earnings-logearn_interaction.jls"))); exact = ccdf(Chisq(length(y) - 5), sse / exp(2o.qs[2]))
for (k, a) in (("plain", 1), ("corrected", 3))
    e = o.E[a, 4, :]; push!(out, "outlier_$(k)_error" => abs(mean(e) - exact), "outlier_$(k)_z" => abs(mean(e) - exact) / (std(e) / sqrt(length(e))))
end
open(ARGS[5], "w") do io; for (k, x) in out; println(io, k, " = ", x isa Integer ? x : @sprintf("%.5g", x)); end; end
