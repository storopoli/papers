# Exact probabilities by quadrature for two held-out posteriors with one or two parameters: `dogs_log`, whose uniform priors cut the
# density off at zero, and `Survey_model`. Compares them with the plain and corrected estimates at the points q of the benchmark.
# usage: julia --project=../turing heldout_exact.jl <run dir> <data dir> <out.tsv>
using JSON, Serialization, Statistics, Printf
const RUN, DATA, OUT = ARGS
logsumexp(v) = (m = maximum(v); m + log(sum(x -> exp(x - m), v)))
log1pexp(x) = x > 0 ? x + log1p(exp(-x)) : log1p(exp(x))
"Edges of the grid and marginal probabilities of its cells, for each parameter."
function dogs_log(D)
    y = reduce(hcat, [Int.(r) for r in D["y"]]); counts = Dict{NTuple{2,Int},Vector{Int}}()    # trials × dogs
    for dog in eachcol(y)
        avoided = shocked = 0
        for s in dog; c = get!(counts, (avoided, shocked), [0, 0]); c[1] += s; c[2] += 1; s == 1 ? (shocked += 1) : (avoided += 1); end
    end
    a = Float64[k[1] for k in keys(counts)]; b = Float64[k[2] for k in keys(counts)]; s = Float64[v[1] for v in values(counts)]; n = Float64[v[2] for v in values(counts)]
    logp(x, z) = (t = 0.0; @inbounds for i in eachindex(a); e = a[i] * x + b[i] * z; t += s[i] * e - n[i] * log1pexp(e); end; t)
    e1 = range(-0.8, 0.0; length = 601); e2 = range(0.0, 0.8; length = 1601); mid(e) = (e[1:end-1] .+ e[2:end]) ./ 2      # beta[1] < 0 < beta[2]
    L = [logp(x, z) for x in mid(e1), z in mid(e2)]; W = exp.(L .- maximum(L)); W ./= sum(W)
    return [(e1, vec(sum(W; dims = 2))), (e2, vec(sum(W; dims = 1)))]
end
function survey(D)
    k = Int.(D["k"]); K = sum(k); m = length(k); N = maximum(k):D["nmax"]; lf = cumsum([0.0; log.(1:D["nmax"])])
    c = [sum(lf[n+1] - lf[i+1] - lf[n-i+1] for i in k) for n in N]; e = range(-14.0, 14.0; length = 40001)                 # logit(theta)
    x = (e[1:end-1] .+ e[2:end]) ./ 2
    L = [(p = -log1pexp(-t); q = -log1pexp(t); logsumexp([c[i] + K * p + (m * N[i] - K) * q for i in eachindex(N)]) + p + q) for t in x]
    w = exp.(L .- maximum(L)); return [(e, w ./ sum(w))]
end
cdf(e, w, q) = (k = clamp(searchsortedlast(e, q), 1, length(w)); sum(@view w[1:k-1]) + w[k] * (q - e[k]) / step(e))
rmse(v, t) = sqrt(mean(abs2, v .- t))
open(OUT, "w") do io
    println(io, "posterior\tcoordinate\tlevel\texact\tmean_plain\tmean_corrected\trmse_plain\trmse_corrected\tgain_mse\tdensity_at_lower_edge\tdensity_at_upper_edge")
    for (name, f) in (("dogs-dogs_log", dogs_log), ("Survey_data-Survey_model", survey))
        M = f(JSON.parsefile(joinpath(DATA, "$name.data.json")))
        for o in deserialize(joinpath(RUN, "dump", "$name.jls")), (k, l) in enumerate(("0.05", "0.50", "0.95"))
            e, w = M[o.j]; t = cdf(e, w, o.qs[k]); p, g = o.E[1, k+2, :], o.E[3, k+2, :]
            @printf(io, "%s\t%d\t%s\t%.6f\t%.6f\t%.6f\t%.3g\t%.3g\t%.4g\t%.3g\t%.3g\n", name, o.j, l, t, mean(p), mean(g), rmse(p, t), rmse(g, t), mean(abs2, p .- t) / mean(abs2, g .- t), w[1] / maximum(w), w[end] / maximum(w))
        end
    end
end
