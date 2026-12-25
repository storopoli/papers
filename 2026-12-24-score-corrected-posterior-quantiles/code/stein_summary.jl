# Tables and numbers for the comparison of SQUIRREL with Stein reweighting and thinning.
# usage: julia --project=../turing stein_summary.jl <estimator dir> <families.tsv> <out dir> (<set name> <run dir> <data dir> <stein dir> <index.tsv>)...
# <run dir> is what run.sh makes: draws, dump, inv and data/stan_check.tsv.
# The project needs what exact.jl needs.
# writes stein_{quantiles,ends,exact,by_posterior}.tsv and stein_numbers.toml
using Serialization, Statistics, Printf
include(joinpath(ARGS[1], "exact.jl"))           # exactcdf(model, data): the exact P(x_j ≤ q), where it is known
const FAM = Dict(String(split(l, '\t')[1]) => replace(String(split(l, '\t')[2]), " regression" => "") for l in Iterators.drop(eachline(ARGS[2]), 1))
const OUT = ARGS[3]; const LEVELS = ("0.05", "0.50", "0.95")
table(f) = (L = [split(l, '\t') for l in eachline(f)]; h = String.(L[1]); [Dict(zip(h, r)) for r in L[2:end]])
geomean(v) = exp(mean(log.(v)))
# Mean square error of the estimates a against the plain estimates p of the same chains: variance plus squared bias, the latter
# from the mean difference and less its own sampling error. The truth is known no better than the average of the plain estimates, so
# a gain above about 40, the number of chains, cannot be resolved. An estimate that is the same in every chain has a variance of zero,
# and only its bias shows that it is wrong.
mse(a, p) = (D = a .- p; var(a) + max(0.0, mean(D)^2 - var(D) / length(D)))
Q, E, X, T = [], [], [], Dict{String,Vector{Float64}}(); methods = String[]; fallbacks = Dict{String,Int}(); chains = Dict{String,Int}()
for (set, run, data, stein, idx) in Iterators.partition(ARGS[4:end], 5)
    info = Dict(r["posterior"] => r for r in table(joinpath(run, "data", "stan_check.tsv")))
    inv = Dict{Tuple{String,Int,String},Vector{Tuple{Int,Float64,Float64}}}()           # chain, plain and corrected quantile
    for f in readdir(joinpath(run, "inv"); join = true); endswith(f, ".chains") || continue
        for l in eachline(f); c = split(l, '\t'); push!(get!(inv, (String(c[1]), parse(Int, c[2]), String(c[3])), []), (parse(Int, c[4]), parse(Float64, c[5]), parse(Float64, c[6]))); end
    end
    for l in eachline(idx)
        name, model = String.(split(l, '\t')[1:2]); f = joinpath(stein, "$name.jls"); isfile(f) || (println("no Stein results for $name"); continue)
        s = deserialize(f); dump = deserialize(joinpath(run, "dump", "$name.jls")); i = info[name]; append!(empty!(methods), s.methods)
        group = parse(Float64, i["rhat"]) > 1.05 ? "mixed" : parse(Float64, i["ess_pooled"]) >= 100 ? "good" : "low"
        key = (; set, name, group, family = FAM[name], ess = i["ess_pooled"], d = s.d)
        for (m, n) in zip(s.methods, s.failed); fallbacks[m] = get(fallbacks, m, 0) + n; end; chains[set] = get(chains, set, 0) + length(s.ids); T[name] = median(s.sec; dims = 2)[:]
        F = exactcdf(model, JSON.parsefile(joinpath(data, "$name.data.json")))
        for (o, P) in zip(dump, s.P), k in 1:3
            p, g = o.E[1, k+2, :], o.E[3, k+2, :]; A = [g'; P[:, k, :]]; z = [(D = A[a, :] .- p; mean(D) / (std(D) / sqrt(length(D)))) for a in axes(A, 1)]
            push!(Q, (; key..., j = o.j, level = LEVELS[k], v = var(p), gain = [var(p) / var(A[a, :]) for a in axes(A, 1)], gm = [var(p) / mse(A[a, :], p) for a in axes(A, 1)], z))
            F === nothing || (t = F(o.j, o.qs[k]); push!(X, (; key..., j = o.j, level = LEVELS[k], v = mean(abs2, p .- t), gain = [mean(abs2, p .- t) / mean(abs2, A[a, :] .- t) for a in axes(A, 1)], gm = Float64[], z)))
        end
        for (e, j) in enumerate(s.ends), k in 1:3
            c = Dict(x[1] => x for x in inv[(name, j, LEVELS[k])]); p = [c[id][2] for id in s.ids]; A = [[c[id][3] for id in s.ids]'; s.Q[e][:, k, :]]
            z = [(D = A[a, :] .- p; mean(D) / (std(D) / sqrt(length(D)))) for a in axes(A, 1)]
            push!(E, (; key..., j, level = LEVELS[k], v = var(p), gain = [var(p) / var(A[a, :]) for a in axes(A, 1)], gm = [var(p) / mse(A[a, :], p) for a in axes(A, 1)], z))
        end
    end
end
const M = ["squirrel"; methods]
for (file, R, v) in (("quantiles", Q, "var_plain"), ("ends", E, "var_plain"), ("exact", X, "mse_plain"))
    open(joinpath(OUT, "stein_$file.tsv"), "w") do io
        println(io, join(["set", "posterior", "group", "family", "ess", "d", "coordinate", "level", v, ("gain_" .* M)..., (file == "exact" ? String[] : "gain_mse_" .* M)..., ("z_" .* M)...], '\t'))
        for r in R; println(io, join([r.set, r.name, r.group, r.family, r.ess, r.d, r.j, r.level, @sprintf("%.4g", r.v), (@sprintf("%.4g", g) for g in r.gain)..., (@sprintf("%.4g", g) for g in r.gm)..., (@sprintf("%.2f", z) for z in r.z)...], '\t')); end
    end
end
B = [(; r = first(q), gain = [geomean([x.gain[a] for x in q]) for a in eachindex(M)], gm = [geomean([x.gm[a] for x in q]) for a in eachindex(M)], worse = [count(x -> x.gain[a] < 1, q) for a in eachindex(M)], n = length(q)) for q in ([r for r in Q if r.name == n] for n in unique(r.name for r in Q))]
open(joinpath(OUT, "stein_by_posterior.tsv"), "w") do io
    println(io, join(["set", "posterior", "group", "family", "ess", "d", "quantiles", ("gain_" .* M)..., ("gain_mse_" .* M)..., "best_stein_mse"], '\t'))
    for b in B; best = argmax(b.gm[2:end]) + 1; println(io, join([b.r.set, b.r.name, b.r.group, b.r.family, b.r.ess, b.r.d, b.n, (@sprintf("%.4g", g) for g in b.gain)..., (@sprintf("%.4g", g) for g in b.gm)..., M[best]], '\t')); end
end
open(joinpath(OUT, "stein_numbers.toml"), "w") do io
    put(k, v) = isfinite(v) && println(io, k, " = ", v isa Integer ? v : @sprintf("%.4g", v))      # a constant estimate has an infinite gain
    for (k, v) in chains; put("$(k)_chains", v); end; for m in methods; put("fallbacks_$m", fallbacks[m]); end
    for (a, m) in enumerate(methods); put("seconds_$m", median(t[a] for t in values(T))); end
    for set in ("dev", "heldout", "all"), g in ("good", "low", "mixed")
        inn(r) = (set == "all" || r.set == set) && r.group == g; b = [x for x in B if inn(x.r)]; q = filter(inn, Q); e = [r for r in E if inn(r) && r.level != "0.50"]; isempty(b) && continue; p = "$(set)_$(g)"
        put("$(p)_posteriors", length(b)); put("$(p)_quantiles", length(q)); put("$(p)_ends", length(e))
        for (a, m) in enumerate(M)
            put("$(p)_$(m)_median", median(x.gain[a] for x in b)); put("$(p)_$(m)_worse", count(r -> r.gain[a] < 1, q)); put("$(p)_$(m)_min", minimum(r.gain[a] for r in q)); put("$(p)_$(m)_z_over2", 100mean(abs(r.z[a]) > 2 for r in q))
            put("$(p)_$(m)_ends_median", median(r.gain[a] for r in e)); put("$(p)_$(m)_ends_mse_median", median(r.gm[a] for r in e))
            put("$(p)_$(m)_mse_median", median(x.gm[a] for x in b)); put("$(p)_$(m)_mse_worse", count(r -> r.gm[a] < 1, q)); a == 1 && continue
            put("$(p)_$(m)_mse_beats_squirrel", count(r -> r.gm[a] > r.gm[1], q)); put("$(p)_$(m)_mse_beats_squirrel_posteriors", count(x -> x.gm[a] > x.gm[1], b))
            put("$(p)_$(m)_beats_squirrel", count(r -> r.gain[a] > r.gain[1], q)); put("$(p)_$(m)_beats_squirrel_posteriors", count(x -> x.gain[a] > x.gain[1], b))
        end
        put("$(p)_best_median", median(maximum(x.gain[2:end]) for x in b)); put("$(p)_best_beats_squirrel_posteriors", count(x -> maximum(x.gain[2:end]) > x.gain[1], b))
        put("$(p)_best_mse_median", median(maximum(x.gm[2:end]) for x in b)); put("$(p)_best_mse_beats_squirrel_posteriors", count(x -> maximum(x.gm[2:end]) > x.gm[1], b))
    end
    put("exact_posteriors", length(unique(r.name for r in X))); put("exact_quantiles", length(X))
    for (a, m) in enumerate(M); put("exact_$(m)_median", median(r.gain[a] for r in X)); put("exact_$(m)_worse", count(r -> r.gain[a] < 1, X)); end
end
println("wrote $OUT/stein_*")
