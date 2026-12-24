# Numbers for the paper from the first benchmark (our own NUTS). usage: julia own_summary.jl <data dir>
using Statistics, Printf
D = ARGS[1]; read(f) = [split(l, '\t') for l in eachline(joinpath(D, f))][2:end]; num(x) = parse(Float64, x)
ess = Dict(r[2] => num(r[4]) for r in read("by_posterior.tsv")); rows = reduce(vcat, read.(("main.tsv", "hard.tsv", "holdout.tsv"))); isq(r) = startswith(r[5], "q")
open(joinpath(D, "own_numbers.toml"), "w") do io
    p(k, v) = println(io, k, " = ", v isa Integer ? v : @sprintf("%.5g", v)); p("posteriors", length(ess))
    gm = Dict(r[2] => num(r[5]) for r in read("by_posterior.tsv"))          # geometric mean over a posterior's quantiles
    for (g, f) in (("good", >=(100)), ("low", <(100)))
        v = [num(r[8]) for r in rows if isq(r) && f(ess[r[1]])]; p("$(g)_posteriors", count(f, values(ess))); w = [gm[n] for n in keys(ess) if f(ess[n])]; p("$(g)_posterior_median", median(w)); p("$(g)_posterior_min", minimum(w)); p("$(g)_quantiles", length(v)); p("$(g)_median", median(v)); p("$(g)_min", minimum(v)); p("$(g)_max", maximum(v)); p("$(g)_worse", count(<(1), v))
        for (a, i) in (("zv1", 9), ("zv2", 10)); w = filter(!isnan, [num(r[i]) for r in rows if isq(r) && f(ess[r[1]])]); p("$(g)_$(a)_median", median(w)); end
        p("$(g)_est_over_actual", median(num(r[15]) for r in rows if isq(r) && f(ess[r[1]])))
    end
    full = Dict((r[1], r[4], r[5]) => num(r[6]) for r in read("main.tsv")); s = [num(r[6]) / num(r[8]) < full[(r[1], r[4], r[5])] / 4 for r in read("main_200draws.tsv") if isq(r)]
    p("short_quantiles", length(s)); p("short_better", count(s))
end
