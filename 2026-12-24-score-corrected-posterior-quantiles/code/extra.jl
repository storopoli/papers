# Joins the parts written by bias.jl, ablation.jl and grid.jl and summarises them. The gains without the safeguard
# come from stan_all.tsv and stan_by_posterior.tsv in the data directory, which summary.jl writes.
# usage: julia extra.jl <dir with bias.*, ablation.* and grid.*> <data dir>
using Statistics, Printf
parts(p) = sort([split(l, '\t') for f in readdir(ARGS[1]) if startswith(f, p) for l in eachline(joinpath(ARGS[1], f))]; by = r -> (r[1], parse(Int, r[2]), r[3])); num(x) = parse(Float64, x)
save(f, h, R) = open(io -> (println(io, join(h, '\t')); foreach(r -> println(io, join(r, '\t')), R)), joinpath(ARGS[2], f), "w")
B, A, G = parts("bias."), parts("ablation."), parts("grid."); V = ("basic", "direction", "reference", "full", "marginal")
save("stan_bias.tsv", ("posterior", "coordinate", "level", "difference", "se_of_difference", "sd_of_estimate"), B); save("stan_ablation.tsv", ("posterior", "coordinate", "level", V...), A)
save("stan_grid.tsv", ("posterior", "coordinate", "level", "z_standard", "z_fine", "mse_standard", "mse_fine"), G)
open(joinpath(ARGS[2], "extra_numbers.toml"), "w") do io
    p(k, v) = println(io, k, " = ", v isa Integer ? v : @sprintf("%.4g", v)); z = [num(r[4]) / num(r[5]) for r in B]; b = [abs(num(r[4])) / num(r[6]) for r in B]
    p("bias_quantiles", length(z)); p("bias_over2", 100mean(abs.(z) .> 2)); p("bias_over3", count(abs.(z) .> 3)); p("bias_max_z", maximum(abs, z)); p("bias_median_in_sd", median(b)); p("bias_max_in_sd", maximum(b))
    names = unique(r[1] for r in A)
    for (i, v) in enumerate(V); g = [num(r[3+i]) for r in A]; w = [exp(mean(log(x) for (x, r) in zip(g, A) if r[1] == n)) for n in names]
        p("$(v)_median", median(g)); p("$(v)_posterior_median", median(w)); p("$(v)_posterior_min", minimum(w)); p("$(v)_worse", count(<(1), g)); p("$(v)_min", minimum(g)); end
    fam = Dict(String(r[1]) => r[2] for r in split.(readlines(joinpath(ARGS[2], "stan_by_posterior.tsv")), '\t'))      # the same by type of model
    for f in ("linear", "hierarchical", "other"), (i, v) in enumerate(V)
        p("$(f)_$(v)_posterior_median", median(exp(mean(log(num(r[3+i])) for r in A if r[1] == n)) for n in names if fam[n] == f)); end
    good = Set(split(l, '\t')[1] for l in eachline(joinpath(ARGS[2], "stan_by_posterior.tsv")) if endswith(l, "good"))
    U = [r for r in (split(l, '\t') for l in Iterators.drop(eachline(joinpath(ARGS[2], "stan_all.tsv")), 1)) if r[1] in good && startswith(r[5], "q")]
    g = [num(r[7]) for r in U]; w = [exp(mean(log(x) for (x, r) in zip(g, U) if r[1] == n)) for n in good]
    p("unguarded_median", median(g)); p("unguarded_posterior_median", median(w)); p("unguarded_posterior_min", minimum(w)); p("unguarded_worse", count(<(1), g)); p("unguarded_min", minimum(g))
    p("grid_quantiles", length(G)); p("grid_over2_standard", count(abs(num(r[4])) > 2 for r in G)); p("grid_over2_fine", count(abs(num(r[5])) > 2 for r in G))
    err(z, mse) = z * sqrt(mse / (39 + z^2))      # mean error over the 40 chains, from its z-score and the mean square error
    p("grid_shift_max", maximum(abs(err(num(r[4]), num(r[6])) - err(num(r[5]), num(r[7]))) for r in G))
    p("ablation_quantiles", length(A)); p("full_beats_marginal", count(num(r[7]) > num(r[8]) for r in A))
end
