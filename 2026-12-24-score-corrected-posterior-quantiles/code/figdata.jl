# The two examples in the figure of credible intervals. Every coordinate in the well-mixing group has two end points;
# rank the coordinates by the geometric mean of the two gains, and pick those at the median and at the 10th percentile.
# Columns of both files: posterior, coordinate, level, chain, plain and corrected quantile.
# usage: julia figdata.jl <inversion dir> <by_posterior.tsv> <typical.tsv> <hard.tsv>
using Statistics
good = Set(split(l, '\t')[1] for l in eachline(ARGS[2]) if endswith(l, "good")); files = filter(f -> startswith(f, "inv."), readdir(ARGS[1]))
g = Dict{Tuple{String,String},Float64}()
for f in files, l in eachline(joinpath(ARGS[1], f))
    endswith(f, ".chains") && continue; r = split(l, '\t'); r[1] in good && r[3] != "0.50" || continue
    k = (String(r[1]), String(r[2])); g[k] = get(g, k, 1.0) * sqrt(parse(Float64, r[6]))
end
order = sort(collect(g); by = last)
for (p, out) in ((0.5, ARGS[3]), (0.1, ARGS[4]))
    (k, v) = order[clamp(ceil(Int, p * length(order)), 1, length(order))]; println("$out: $(k[1]) coordinate $(k[2]), gain $(round(v; sigdigits = 3))")
    rows = [split(l, '\t') for f in files if endswith(f, ".chains") for l in eachline(joinpath(ARGS[1], f))]
    open(io -> foreach(r -> println(io, join(r, '\t')), filter(r -> (r[1], r[2]) == k, rows)), out, "w")
end
