# Time to fit the correction and solve for both ends of a 90% interval, on one core: median over the posteriors
# with ESS ≥ 100, from the first and last coordinate of three chains each. The first pass is only for compilation.
# usage: julia -t1 interval_time.jl <draws dir> <by_posterior.tsv> <out.toml>
include("invert.jl")
function interval(r, j)
    x = r.Q[j, :]; σ = std(x); a, b = quantile(x, 0.05), quantile(x, 0.95); t = time()
    H = halves(r.Q, r.G, j); solve(H, 0.05, a, σ); solve(H, 0.95, b, σ); return time() - t
end
names = [split(l, '\t')[1] for l in eachline(ARGS[2]) if endswith(l, "good")]; T = Float64[]
for pass in 1:2, n in names
    t = [interval(r, j) for r in (deserialize(joinpath(ARGS[1], "$n.$c.jls")) for c in 1:3) for j in unique((1, size(r.Q, 1)))]
    pass == 2 && push!(T, median(t))
end
write(ARGS[3], @sprintf("posteriors = %d\ninterval_ms = %.3g\ninterval_ms_max = %.3g\n", length(T), 1000median(T), 1000maximum(T)))
