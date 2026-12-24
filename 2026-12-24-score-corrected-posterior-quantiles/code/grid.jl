# Is the small bias against the exact answers due to the numerical integration? Repeats the corrected estimates of
# exact.jl with a grid ten times finer. usage: julia grid.jl <draws dir> <dump dir> <exact.tsv> <out> <chains> <part> <parts>
# Columns: posterior, coordinate, level, z-score of the mean error with the standard grid and with the finer one,
# mean square error of both.
src = read(joinpath(@__DIR__, "est.jl"), String); @assert occursin("n = 2401", src); include_string(Main, replace(src, "n = 2401" => "n = 24001"))
using .Est, Serialization, Statistics, Printf, LinearAlgebra; BLAS.set_num_threads(1)
const DR, DU, EX, OUT = ARGS[1:4]; const NCH, PART, PARTS = parse.(Int, ARGS[5:7]); T = Dict{Tuple{String,Int},Vector{Float64}}()
for l in Iterators.drop(eachline(EX), 1); r = split(l, '\t'); push!(get!(T, (String(r[1]), parse(Int, r[2])), Float64[]), parse(Float64, r[5])); end
z(e) = mean(e) / (std(e) / sqrt(length(e)))
open(OUT, "w") do io
    for (i, n) in enumerate(sort(unique(first.(keys(T))))); i % PARTS == PART || continue
        ch = [deserialize(joinpath(DR, "$n.$c.jls")) for c in 1:NCH if isfile(joinpath(DR, "$n.$c.jls"))]
        for o in deserialize(joinpath(DU, "$n.jls")); t = T[(n, o.j)]
            E = reduce(hcat, Est.estimate(c.Q, c.G, o.j, (), o.qs)[3] for c in ch)
            for k in 1:3; a = o.E[3, k+2, :] .- t[k]; b = E[k, :] .- t[k]; @printf(io, "%s\t%d\t%d\t%.3f\t%.3f\t%.4g\t%.4g\n", n, o.j, k, z(a), z(b), mean(abs2, a), mean(abs2, b)); end
        end
    end
end
