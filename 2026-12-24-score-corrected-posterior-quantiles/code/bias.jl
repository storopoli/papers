# Does cross-fitting inside one chain bias the estimate? Average the correction over each chain twice: with the fits
# from that chain's own other half, as the method does, and with the fits from another chain. The second is independent
# of the draws, so by Proposition 5 it is unbiased. The two share their draws, so their difference has little noise.
# First and last coordinate of the posteriors with ESS ≥ 100.
# Columns: posterior, coordinate, level, mean difference, its standard error, sd of the estimate over chains.
# usage: julia bias.jl <draws dir> <dump dir> <by_posterior.tsv> <out.tsv> <chains> <part> <parts>
include("est.jl"); using .Est, Serialization, Statistics, Printf, LinearAlgebra; BLAS.set_num_threads(1)
const DR, DU, BYP, OUT = ARGS[1:4]; const NCH, PART, PARTS = parse.(Int, ARGS[5:7])
function fitted(X, S, j, qs)
    cfg = Est.choose(X, S, j); n = size(X, 2); h = n ÷ 2; g = Est.refit(X[:, 1:h], S[:, 1:h], j, cfg); rg = Est.reference(g)
    e, z = Est.resid(g, X[:, h+1:n], S[:, h+1:n]); f = Est.refit(X, S, j, cfg); r = Est.reference(f)
    (; f, r, β = [Est.weight(Float64.(X[j, h+1:n] .<= q), Est.corrected_cdf(g, rg, q, e, z), Est.refvar(g, rg, q)) for q in qs])
end
function average(o, X, S, j, qs)
    e, z = Est.resid(o.f, X, S)
    [(h = Float64.(X[j, :] .<= q); mean(h .- o.β[k] .* (h .- Est.corrected_cdf(o.f, o.r, q, e, z)))) for (k, q) in enumerate(qs)]
end
names = [String(split(l, '\t')[1]) for l in eachline(BYP) if endswith(l, "good")]
open(OUT, "w") do io
    for (i, n) in enumerate(names)
        i % PARTS == PART || continue; ch = [deserialize(joinpath(DR, "$n.$c.jls")) for c in 1:NCH if isfile(joinpath(DR, "$n.$c.jls"))]; R = length(ch)
        D = deserialize(joinpath(DU, "$n.jls")); I = (1:500, 501:1000)
        for o in D[unique([1, length(D)])]
            j, qs = o.j, o.qs; F = [fitted(c.Q[:, t], c.G[:, t], j, qs) for c in ch, t in I]
            both(c, s) = (average(F[s, 1], ch[c].Q[:, I[2]], ch[c].G[:, I[2]], j, qs) .+ average(F[s, 2], ch[c].Q[:, I[1]], ch[c].G[:, I[1]], j, qs)) ./ 2
            own = reduce(hcat, both(c, c) for c in 1:R); other = reduce(hcat, both(c, mod1(c + 1, R)) for c in 1:R)
            maximum(abs, own .- o.E[3, 3:5, :]) < 1e-10 || error("$n: does not reproduce the benchmark's estimates")
            for (k, l) in enumerate(("q05", "q50", "q95")); d = own[k, :] .- other[k, :]
                @printf(io, "%s\t%d\t%s\t%.4g\t%.4g\t%.4g\n", n, j, l, mean(d), std(d) / sqrt(R), std(own[k, :])); end
        end
        flush(io)
    end
end
