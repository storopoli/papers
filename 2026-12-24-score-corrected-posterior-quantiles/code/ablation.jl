# Which part of the method does the work? The corrected estimate of P(x_j ≤ q) at the same points as in the main
# benchmark, with parts of the fit switched off. All variants have the same cross-fitting and safeguard.
#   basic      Theorem 4: normal reference and direction from the sample mean and covariance; no regression
#   direction  direction regressed, but constant; normal reference
#   reference  constant direction and flexible reference, both regressed
#   full       the method (read from the dump)
#   marginal   the distribution function of the fitted reference alone, without averaging: biased, so it is judged by
#              its mean square distance from the average of the full estimate over all chains
# usage: julia ablation.jl <draws dir> <dump dir> <by_posterior.tsv> <out.tsv> <chains> <part> <parts>
include("est.jl"); using .Est, Serialization, Statistics, Printf, LinearAlgebra; BLAS.set_num_threads(1)
const DR, DU, BYP, OUT = ARGS[1:4]; const NCH, PART, PARTS = parse.(Int, ARGS[5:7])
function moments(X, S, j)            # u = Σeⱼ/Σⱼⱼ and N(mⱼ, Σⱼⱼ), on the standardised scale
    m = vec(mean(X; dims = 2)); σ = vec(std(X; dims = 2)) .+ 1e-300; C = cor(X; dims = 2)
    Est.Fit(j, 1, 1, m, σ, [-C[j, k] for k in axes(C, 1) if k != j], [0.0, -1.0])
end
"As `Est.estimate`, with `fitter(X, S)` giving a function that fits on any subset of the training half."
function estimate(X, S, j, qs, fitter)
    n = size(X, 2); out = zeros(length(qs)); marg = zeros(length(qs))
    for (tr, te) in ((1:n÷2, n÷2+1:n), (n÷2+1:n, 1:n÷2))
        h = length(tr) ÷ 2; a, v = tr[1:h], tr[h+1:end]; fit = fitter(X[:, tr], S[:, tr])
        g = fit(X[:, a], S[:, a]); rg = Est.reference(g); eg, zg = Est.resid(g, X[:, v], S[:, v])
        f = fit(X[:, tr], S[:, tr]); r = Est.reference(f); e, z = Est.resid(f, X[:, te], S[:, te])
        for (k, q) in enumerate(qs)
            β = Est.weight(Float64.(X[j, v] .<= q), Est.corrected_cdf(g, rg, q, eg, zg), Est.refvar(g, rg, q))
            t = Float64.(X[j, te] .<= q); out[k] += mean(t .- β .* (t .- Est.corrected_cdf(f, r, q, e, z))) / 2
            marg[k] += Est.at(r, r.F, (q - f.m[j]) / f.σ[j]) / 2
        end
    end
    return out, marg
end
learned(j; kw...) = (X, S) -> (cfg = Est.choose(X, S, j; kw...); (A, B) -> Est.refit(A, B, j, cfg))
names = [String(split(l, '\t')[1]) for l in eachline(BYP) if endswith(l, "good")]
open(OUT, "w") do io
    for (i, n) in enumerate(names)
        i % PARTS == PART || continue; ch = [deserialize(joinpath(DR, "$n.$c.jls")) for c in 1:NCH if isfile(joinpath(DR, "$n.$c.jls"))]
        for o in deserialize(joinpath(DU, "$n.jls"))
            j = o.j; V = map(((X, S) -> (A, B) -> moments(A, B, j), learned(j; lvls = (1,), bs = (1,)), learned(j; lvls = (1,)))) do ft
                E = reduce(hcat, estimate(c.Q, c.G, j, o.qs, ft)[1] for c in ch); vec(var(E; dims = 2)); end
            M = reduce(hcat, estimate(c.Q, c.G, j, o.qs, learned(j))[2] for c in ch)
            for (k, l) in enumerate(("q05", "q50", "q95"))
                p, g = o.E[1, k+2, :], o.E[3, k+2, :]; v = var(p)
                @printf(io, "%s\t%d\t%s\t%.5g\t%.5g\t%.5g\t%.5g\t%.5g\n", n, j, l, v / V[1][k], v / V[2][k], v / V[3][k], v / var(g), v / mean(abs2, M[k, :] .- mean(g)))
            end
        end
        flush(io)
    end
end
