# Quantiles themselves: solve (corrected CDF)(q) = level in every chain and compare the spread of the
# solutions with that of the plain sample quantiles. Added after the protocol was written.
# Columns: posterior, coordinate, level, plain and corrected spread in posterior sds, gain, gain at fixed q.
# The solutions of every chain go to <out.tsv>.chains.
# usage: julia invert.jl <draws dir> <dump dir> <index.tsv> <out.tsv> <chains> <part> <parts>
include("est.jl"); using .Est, Serialization, Statistics, Printf, LinearAlgebra; BLAS.set_num_threads(1)
"The two cross-fitted halves of `Est.estimate`, ready to be evaluated at any point q."
function halves(X, S, j)
    Est.finite(X, S); n = size(X, 2); map(((1:n÷2, n÷2+1:n), (n÷2+1:n, 1:n÷2))) do (tr, te)
        h = length(tr) ÷ 2; a, v = tr[1:h], tr[h+1:end]; cfg = Est.choose(X[:, tr], S[:, tr], j)
        g = Est.refit(X[:, a], S[:, a], j, cfg); rg = Est.reference(g); f = Est.refit(X[:, tr], S[:, tr], j, cfg); r = Est.reference(f)
        (; g, rg, f, r, xv = X[j, v], xt = X[j, te], v = Est.resid(g, X[:, v], S[:, v]), t = Est.resid(f, X[:, te], S[:, te]))
    end
end
"The safeguard's weight on the correction at the point q, one for each half."
weights(H, q) = map(o -> Est.weight(Float64.(o.xv .<= q), Est.corrected_cdf(o.g, o.rg, q, o.v...), Est.refvar(o.g, o.rg, q)), H)
"The estimate of P(x_j ≤ q) with given weights."
prob(H, β, q) = mean(((o, b),) -> mean(Est.blend(Float64.(o.xt .<= q), Est.corrected_cdf(o.f, o.r, q, o.t...), b)), zip(H, β))
"""Corrected quantile. The estimate of P(x_j ≤ q) need not increase with q, so its level set can have several
points. Fix the weights at the plain quantile q₀, start there, move up if the estimate is below p and down if it is
above, in steps of σ/20, until it crosses p, and bisect that step. It is an error if that takes more than 400 steps.
If σ is zero up to rounding, the chain never moved, and the answer is q₀."""
function solve(H, p, q₀, σ)
    q₀ + σ / 20 == q₀ && return q₀
    β = weights(H, q₀); up = prob(H, β, q₀) < p; δ = up ? σ / 20 : -σ / 20; a = q₀; b = q₀ + δ; k = 1
    while (prob(H, β, b) < p) == up; (k += 1) > 400 && error("no solution within 20 standard deviations of the plain quantile"); a = b; b += δ; end
    for _ in 1:40; m = (a + b) / 2; (prob(H, β, m) < p) == up ? (a = m) : (b = m); end; return (a + b) / 2
end
if abspath(PROGRAM_FILE) == @__FILE__            # interval_time.jl includes this file for its functions
const DR, DU, IDX, OUT = ARGS[1:4]; const NCH, PART, PARTS = parse.(Int, ARGS[5:7])
open(OUT, "w") do io; open(OUT * ".chains", "w") do ic
    for (i, l) in enumerate(eachline(IDX))
        i % PARTS == PART || continue; name = String(split(l, '\t')[1]); f = joinpath(DU, "$name.jls"); isfile(f) || continue
        dump = deserialize(f); ids = [c for c in 1:NCH if isfile(joinpath(DR, "$name.$c.jls"))]; ch = [deserialize(joinpath(DR, "$name.$c.jls")) for c in ids]
        for o in dump[unique([1, length(dump)])]            # first and last coordinate of each posterior
            x = [c.Q[o.j, :] for c in ch]; sd = std(reduce(vcat, x)); Hs = [halves(c.Q, c.G, o.j) for c in ch]
            for (k, p) in enumerate((0.05, 0.5, 0.95))
                plain = [quantile(v, p) for v in x]; corr = [solve(Hs[c], p, plain[c], std(x[c])) for c in eachindex(ch)]
                @printf(io, "%s\t%d\t%.2f\t%.5g\t%.5g\t%.5g\t%.5g\n", name, o.j, p, std(plain) / sd, std(corr) / sd, var(plain) / var(corr), var(o.E[1, k+2, :]) / var(o.E[3, k+2, :]))
                for (c, id) in enumerate(ids); @printf(ic, "%s\t%d\t%.2f\t%d\t%.8g\t%.8g\n", name, o.j, p, id, plain[c], corr[c]); end
            end
        end
        flush(io); flush(ic)
    end
end; end
end
