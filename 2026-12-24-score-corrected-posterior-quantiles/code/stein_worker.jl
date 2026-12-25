# Stein reweighting and thinning on the chains and at the points q of a finished run of est_worker.jl.
# For every posterior it saves an array of estimates (method, chain) for each coordinate and level, and for the first and
# last coordinate the weighted quantiles. If a chain admits no Stein kernel or weights (it never moved, say), that method keeps the
# plain estimate there, and the fallback is counted.
# usage: julia stein_worker.jl <draws dir> <dump dir> <out dir> <index.tsv> <chains>
include("stein.jl"); using .Stein, Serialization, Statistics, Printf, LinearAlgebra
BLAS.set_num_threads(1)
const DR, DU, OUTD, IDX = ARGS[1:4]; const NCH = parse(Int, ARGS[5])
const METHODS = ("w_imq_cov", "w_imq_med", "w_rbf_med", "thin_cov_1000", "thin_med_1000", "thin_cov_100", "signed_imq_cov")
const LEVELS = (0.05, 0.5, 0.95)
"Weights of all methods for one chain (draws × methods), whether each fell back to equal weights, and seconds."
function all_weights(X, S)
    n = size(X, 2); W = fill(1 / n, n, length(METHODS)); failed = trues(length(METHODS)); sec = zeros(length(METHODS))
    put(m, w) = (k = findfirst(==(m), METHODS); all(isfinite, w) && (W[:, k] = w; failed[k] = false))
    clock(m, t) = (sec[findfirst(==(m), METHODS)] = t)
    attempt(f) = try f() catch ex; ex isa InterruptException && rethrow(); nothing end
    for (kind, weights, thinned) in ((:imq_cov, "w_imq_cov", ("thin_cov_100", "thin_cov_1000")), (:imq_med, "w_imq_med", ("", "thin_med_1000")), (:rbf_med, "w_rbf_med", ("", "")))
        K = nothing; tk = @elapsed(K = attempt(() -> stein_kernel(X, S, kind))); K === nothing && continue
        w = nothing; tw = @elapsed(w = attempt(() -> simplex_weights(K))); w === nothing || put(weights, w); clock(weights, tk + tw)
        if thinned[2] != ""
            T = nothing; tt = @elapsed(T = attempt(() -> thin(K, (100, 1000)))); T === nothing && continue
            for (m, w) in zip(thinned, T); m == "" || (put(m, w); clock(m, tk + tt)); end
        end
        if kind == :imq_cov
            w = nothing; ts = @elapsed(w = attempt(() -> signed_weights(K))); w === nothing || put("signed_imq_cov", w); clock("signed_imq_cov", tk + ts)
        end
    end
    return W, failed, sec
end
function run(name)
    t0 = time(); dump = deserialize(joinpath(DU, "$name.jls")); ids = [c for c in 1:NCH if isfile(joinpath(DR, "$name.$c.jls"))]; R = length(ids)
    M = length(METHODS); ends = unique([1, length(dump)])
    P = [zeros(M, 3, R) for _ in dump]; Q = [zeros(M, 3, R) for _ in ends]; failed = zeros(Int, M); sec = zeros(M, R); d = 0
    for (r, c) in enumerate(ids)
        ch = deserialize(joinpath(DR, "$name.$c.jls")); d = size(ch.Q, 1); W, f, sec[:, r] = all_weights(ch.Q, ch.G); failed .+= f
        for (i, o) in enumerate(dump), (k, q) in enumerate(o.qs); P[i][:, k, r] = vec(sum(W[ch.Q[o.j, :] .<= q, :]; dims = 1)); end
        for (i, e) in enumerate(ends), (k, p) in enumerate(LEVELS), m in 1:M
            w = max.(W[:, m], 0.0)                                      # a distribution function needs weights that are not negative
            Q[i][m, k, r] = weighted_quantile(ch.Q[dump[e].j, :], w ./ sum(w), p)
        end
    end
    f = joinpath(OUTD, "$name.jls")
    serialize(f * ".part", (; name, d, ids, methods = METHODS, coords = [o.j for o in dump], ends = [dump[e].j for e in ends], P, Q, failed, sec)); mv(f * ".part", f; force = true)
    @printf("%-52s d=%-3d chains %d fallbacks %s  %.0fs\n", name, d, R, join(failed, ','), time() - t0)
end
for l in eachline(IDX)
    name = String(split(l, '\t')[1]); isfile(joinpath(DU, "$name.jls")) || (println("no dump for $name"); continue)
    try mkdir(joinpath(OUTD, name * ".lock")); catch; continue; end
    try run(name); catch ex; println("FAIL $name ", first(sprint(showerror, ex), 200)); end; flush(stdout)
end
