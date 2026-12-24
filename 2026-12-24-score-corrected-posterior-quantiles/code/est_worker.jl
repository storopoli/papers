include("est.jl"); using .Est, Serialization, Random, Statistics, LinearAlgebra, Printf
const NCH = length(ARGS) > 5 ? parse(Int, ARGS[6]) : 4
const DUMP = length(ARGS) > 6 && ARGS[7] != "-" ? ARGS[7] : ""              # folder for per-replicate estimates
const DIGITS = length(ARGS) > 7 ? parse(Int, ARGS[8]) : 0                   # round the input, as a printed CSV would
load(f) = (r = deserialize(f); DIGITS == 0 ? r : merge(r, (; Q = round.(r.Q; sigdigits = DIGITS), G = round.(r.G; sigdigits = DIGITS))))
# Chains that stopped with an error are left out; a posterior needs at least 3 in 4 of its chains.
present(name) = [c for c in 1:NCH if isfile(joinpath(IND, "$name.$c.jls"))]
BLAS.set_num_threads(1); const IND, OUTD, SEG, MAXJ = ARGS[1], ARGS[2], parse(Int, ARGS[3]), parse(Int, ARGS[4])
function zv(X, S, H, deg)       # cross-fitted zero-variance control variates applied to each column of H
    d, n = size(X); m = mean(X; dims = 2); σ = std(X; dims = 2); Z = (X .- m) ./ σ; T = S .* σ
    A = deg == 1 ? Matrix(T') : hcat(T', reduce(hcat, [Z[a, :] .* T[b, :] .+ Z[b, :] .* T[a, :] .+ (a == b ? 2.0 : 0.0) for a in 1:d for b in a:d]))
    out = zeros(size(H, 2)); I1 = 1:n÷2; I2 = n÷2+1:n
    for (tr, te) in ((I1, I2), (I2, I1))
        D = [ones(length(tr)) A[tr, :]]; p = size(D, 2); M = Symmetric(D'D + 1e-6 * n * I(p)); B = D' * H[tr, :]
        β = try M \ B; catch ex; ex isa SingularException || rethrow(); zero(B); end      # frozen chain: plain average
        out .+= vec(mean(H[te, :] .- A[te, :] * β[2:end, :]; dims = 1)) ./ 2
    end
    return out
end
function run(name)
    t0 = time(); ch = [load(joinpath(IND, "$name.$c.jls")) for c in present(name)]; d = size(ch[1].Q, 1); N = size(ch[1].Q, 2)
    segs = [(c, (s-1)*SEG+1:s*SEG) for c in eachindex(ch) for s in 1:min(N÷SEG, 15)]; R = length(segs); X = reduce(hcat, c.Q for c in ch); io = IOBuffer(); all = Float64[]; dump = []
    rh = maximum(j -> sqrt(1 + var([mean(c.Q[j, :]) for c in ch]) / mean(var(c.Q[j, :]) for c in ch)), 1:d)
    for j in unique(round.(Int, range(1, d; length = min(d, MAXJ))))
        x = X[j, :]; μ = mean(x); qs = [quantile(x, p) for p in (0.05, 0.5, 0.95)]; funs = (identity, x -> (x - μ)^2); E = fill(NaN, 5, 5, R); S2 = zeros(5, R); tc = zeros(R)
        for (r, (c, I)) in enumerate(segs)
            Q, G = ch[c].Q[:, I], ch[c].G[:, I]; t1 = time(); E[1, :, r], E[2, :, r], E[3, :, r], S2[:, r] = Est.estimate(Q, G, j, funs, qs); tc[r] = time() - t1
            H = hcat(Q[j, :], (Q[j, :] .- μ) .^ 2, (Float64.(Q[j, :] .<= q) for q in qs)...)
            E[4, :, r] = zv(Q, G, H, 1); d * (d + 3) ÷ 2 < SEG ÷ 4 && (E[5, :, r] = zv(Q, G, H, 2))
        end
        push!(dump, (; j, qs, μ, E, S2, tc))
        for (k, nm) in enumerate(("mean", "var", "q05", "q50", "q95"))
            V = [var(E[a, k, :]) for a in 1:5]; zz(a) = (D = E[a, k, :] .- E[1, k, :]; mean(D) / (std(D) / sqrt(R)))
            @printf(io, "%s\t%d\t%d\t%d\t%s\t%.4g\t%.4g\t%.4g\t%.4g\t%.4g\t%.2f\t%.2f\t%.1f\t%.4f\t%.3f\n", name, d, R, j, nm, V[1], V[1] / V[2], V[1] / V[3], V[1] / V[4], V[1] / V[5], zz(2), zz(3), mean(c.gs for c in ch) / N, rh, mean(S2[k, :]) / V[3])
            k >= 3 && push!(all, V[1] / V[3])
        end
    end
    DUMP == "" || serialize(joinpath(DUMP, "$name.jls"), dump)
    f = joinpath(OUTD, "$name.tsv"); write(f * ".part", take!(io)); mv(f * ".part", f; force = true)      # never leaves half a file
    @printf("%-46s d=%-3d rhat %.3f quantile VR median %.1f min %.2f  %.0fs\n", name, d, rh, median(all), minimum(all), time() - t0)
end
for l in eachline(ARGS[5])
    name = String(split(l, '\t')[1]); k = length(present(name)); k < NCH && println("$name: $k of $NCH chains"); k >= 0.75NCH || continue
    try mkdir(joinpath(OUTD, name * ".lock")); catch; continue; end
    try run(name); catch ex; println("FAIL $name ", sprint(showerror, ex)[1:min(end, 200)]); end; flush(stdout)
end
