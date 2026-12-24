# Score-corrected estimates of E h(x_j) for univariate h. X, S: d×N draws and scores.
module Est
using LinearAlgebra, Statistics
const NB = (2, 5)
@inline bas(b, z) = b == 1 ? (1.0, z, 0.0, 0.0, 0.0) : (1.0, z, tanh(z), 1 / (1 + z^2), z / (1 + z^2))
struct Fit; j::Int; lvl::Int; b::Int; m::Vector{Float64}; σ::Vector{Float64}; u::Vector{Float64}; c::Vector{Float64}; end
function design(X, S, j, lvl, b, m, σ)       # z=(x-m)/σ units, scores σ s ; columns [fields | basis]
    d, n = size(X); p = lvl * (d - 1); A = zeros(n, p + NB[b]); z = (X[j, :] .- m[j]) ./ σ[j]; c = 0
    for k in 1:d
        k == j && continue; c += 1
        @inbounds for t in 1:n
            s = σ[k] * S[k, t]; A[t, c] = s
            if lvl >= 3; g = 1 + s * (X[k, t] - m[k]) / σ[k]; A[t, d-1+c] = g; A[t, 2(d-1)+c] = s * z[t]
                if lvl == 5; A[t, 3(d-1)+c] = g * z[t]; A[t, 4(d-1)+c] = s * (z[t]^2 - 1); end; end
        end
    end
    @inbounds for t in 1:n; v = bas(b, z[t]); for i in 1:NB[b]; A[t, p+i] = v[i]; end; end
    return A, σ[j] .* S[j, :], z, p
end
function normal(A, y); return A'A, A'y; end
function ridge(G, g, p, λ, n)
    sc = [sqrt(G[i, i] / n) + 1e-300 for i in axes(G, 1)]; H = G ./ (sc * sc')
    for i in axes(H, 1); H[i, i] += n * (i <= p ? λ : 1e-9); end
    return (cholesky!(Symmetric(H)) \ (g ./ sc)) ./ sc
end
function choose(X, S, j; lvls = (1, 3, 5), bs = (1, 2))
    d, n = size(X); m = vec(mean(X; dims = 2)); σ = vec(std(X; dims = 2)) .+ 1e-300
    best = (Inf, 1, 1, 1e-6); h = n ÷ 2
    for lvl in lvls, b in bs
        (d == 1 && lvl > 1 || lvl * (d - 1) >= h) && continue
        A, y, _, p = design(X, S, j, lvl, b, m, σ); At = A[1:h, :]; Av = A[h+1:n, :]; G, g = normal(At, y[1:h])
        for λ in (1e-6, 1e-3, 1e-1)
            β = ridge(G, g, p, λ, h); v = mean(abs2, y[h+1:n] .- Av * β)
            (v < best[1] && β[p+2] < -1e-3) && (best = (v, lvl, b, λ))
        end
    end
    return best[2:4]
end
"Fit at a fixed (field family, basis, ridge)."
function refit(X, S, j, (lvl, b, λ))
    d, n = size(X); m = vec(mean(X; dims = 2)); σ = vec(std(X; dims = 2)) .+ 1e-300
    A, y, _, p = design(X, S, j, lvl, b, m, σ); G, g = normal(A, y); β = ridge(G, g, p, λ, n)
    c = β[p+1:end]; if c[2] >= -1e-3; b = 1; c = [0.0, -1.0]; end   # always-valid Gaussian fallback
    return Fit(j, lvl, b, m, σ, β[1:p], c)
end
function resid(f::Fit, X, S)
    A, y, z, _ = design(X, S, f.j, f.lvl, f.b, f.m, f.σ); return y .- A * [f.u; f.c], z
end
struct Ref1; lo::Float64; h::Float64; ρ::Vector{Float64}; F::Vector{Float64}; G::Vector{Float64}; end
function reference(f::Fit; L = 12.0, n = 2401)
    h = 2L / (n - 1); c = [f.c; zeros(5 - length(f.c))]; r = [sum(c .* bas(f.b, -L + (i - 1) * h)) for i in 1:n]
    lp = zeros(n); for i in 2:n; lp[i] = lp[i-1] + h * (r[i-1] + r[i]) / 2; end
    ρ = exp.(lp .- maximum(lp)); F = zeros(n); G = zeros(n)
    for i in 2:n; F[i] = F[i-1] + h * (ρ[i-1] + ρ[i]) / 2; end
    for i in n-1:-1:1; G[i] = G[i+1] + h * (ρ[i] + ρ[i+1]) / 2; end
    Z = F[end]; return Ref1(-L, h, ρ ./ Z, F ./ Z, G ./ Z)
end
@inline function at(r::Ref1, f::Vector{Float64}, z)
    t = (clamp(z, r.lo, -r.lo) - r.lo) / r.h; k = clamp(floor(Int, t) + 1, 1, length(f) - 1); w = t - (k - 1)
    @inbounds (1 - w) * f[k] + w * f[k+1]
end
"Per-draw influence values whose mean is the corrected estimate of E h(x_j)."
function corrected(f::Fit, r::Ref1, h, e, z)
    ρ = r.ρ; n = length(ρ); H = [h(f.m[f.j] + f.σ[f.j] * (r.lo + (i - 1) * r.h)) for i in 1:n]
    EH = r.h * (sum(ρ .* H) - (ρ[1] * H[1] + ρ[n] * H[n]) / 2); g = ρ .* (H .- EH); s = zeros(n); k = argmax(ρ)
    a = 0.0; for i in 2:n; a += r.h * (g[i-1] + g[i]) / 2; i <= k && (s[i] = a / max(ρ[i], 1e-280)); end
    a = 0.0; for i in n-1:-1:1; a -= r.h * (g[i+1] + g[i]) / 2; i > k && (s[i] = a / max(ρ[i], 1e-280)); end
    return [EH - at(r, s, z[t]) * e[t] for t in eachindex(z)]
end
"Same for h = 1(x_j ≤ q), with the closed-form Stein solution."
function corrected_cdf(f::Fit, r::Ref1, q, e, z)
    ζ = (q - f.m[f.j]) / f.σ[f.j]; Fq = at(r, r.F, ζ); Gq = at(r, r.G, ζ)
    return [Fq - e[t] * (z[t] <= ζ ? at(r, r.F, z[t]) * Gq : at(r, r.G, z[t]) * Fq) / max(at(r, r.ρ, z[t]), 1e-280) for t in eachindex(z)]
end
"Variance of the mean of an autocorrelated series, by batch means."
function bmvar(φ); n = length(φ); b = max(5, floor(Int, sqrt(n))); k = n ÷ b; var([mean(@view φ[(i-1)*b+1:i*b]) for i in 1:k]) / k; end
batches(φ) = (n = length(φ); b = max(5, floor(Int, sqrt(n))); [mean(@view φ[(i-1)*b+1:i*b]) for i in 1:n÷b])
"""Weight on the correction, judged inside the fitting half, on draws that the trial fit did not see (they did help to
choose its configuration): 1 if it clearly works (variance below a quarter of the plain one), else the batch-means optimum in [0,1].
`v₀` is Var_ρ(h): it floors the plain variance when no held-out draw falls in the tail."""
function weight(h, c, v₀)
    H, C = batches(h), batches(c); b = max(5, floor(Int, sqrt(length(h)))); var(C) < max(var(H), v₀ / b) / 4 && return 1.0
    v = H .- C; β = cov(H, v) / var(v); return isfinite(β) ? clamp(β, 0.0, 1.0) : 0.0
end
function refvar(f::Fit, r::Ref1, h::Function)
    n = length(r.ρ); H = [h(f.m[f.j] + f.σ[f.j] * (r.lo + (i - 1) * r.h)) for i in 1:n]; w = r.ρ ./ sum(r.ρ); μ = sum(w .* H); return sum(w .* (H .- μ) .^ 2)
end
refvar(f::Fit, r::Ref1, q::Real) = (ζ = (q - f.m[f.j]) / f.σ[f.j]; at(r, r.F, ζ) * at(r, r.G, ζ))
"The correction `c` of the plain values `h` with weight β. At β = 0 it is the plain value, even if the correction is not a number."
blend(h, c, β) = β == 0 ? h : h .- β .* (h .- c)
finite(X, S) = all(isfinite, X) && all(isfinite, S) || throw(ArgumentError("a draw or a gradient is not finite"))
"Two-fold cross-fitted estimates. Returns plain, corrected (β=1), guarded, and the guarded estimate's variance."
function estimate(X, S, j, funs, qs)
    finite(X, S); n = size(X, 2); K = length(funs) + length(qs); nv = zeros(K); co = zeros(K); gu = zeros(K); s2 = zeros(K)
    ev(k, f, r, X, e, z) = k <= length(funs) ? (funs[k].(X[j, :]), corrected(f, r, funs[k], e, z)) :
                           (Float64.(X[j, :] .<= qs[k-length(funs)]), corrected_cdf(f, r, qs[k-length(funs)], e, z))
    for (tr, te) in ((1:n÷2, n÷2+1:n), (n÷2+1:n, 1:n÷2))
        h = length(tr) ÷ 2; a, v = tr[1:h], tr[h+1:end]; cfg = choose(X[:, tr], S[:, tr], j)
        g = refit(X[:, a], S[:, a], j, cfg); rg = reference(g); eg, zg = resid(g, X[:, v], S[:, v])
        f = refit(X[:, tr], S[:, tr], j, cfg); r = reference(f); e, z = resid(f, X[:, te], S[:, te])
        for k in 1:K
            β = weight(ev(k, g, rg, X[:, v], eg, zg)..., refvar(g, rg, k <= length(funs) ? funs[k] : qs[k-length(funs)])); ht, ct = ev(k, f, r, X[:, te], e, z)
            φ = blend(ht, ct, β); nv[k] += mean(ht) / 2; co[k] += mean(ct) / 2; gu[k] += mean(φ) / 2; s2[k] += bmvar(φ) / 4
        end
    end
    return nv, co, gu, s2
end
end
