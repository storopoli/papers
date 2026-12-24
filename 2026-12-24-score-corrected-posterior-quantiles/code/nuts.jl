# NUTS (multinomial, biased progressive, diagonal metric, warmup in windows as in nutpie). Used in the first benchmark and in scaling.jl.
module Core
using LinearAlgebra, Random, Statistics

# ---------------------------------------------------------------- NUTS
mutable struct Tree
    q⁻::Vector{Float64}; p⁻::Vector{Float64}; g⁻::Vector{Float64}; q⁺::Vector{Float64}; p⁺::Vector{Float64}; g⁺::Vector{Float64}
    q::Vector{Float64}; g::Vector{Float64}; ℓ::Float64
    logw::Float64
    ρ::Vector{Float64}
    ok::Bool
    α::Float64; n::Int
end

function leapfrog(ℓπ∇, q, p, g, ε, M⁻¹)
    p½ = p .+ (ε / 2) .* g
    q′ = q .+ ε .* M⁻¹ .* p½
    ℓ, g′ = ℓπ∇(q′)
    return q′, p½ .+ (ε / 2) .* g′, g′, ℓ
end

noturn(ρ, p⁻, p⁺, M⁻¹) = dot(ρ, M⁻¹ .* p⁻) > 0 && dot(ρ, M⁻¹ .* p⁺) > 0

function build(rng, ℓπ∇, q, p, g, v, j, ε, M⁻¹, H₀)
    if j == 0
        q′, p′, g′, ℓ = leapfrog(ℓπ∇, q, p, g, v * ε, M⁻¹)
        H = -ℓ + 0.5 * sum(abs2.(p′) .* M⁻¹)
        Δ = H₀ - H
        isfinite(Δ) || (Δ = -Inf)
        return Tree(q′, p′, g′, q′, p′, g′, q′, g′, ℓ, Δ, copy(p′), Δ > -1000, min(1.0, exp(Δ)), 1)
    end
    a = build(rng, ℓπ∇, q, p, g, v, j - 1, ε, M⁻¹, H₀)
    a.ok || return a
    b = v == 1 ? build(rng, ℓπ∇, a.q⁺, a.p⁺, a.g⁺, v, j - 1, ε, M⁻¹, H₀) :
                 build(rng, ℓπ∇, a.q⁻, a.p⁻, a.g⁻, v, j - 1, ε, M⁻¹, H₀)
    return combine(rng, a, b, v, M⁻¹, false)
end

logadd(a, b) = (m = max(a, b); m == -Inf ? -Inf : m + log(exp(a - m) + exp(b - m)))

function combine(rng, a, b, v, M⁻¹, biased)
    α = a.α + b.α; n = a.n + b.n
    logw = logadd(a.logw, b.logw)
    if !b.ok
        a.α = α; a.n = n; a.ok = false
        return a
    end
    take = log(rand(rng)) < b.logw - (biased ? a.logw : logw)
    s = take ? b : a
    l, r = v == 1 ? (a, b) : (b, a)
    ρ = a.ρ .+ b.ρ
    ok = noturn(ρ, l.p⁻, r.p⁺, M⁻¹) &&
         noturn(l.ρ .+ r.p⁻, l.p⁻, r.p⁻, M⁻¹) &&
         noturn(r.ρ .+ l.p⁺, l.p⁺, r.p⁺, M⁻¹)
    return Tree(l.q⁻, l.p⁻, l.g⁻, r.q⁺, r.p⁺, r.g⁺, s.q, s.g, s.ℓ, logw, ρ, ok, α, n)
end

function transition(rng, ℓπ∇, q, g, ℓ, ε, M⁻¹; maxdepth = 10)
    p = randn(rng, length(q)) ./ sqrt.(M⁻¹)
    H₀ = -ℓ + 0.5 * sum(abs2.(p) .* M⁻¹)
    t = Tree(q, p, g, q, p, g, q, g, ℓ, 0.0, copy(p), true, 0.0, 0)
    for j in 0:maxdepth-1
        v = rand(rng, Bool) ? 1 : -1
        b = v == 1 ? build(rng, ℓπ∇, t.q⁺, t.p⁺, t.g⁺, 1, j, ε, M⁻¹, H₀) :
                     build(rng, ℓπ∇, t.q⁻, t.p⁻, t.g⁻, -1, j, ε, M⁻¹, H₀)
        t = combine(rng, t, b, v, M⁻¹, true)
        t.ok || break
    end
    return t
end

"""One chain. Returns draws (d×N), scores (d×N), gradient counts (warmup, sampling)."""
function nuts(rng, ℓπ∇, q₀; warmup = 1000, N = 1000, δ = 0.8)
    d = length(q₀); q::Vector{Float64} = copy(q₀); ℓ::Float64, g::Vector{Float64} = ℓπ∇(q)
    M⁻¹ = 1 ./ clamp.(abs.(g), 1e-4, 1e8); ε = 0.1
    # crude initial step size
    for _ in 1:50
        p = randn(rng, d) ./ sqrt.(M⁻¹); H₀ = -ℓ + 0.5 * sum(abs2.(p) .* M⁻¹)
        t = build(rng, ℓπ∇, q, p, g, 1, 0, ε, M⁻¹, H₀)
        t.α > 0.8 ? (ε *= 1.5) : (t.α < 0.5 ? (ε /= 2) : break)
    end
    μ = log(10ε); H̄ = 0.0; logε̄ = 0.0; m = 0
    # nutpie-style: short early windows, metric √(var(draws)/var(scores))
    ends = [e for e in (20, 40, 70, 120, 200, 350, 600) if e < warmup - 100]; push!(ends, warmup - 100)
    buf = Vector{Vector{Float64}}(); bug = Vector{Vector{Float64}}(); gw = 0; gs = 0
    Q = zeros(d, N); G = zeros(d, N)
    for i in 1:warmup+N
        t = transition(rng, ℓπ∇, q, g, ℓ, ε, M⁻¹)
        q, g, ℓ = t.q, t.g, t.ℓ
        if i <= warmup
            gw += t.n; m += 1
            H̄ = (1 - 1 / (m + 10)) * H̄ + (δ - t.α / t.n) / (m + 10)
            logε = μ - sqrt(m) / 0.05 * H̄
            η = m^-0.75; logε̄ = η * logε + (1 - η) * logε̄
            ε = exp(logε)
            i <= warmup - 100 && (push!(buf, q); push!(bug, g))
            if i in ends
                V = var(reduce(hcat, buf); dims = 2)[:]; W = var(reduce(hcat, bug); dims = 2)[:]
                M⁻¹ = clamp.(sqrt.((V .+ 1e-20) ./ (W .+ 1e-20)), 1e-12, 1e12)
                empty!(buf); empty!(bug); μ = log(10ε); H̄ = 0.0; logε̄ = 0.0; m = 0
            end
            i == warmup && (ε = exp(logε̄))
        else
            gs += t.n; Q[:, i-warmup] = q; G[:, i-warmup] = g
        end
    end
    return (; Q, G, gw, gs, ε)
end
end
