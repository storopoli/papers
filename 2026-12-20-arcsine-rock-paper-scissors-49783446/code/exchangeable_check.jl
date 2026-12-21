# Exchangeable form of the game between Alice (P⁺) and Bob (T⁺); see the section
# "An exchangeable strengthening" of notes/conjecture-5-attempt.typ.
#
# For a vector x of n real increments, sum over all n! orderings of x and put
#   N_A(x)    = #{P⁺ > T⁺} − #{P⁺ < T⁺},
#   N_A(x; v) = #{T⁺ = v < P⁺} − #{P⁺ = v < T⁺}        (v = 0, …, n),
#   N_B(x)    = #{T⁺ > P⁻} − #{T⁺ < P⁻}.
# The script
#   1. checks that the ±1 vector with k heads, shifted by −ε, gives N_A = k!(n−k)! D_n(2k−n)
#      with the conventions of the paper (ties in the partial sums count as "not positive",
#      and the first maximum is taken);
#   2. checks N_A(x) ≥ 0 and N_A(x; v) ≥ 0 on random real vectors;
#   3. checks whether the finer classes "first increment fixed", "last increment fixed" and
#      "cyclic rotations of one ordering" also have a non-negative net (they do not);
#   4. exhibits an integer vector x, no sub-sum of which vanishes, with N_B(x) + N_B(−x) < 0.
#
# Usage: julia exchangeable_check.jl [trials] [nmax]      (defaults 3000 and 8)

using Random

function nextperm!(a)
    n = length(a); i = n - 1
    while i >= 1 && a[i] >= a[i+1]; i -= 1; end
    i == 0 && return false
    j = n
    while a[j] <= a[i]; j -= 1; end
    a[i], a[j] = a[j], a[i]
    reverse!(a, i + 1, n)
    true
end

"(P⁺, T⁺, P⁻) of the walk with increments x[idx]."
function stats(x, idx)
    S = zero(eltype(x)); M = zero(eltype(x)); T = 0; P = 0; Pm = 0
    for k in eachindex(idx)
        S += x[idx[k]]
        if S > M; M = S; T = k; end
        P += S > 0; Pm += S < 0
    end
    P, T, Pm
end

function nets(x)
    n = length(x); idx = collect(1:n)
    NA = 0; NB = 0
    byv = zeros(Int, n + 1); byfirst = zeros(Int, n); bylast = zeros(Int, n); rotmin = 0
    while true
        P, T, Pm = stats(x, idx)
        a = sign(P - T)
        NA += a; NB += sign(T - Pm)
        a > 0 && (byv[T+1] += 1)
        a < 0 && (byv[P+1] -= 1)
        byfirst[idx[1]] += a; bylast[idx[n]] += a
        if idx[1] == 1
            r = 0
            for sh in 0:n-1
                P2, T2, _ = stats(x, circshift(idx, sh))
                r += sign(P2 - T2)
            end
            rotmin = min(rotmin, r)
        end
        nextperm!(idx) || break
    end
    (; NA, NB, refined = minimum(byv), first = minimum(byfirst), last = minimum(bylast), rot = rotmin)
end

"D_n(s) for the ±1 walk, with the conventions of the paper."
function D(n, k)
    d = 0
    for code in 0:(2^n - 1)
        count_ones(code) == k || continue
        S = 0; M = 0; T = 0; P = 0
        for j in 1:n
            S += ((code >> (j - 1)) & 1) == 1 ? 1 : -1
            if S > M; M = S; T = j; end
            P += S > 0
        end
        d += sign(P - T)
    end
    d
end

function main(trials, nmax)
    println("Julia ", VERSION)
    # 1. the coin-tossing game is a special case
    ok = true
    for n in 1:8, k in 0:n
        x = vcat(fill(1 - 1 // 1000, k), fill(-1 - 1 // 1000, n - k))
        ok &= nets(x).NA == factorial(k) * factorial(n - k) * D(n, k)
    end
    println("1. N_A(±1 shifted by −ε) = k!(n−k)! D_n(2k−n) for n ≤ 8: ", ok)

    # 2. and 3. random real vectors
    rng = MersenneTwister(20261221)
    worst = (; NA = 0, refined = 0); fails = Dict(:first => 0, :last => 0, :rot => 0)
    for _ in 1:trials
        n = rand(rng, 3:nmax)
        kind = rand(rng, 1:4)
        x = kind == 1 ? randn(rng, n) :
            kind == 2 ? randn(rng, n) .+ 0.4 :
            kind == 3 ? randn(rng, n) .- 0.4 :
                        randn(rng, n) .* rand(rng, [0.1, 1.0, 5.0], n)
        r = nets(x)
        worst = (; NA = min(worst.NA, r.NA), refined = min(worst.refined, r.refined))
        for key in keys(fails)
            r[key] < 0 && (fails[key] += 1)
        end
    end
    println("2. $trials random vectors, 3 ≤ n ≤ $nmax: min N_A = ", worst.NA,
        ", min over v of N_A(·; v) = ", worst.refined)
    println("3. vectors with a negative net in some finer class: first increment fixed ",
        fails[:first], ", last increment fixed ", fails[:last], ", rotation class ", fails[:rot])

    # 4. Bob against Carol is not exchangeable, even after symmetrising
    x = [-16, -9, -31, -6, 61, -7, -40] .// 1
    println("4. x = ", Int.(x), ": N_B(x) = ", nets(x).NB, ", N_B(−x) = ", nets(-x).NB)
end

main(length(ARGS) >= 1 ? parse(Int, ARGS[1]) : 3000, length(ARGS) >= 2 ? parse(Int, ARGS[2]) : 8)
