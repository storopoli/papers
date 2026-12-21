# Search for a "natural" bijection of the set of paths that maps every losing path to a
# winning one; see "What fails" in notes/conjecture-5-attempt.typ.
#
# Generators (all are bijections of {+1, −1}^n):
#   r  reversal of the order of the steps,     v  change of sign of every step,
#   c  rotation of the steps by one place,
#   the rearrangements of Sparre Andersen type: split the steps x_k into the class with
#   S_k > 0 (or S_k ≥ 0) and the rest, optionally reverse either block, and put either block
#   first.  Four of these sixteen maps are bijections (among them Sparre Andersen's φ); they
#   and their inverses are used.
# All compositions of at most `maxlen` generators are formed (identified when they agree on the
# paths of length 5), and each is tested for n = 5, 6, … until it fails:
#   game A: P⁺ < T⁺ at w must imply P⁺ > T⁺ at the image,
#   game B: T⁺ < P⁻ at w must imply T⁺ > P⁻ at the image.
#
# Usage: julia bijection_search.jl [maxlen]      (default 4; takes a few minutes)

steps(code, n) = [((code >> (k - 1)) & 1) == 1 ? 1 : -1 for k in 1:n]
tocode(x) = sum((x[k] == 1 ? 1 : 0) << (k - 1) for k in eachindex(x); init = 0)

function margin(x, game)
    S = 0; M = 0; T = 0; P = 0; Pm = 0
    for k in eachindex(x)
        S += x[k]
        if S > M; M = S; T = k; end
        P += S > 0; Pm += S < 0
    end
    game == 1 ? P - T : T - Pm
end

function rearrange(x, weak, revpos, revneg, posfirst)
    S = 0; pos = Int[]; neg = Int[]
    for e in x
        S += e
        (weak ? S >= 0 : S > 0) ? push!(pos, e) : push!(neg, e)
    end
    revpos && reverse!(pos); revneg && reverse!(neg)
    posfirst ? vcat(pos, neg) : vcat(neg, pos)
end

function generators(n)
    N = 2^n; G = Dict{String,Vector{Int}}()
    G["r"] = [tocode(reverse(steps(c, n))) for c in 0:N-1]
    G["v"] = [tocode(-steps(c, n)) for c in 0:N-1]
    G["c"] = [tocode(circshift(steps(c, n), 1)) for c in 0:N-1]
    for weak in (false, true), rp in (false, true), rn in (false, true), pf in (false, true)
        p = [tocode(rearrange(steps(c, n), weak, rp, rn, pf)) for c in 0:N-1]
        length(unique(p)) == N || continue
        name = "F" * join(Int.([weak, rp, rn, pf]))
        G[name] = p
        inv = zeros(Int, N)
        for c in 0:N-1; inv[p[c+1]+1] = c; end
        G[name*"i"] = inv
    end
    G
end

compose(p, q) = [q[p[c+1]+1] for c in 0:length(p)-1]        # first p, then q

function good(perm, n, game)
    for c in 0:2^n-1
        margin(steps(c, n), game) < 0 || continue
        margin(steps(perm[c+1], n), game) > 0 || return false
    end
    true
end

function main(maxlen)
    ns = 5:12
    G = [generators(n) for n in ns]
    names = sort(collect(keys(G[1])))
    println("generators: ", join(names, " "))
    seen = Set([collect(0:2^5-1)]); frontier = [(String[], collect(0:2^5-1))]
    best = [4, 4]; bestword = ["", ""]; total = 0
    for len in 1:maxlen
        next = Tuple{Vector{String},Vector{Int}}[]
        for (w, p) in frontier, g in names
            q = compose(p, G[1][g])
            q in seen && continue
            push!(seen, q); word = vcat(w, g); push!(next, (word, q)); total += 1
            for game in 1:2
                good(q, 5, game) || continue
                upto = 5
                for i in 2:length(ns)
                    pp = collect(0:2^ns[i]-1)
                    for h in word; pp = compose(pp, G[i][h]); end
                    good(pp, ns[i], game) || break
                    upto = ns[i]
                end
                if upto > best[game]
                    best[game] = upto; bestword[game] = join(word, " ")
                end
            end
        end
        frontier = next
    end
    println("compositions of at most $maxlen generators, distinct on paths of length 5: ", total)
    for game in 1:2
        println("game ", game == 1 ? "A" : "B", ": the best composition (", bestword[game],
            ") maps losses to wins for 5 ≤ n ≤ ", best[game], " and fails at n = ", best[game] + 1)
    end
end

main(isempty(ARGS) ? 4 : parse(Int, ARGS[1]))
