# Can the injection asked for by the refined conjecture, in its exchangeable form
# (notes/conjecture-5-attempt.tex, "An exchangeable strengthening of (A)"), be a local move?
#
# For a vector x of n real numbers and a level v, the losers are the orderings of x with
# P⁺ = v < T⁺ and the winners are the orderings with T⁺ = v < P⁺.  For each family of moves
# below, a bipartite matching decides whether every loser can be sent to a different winner
# that is obtained from it by one move of the family.  Vectors are random (fixed seed).
# Result: for every family there are classes (x, v) without such an injection, already at n = 4 or 5.
#
# Usage: julia local_moves.jl [nmax]     (default 7)

using Random

function perms(n)
    n == 1 && return [[1]]
    out = Vector{Vector{Int}}()
    for p in perms(n - 1), i in 1:n; q = copy(p); insert!(q, i, n); push!(out, q); end
    out
end
function PT(x, p)
    s = 0.0; m = 0.0; t = 0; c = 0
    for k in eachindex(p); s += x[p[k]]; s > 0 && (c += 1); if s > m; m = s; t = k; end; end
    c, t
end
rot(p) = [circshift(p, k) for k in 1:(length(p)-1)]
function single(p)          # move one entry to another place
    n = length(p); out = Vector{Vector{Int}}()
    for i in 1:n, j in 1:n; i == j && continue; q = copy(p); e = q[i]; deleteat!(q, i); insert!(q, j, e); push!(out, q); end
    unique(out)
end
function blockswap(p)       # A B C D ↦ A C B D
    n = length(p); out = Vector{Vector{Int}}()
    for a in 0:n-2, b in a+1:n-1, c in b+1:n; push!(out, vcat(p[1:a], p[b+1:c], p[a+1:b], p[c+1:n])); end
    unique(out)
end
function blockrev(p)        # reverse a block
    n = length(p); out = Vector{Vector{Int}}()
    for a in 1:n-1, b in a+1:n; push!(out, vcat(p[1:a-1], reverse(p[a:b]), p[b+1:n])); end
    out
end
adj(p) = [begin q = copy(p); q[i], q[i+1] = q[i+1], q[i]; q end for i in 1:(length(p)-1)]

function matchable(L, W, nbr)   # can every loser be matched to a distinct winner among nbr(loser)?
    Wi = Dict(w => i for (i, w) in enumerate(W)); mt = zeros(Int, length(W))
    adjl = [[Wi[q] for q in nbr(l) if haskey(Wi, q)] for l in L]
    function try_(u, seen)
        for v in adjl[u]
            seen[v] && continue; seen[v] = true
            if mt[v] == 0 || try_(mt[v], seen); mt[v] = u; return true; end
        end
        false
    end
    all(u -> try_(u, falses(length(W))), eachindex(L))
end

fams = ["rotation" => rot, "single move" => single, "block swap" => blockswap, "block reversal" => blockrev, "adjacent transposition" => adj]
Random.seed!(1)
for n in 4:(length(ARGS) >= 1 ? parse(Int, ARGS[1]) : 7)
    P = perms(n); fails = [0 for _ in fams]; trials = n <= 6 ? 200 : 40; tot = 0; fewer = 0
    for _ in 1:trials
        x = rand() < 0.5 ? randn(n) : randn(n) .+ 0.5 * rand()
        pt = Dict(p => PT(x, p) for p in P)
        for v in 0:n
            L = [p for p in P if pt[p][1] == v && pt[p][2] > v]; W = [p for p in P if pt[p][2] == v && pt[p][1] > v]
            isempty(L) && continue; tot += 1
            length(W) < length(L) && (fewer += 1)
            for (i, (_, f)) in enumerate(fams); matchable(L, W, f) || (fails[i] += 1); end
        end
    end
    println("n = $n: $trials vectors, $tot classes (x, v) with a loser; classes with fewer winners than losers: $fewer")
    for (i, (k, _)) in enumerate(fams); println("      no injection by ", rpad(k, 24), fails[i], " classes"); end
end
