# When does one of three random balls meet the other two?
#
# On the line the answer is 2/3 of the time for every atomless law. In the plane that fails.
# Every number below except the simulation at the end is computed in exact integer arithmetic.
#   (1) six integer points for which only 8 of the 15 matchings have such a ball;
#   (2) a law on finitely many integer points for which six independent draws produce such a
#       ball with probability below 2/3 (an exact rational number).
#
# Run with:  julia -t4 one_meets_all.jl      (under half a minute, Julia 1.13.4)

const Pt = NTuple{2,Int}
sq(x, y) = Int128(x)^2 + Int128(y)^2

# The discs on ab and cd are disjoint iff √p + √q < √m, with p = |a-b|², q = |c-d|²,
# m = |a+b-c-d|². For integers this says m-p-q > 0 and 4pq < (m-p-q)².
function apart(a::Pt, b::Pt, c::Pt, d::Pt)
    m = sq(a[1] + b[1] - c[1] - d[1], a[2] + b[2] - c[2] - d[2])
    p = sq(a[1] - b[1], a[2] - b[2])
    q = sq(c[1] - d[1], c[2] - d[2])
    t = m - p - q
    t > 0 && 4p * q < t^2
end

# One of three balls meets the two others iff at most one of the three pairs is disjoint.
hub(x) = apart(x[1], x[2], x[3], x[4]) + apart(x[1], x[2], x[5], x[6]) +
         apart(x[3], x[4], x[5], x[6]) ≤ 1

function matchings(v)
    isempty(v) && return [Int[]]
    [vcat(v[1], v[j], m) for j in 2:length(v) for m in matchings(v[setdiff(2:length(v), j)])]
end

six = Pt[(2, 4), (2, 3), (0, 1), (4, 0), (0, 0), (3, 0)]
ms = matchings(collect(1:6))
println("(1) six points: ", count(m -> hub(six[m]), ms), " of ", length(ms), " matchings")

# (2) Each unordered pair {i,j} of atoms is a ball, with weight 1 if i = j and 2 otherwise.
# With A the 0/1 disjointness matrix and w the weights, the probability that at least two
# of the three pairs are disjoint is (3S - 2T)/k⁶, where S = Σ w_u d_u² with d = Aw, and
# T = Σ w_u w_v w_t A_uv A_vt A_ut.
function hubprob(P::Vector{Pt})
    k = length(P)
    prs = vcat([(i, i) for i in 1:k], [(i, j) for i in 1:k for j in i+1:k])
    n = length(prs)
    nd = (k + 63) ÷ 64                      # words holding the k pairs of weight 1
    pos(v) = v ≤ k ? v : 64nd + (v - k)     # pad, so that weights are constant on words
    W = (64nd + n - k + 63) ÷ 64
    B = zeros(UInt64, W, n)
    Threads.@threads :dynamic for u in 1:n
        a, b = P[prs[u][1]], P[prs[u][2]]
        for v in 1:n
            if apart(a, b, P[prs[v][1]], P[prs[v][2]])
                s = pos(v) - 1
                B[s>>6+1, u] |= UInt64(1) << (s & 63)
            end
        end
    end
    w(u) = u ≤ k ? 1 : 2
    d = [sum(count_ones, @view B[1:nd, u]) + 2sum(count_ones, @view B[nd+1:W, u]) for u in 1:n]
    paths = sum(Int128(w(u)) * Int128(d[u])^2 for u in 1:n)
    part = zeros(Int128, n)
    Threads.@threads :dynamic for u in 1:n
        acc = Int128(0)
        for v in 1:u-1                      # A_uu = 0 and A is symmetric
            s = pos(v) - 1
            (B[s>>6+1, u] >> (s & 63)) & 1 == 0 && continue
            c1 = 0; c2 = 0
            @inbounds for r in 1:nd
                c1 += count_ones(B[r, u] & B[r, v])
            end
            @inbounds @simd for r in nd+1:W
                c2 += count_ones(B[r, u] & B[r, v])
            end
            acc += w(v) * (c1 + 2c2)
        end
        part[u] = 2w(u) * acc
    end
    T = sum(part)
    k == 64 && println("    64 atoms: S = ", paths, ", T = ", T, ", 3S - 2T = ", 3paths - 2T)
    1 - (3paths - 2T) // Int128(k)^6
end

# brute force over all k⁶ draws, to test hubprob on small laws
brute(P) = count(x -> hub(x), Iterators.product(ntuple(_ -> P, 6)...)) // Int128(length(P))^6
for P in (six, Pt[(0, 0), (5, 1), (9, 7), (2, 8), (-4, 3)], Pt[(i^2, 0) for i in 1:5])
    @assert hubprob(P) == brute(P)
    println("check on ", length(P), " points: both methods give ", hubprob(P))
end

# Four short segments of equally spaced atoms: centre, step, number of atoms.
segment(c, s, m) = Pt[(c[1] + s[1] * (2i - m - 1), c[2] + s[2] * (2i - m - 1)) for i in 1:m]
function law(scale)
    vcat(segment((251000, -176000), (-6, 8), 5scale),
         segment((-188000, 15000), (10, 0), 5scale),
         segment((166000, 253000), (5, 9), 5scale),
         segment((-68000, 155000), (10, 0), scale))
end
for scale in (4, 8)
    P = law(scale)
    p = hubprob(P)
    println("(2) ", length(P), " atoms: P = ", p, " = ", round(Float64(p), digits = 6),
            p < 2 // 3 ? "  < 2/3" : "  > 2/3")
end

# a check of the counting for 64 atoms by simulation, with the same function `apart`
using Random
let P = law(4), rng = Xoshiro(1), N = 10^7
    f = count(_ -> hub(ntuple(_ -> rand(rng, P), 6)), 1:N) / N
    println("    simulation, 64 atoms: ", round(f, digits = 5), " ± ",
            round(sqrt(f * (1 - f) / N), digits = 5))
end
