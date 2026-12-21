# Third round of checks for notes/conjecture-5-attempt.typ ("Third round").
#
# Everything is exact enumeration of ±1 paths.  P = #{k ≥ 1 : S_k > 0}, T = first time of the maximum,
# "net" of a set of paths = #{P > T} − #{P < T}.
#
#  (a) Upcrossings.  For a path with S_n = s ≥ 1 let c be its number of upcrossings of (0, s).
#      Observation: the net of the paths with c = 1 is ≤ 0, the net of the paths with c = k is ≥ 0
#      for every k ≥ 2, and the net of the paths with c ≤ 2 is ≥ 0.
#  (b) Classes with exactly one negative member: by M − S_n (only M − S_n = 0 is negative) and by the
#      number of visits to the maximum (only a unique maximum is negative).
#  (c) S_n = 1.  A path of length 2m+1 ending at 1 is a rotation of U·W with W a Dyck valley of depth
#      profile d_0, …, d_2m; the rotation that starts at the point k of the valley has
#          P − T = α(k) − β(k),   α(k) = #{j < k : d_j ≤ d_k},   β(k) = #{j > k : d_j ≥ d_k}.
#  (d) Bridges.  With e* the first positive excursion of maximal height, t* the first time of its
#      maximum inside it, T = t* + (total length of the excursions before e*) and
#      P = Σ_{positive} (length − 1).  For a multiset of signed excursions with a unique tallest
#      positive one, the net over all orderings has the sign of 2c − L, c = P − t*, L = total length
#      of the other excursions.  Dominant excursion: among bridges in which one excursion is strictly
#      taller than the others, positive, and at least (number of excursions + 1) long, net ≥ 0.
#  (e) Classes in which the net can be negative (first length at which this happens):
#      cycles of Sparre Andersen's map φ, rotation classes, dihedral classes (rotation and reversal),
#      multisets of ladder valleys, and, for bridges, multisets of unsigned excursions.  For S_n = 1
#      a valley class is one Dyck path with its 2m+1 points; also tested: a Dyck path together
#      with its mirror image.
#
# Usage: julia structure_check.jl [nmax]      (default 18)

steps(code, n) = Int8[((code >> (k - 1)) & 1) == 1 ? 1 : -1 for k in 1:n]
function PT(x)
    s = 0; m = 0; t = 0; p = 0
    for k in eachindex(x); s += x[k]; s > 0 && (p += 1); if s > m; m = s; t = k; end; end
    p, t, s, m
end
encode(x) = foldl((a, b) -> 2a + (b > 0), reverse(x); init = 0)

function upcrossings(S, n, s)
    c = 0; fresh = true
    for k in 1:n
        if S[k+1] == 0; fresh = true; elseif S[k+1] == s && fresh; c += 1; fresh = false; end
    end
    c
end

function φ(x)
    s = 0; pos = Int[]; neg = Int[]
    for k in eachindex(x); s += x[k]; s > 0 ? push!(pos, k) : push!(neg, k); end
    x[vcat(reverse(pos), neg)]
end

function rotcanon(code, n)
    best = code; c = code; mask = (1 << n) - 1
    for _ in 1:n; c = ((c << 1) & mask) | (c >> (n - 1)); best = min(best, c); end
    best
end
function bitrev(code, n)
    r = 0; for k in 0:(n-1); r |= ((code >> k) & 1) << (n - 1 - k); end; r
end

# ladder valleys of the periodic extension of a path with S_n = s ≥ 1, as a sorted list of words
function valleys(x, n, s)
    h = zeros(Int, 2n + 1); for k in 1:2n; h[k+1] = h[k] + x[mod1(k, n)]; end
    recs = [k for k in (n+1):(2n) if maximum(@view h[1:k]) < h[k+1]]
    words = String[]
    for (a, r) in enumerate(recs)
        nxt = a < s ? recs[a+1] : recs[1] + n
        push!(words, join(x[mod1(k, n)] == 1 ? 'u' : 'd' for k in (r+1):(nxt-1)))
    end
    sort(words)
end

# excursions of a bridge: (sign, shape as tuple of |heights|)
function excursions(x)
    out = Tuple{Int,Vector{Int}}[]; s = 0; cur = Int[]
    for k in eachindex(x)
        s += x[k]; push!(cur, abs(s))
        if s == 0; push!(out, (Int(x[k-length(cur)+1]), cur)); cur = Int[]; end
    end
    out
end

function main(nmax)
    okc = true; okc12 = true; tables = String[]
    first_neg = Dict(k => 0 for k in ("φ-cycles", "rotation classes", "dihedral classes", "valley multisets", "unsigned excursions of bridges",
                                      "S_n = 1: single Dyck paths", "S_n = 1: Dyck path and its mirror image"))
    one_neg_ms = true; one_neg_mv = true
    okdyck = true; okbridge = true; oksign = true; okdom = true
    for n in 3:nmax
        byc = Dict{Tuple{Int,Int},Int}(); ms = Dict{Int,Int}(); mv = Dict{Int,Int}()
        rot = Dict{Int,Int}(); dih = Dict{Int,Int}(); val = Dict{Any,Int}(); unsg = Dict{Any,Int}()
        sgn = Dict{Any,Vector{Int}}()      # signed multiset with unique tallest positive: (2c − L, net)
        dom = 0
        seen = n <= 16 ? falses(2^n) : falses(0)
        S = zeros(Int, n + 1)
        for code in 0:(2^n - 1)
            x = steps(code, n); p, t, s, m = PT(x); d = sign(p - t)
            for k in 1:n; S[k+1] = S[k] + x[k]; end
            ms[m-s] = get(ms, m - s, 0) + d
            nv = count(k -> S[k+1] == m, 0:n); mv[nv] = get(mv, nv, 0) + d
            r = rotcanon(code, n); rot[r] = get(rot, r, 0) + d
            dk = min(r, rotcanon(bitrev(code, n), n)); dih[dk] = get(dih, dk, 0) + d
            if s >= 1
                c = upcrossings(S, n, s); byc[(s, c)] = get(byc, (s, c), 0) + d
                if n <= 16; v = (s, valleys(x, n, s)); val[v] = get(val, v, 0) + d; end
            end
            if s == 1          # (c): the path is a rotation of U·W; recover the valley and the point k
                # the last record of the periodic extension before time n is the first maximum T
                # of the path; the valley runs from T (age 0) for n − 1 steps, and the path starts at age n − T
                k0 = n - t
                dep = zeros(Int, n); cur = 0          # depth profile d_0 … d_{n−1}, d_0 = 0 at the record
                for j in 1:(n-1); cur -= x[mod1(t + j, n)]; dep[j+1] = cur; end
                α = count(j -> dep[j+1] <= dep[k0+1], 0:(k0-1)); β = count(j -> dep[j+1] >= dep[k0+1], (k0+1):(n-1))
                okdyck &= (minimum(dep) >= 0) && (p - t == α - β)
            end
            if s == 0
                ex = excursions(x); ν = length(ex)
                hpos = [maximum(sh) for (sg, sh) in ex if sg == 1]
                if !isempty(hpos)
                    H = maximum(hpos); i = findfirst(e -> e[1] == 1 && maximum(e[2]) == H, ex)
                    tstar = findfirst(==(H), ex[i][2]); before = sum(length(e[2]) for e in ex[1:i-1]; init = 0)
                    Pf = sum(length(e[2]) - 1 for e in ex if e[1] == 1)
                    okbridge &= (t == tstar + before) && (p == Pf)
                    if count(==(H), hpos) == 1
                        key = sort([(sg, Tuple(sh)) for (sg, sh) in ex])
                        L = n - length(ex[i][2]); v = get!(sgn, key, [2 * (Pf - tstar) - L, 0]); v[2] += d
                    end
                    hall = [maximum(sh) for (sg, sh) in ex]
                    if count(==(maximum(hall)), hall) == 1 && H == maximum(hall) && length(ex[i][2]) >= ν + 1
                        dom += d
                    end
                else
                    okbridge &= (p == 0 && t == 0)
                end
                key = sort([Tuple(sh) for (sg, sh) in ex]); unsg[key] = get(unsg, key, 0) + d
            end
            if n <= 16 && !seen[code+1]       # φ-cycle through this path
                net = 0; y = x; cc = code
                while !seen[cc+1]
                    seen[cc+1] = true; pp, tt, _, _ = PT(y); net += sign(pp - tt); y = φ(y); cc = encode(y)
                end
                net < 0 && first_neg["φ-cycles"] == 0 && (first_neg["φ-cycles"] = n)
            end
        end
        for ((s, c), v) in byc; okc &= c == 1 ? v <= 0 : v >= 0; end
        if n >= nmax - 1
            for s in 1:2
                haskey(byc, (s, 1)) || continue
                cmax = maximum(c for (s2, c) in keys(byc) if s2 == s)
                push!(tables, "    n = $n, S_n = $s: net for 1, 2, … upcrossings: " * join((byc[(s, c)] for c in 1:cmax), ", "))
            end
        end
        for ((s, c), v) in byc; c == 1 && (okc12 &= v + get(byc, (s, 2), 0) >= 0); end
        mirror(w) = join(ch == 'u' ? 'd' : 'u' for ch in reverse(w))
        for ((s, ws), v) in val
            s == 1 || continue
            v < 0 && first_neg["S_n = 1: single Dyck paths"] == 0 && (first_neg["S_n = 1: single Dyck paths"] = n)
            v + val[(1, [mirror(ws[1])])] < 0 && first_neg["S_n = 1: Dyck path and its mirror image"] == 0 &&
                (first_neg["S_n = 1: Dyck path and its mirror image"] = n)
        end
        n >= 4 && (one_neg_ms &= count(<(0), values(ms)) == 1 && ms[0] < 0)
        n >= 4 && (one_neg_mv &= count(<(0), values(mv)) == 1 && mv[1] < 0)
        for (name, d) in (("rotation classes", rot), ("dihedral classes", dih), ("valley multisets", val), ("unsigned excursions of bridges", unsg))
            any(<(0), values(d)) && first_neg[name] == 0 && (first_neg[name] = n)
        end
        for v in values(sgn); oksign &= v[1] * v[2] >= 0; end
        okdom &= dom >= 0
    end
    println("3 ≤ n ≤ $nmax")
    println("(a) net ≤ 0 for one upcrossing and ≥ 0 for every larger number of upcrossings, all s ≥ 1: ", okc)
    println("    net ≥ 0 for the paths with at most two upcrossings, all s ≥ 1: ", okc12)
    foreach(println, tables)
    println("(b) for 4 ≤ n ≤ $nmax the only negative class by M − S_n is M − S_n = 0: ", one_neg_ms)
    println("    for 4 ≤ n ≤ $nmax the only negative class by the number of visits to the maximum is a unique maximum: ", one_neg_mv)
    println("(c) S_n = 1: P − T = α(k) − β(k) for the Dyck valley and its point k: ", okdyck)
    println("(d) bridges: T = t* + length before e*, P = Σ(length − 1) over positive excursions: ", okbridge)
    println("    signed multisets with a unique tallest positive excursion: (2c − L)·net ≥ 0: ", oksign)
    println("    dominant positive excursion: net ≥ 0: ", okdom)
    println("(e) first length with a class of negative net (φ-cycles, valley multisets and Dyck paths searched up to n = 16):")
    for k in sort(collect(keys(first_neg))); println("      ", rpad(k, 42), first_neg[k] == 0 ? "none" : first_neg[k]); end
end

main(length(ARGS) >= 1 ? parse(Int, ARGS[1]) : 18)
