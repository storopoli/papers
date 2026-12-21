# Path-by-path checks of the reformulations in notes/conjecture-5-attempt.typ
# ("Three reformulations" and "What fails").  Everything is exhaustive enumeration.
#
#  (a) first passage to 1:   P⁺(w) − T⁺(w) = P⁼(y) − T⁺(y) − 2l  when w first hits 1 at time
#      2l + 1 and y is the rest of the path (P⁼ counts the times with y_k ≥ 0);
#  (b) tallest excursion:    if w = B·e·κ, where e is the excursion that contains the first
#      maximum, then U = ρ − 1 + P⁺(κ) and V = |B| − P⁺(B), where ρ is the time from the first
#      maximum to the end of e, and U, V are the two counts of the Peak lemma;
#  (c) excursion formula for P⁺ − T⁺ at φ(w), φ being Sparre Andersen's rearrangement;
#  (d) class-wise nets: Alice's net count within classes of paths with a given range
#      max − min, and within the classes (height of the first maximum, ρ, |B| + |κ|) of (b);
#      Bob's net count against Carol within classes |S_n| = const.
#
# Usage: julia reformulation_check.jl [nmax]      (default 16)

heights(x) = accumulate(+, x; init = 0)

function PT(x)
    S = 0; M = 0; T = 0; P = 0; Pw = 0; Pm = 0
    for k in eachindex(x)
        S += x[k]
        if S > M; M = S; T = k; end
        P += S > 0; Pw += S >= 0; Pm += S < 0
    end
    (; P, T, Pw, Pm, M, s = S)
end

function phi(x)
    S = 0; pos = Int[]; neg = Int[]
    for e in x
        S += e
        S > 0 ? push!(pos, e) : push!(neg, e)
    end
    vcat(reverse(pos), neg)
end

"Right-hand side of the excursion formula (c)."
function excursion_formula(x)
    n = length(x); S = heights(x)
    # split into excursions and the final meander
    pieces = Vector{UnitRange{Int}}(); start = 1
    for k in 1:n
        if S[k] == 0
            push!(pieces, start:k); start = k + 1
        end
    end
    meander = start:n
    splus = (isempty(meander) || S[n] < 0) ? 0 : S[n]
    ispos(r) = S[first(r)] > 0
    c = count(ispos, pieces)
    total = c - (splus == 0 ? 1 : 0)
    c == 0 && splus == 0 && (total = 0)          # no positive time at all: P⁺ = T⁺ = 0 at φ(w)
    # final meander: times 0 ≤ j < r at which it is at or above its final height
    if splus > 0
        r = length(meander)
        hs = vcat(0, S[meander])
        total -= count(j -> hs[j+1] >= splus, 0:r-1)
    end
    after = c                                    # positive excursions after the current piece
    for r in pieces
        if ispos(r)
            after -= 1
            κ = splus + after
            total -= count(k -> S[k] > κ, first(r):last(r)-2)   # the last two times are left out
        else
            κ = splus + after
            total += count(k -> -S[k] < κ, r)
        end
    end
    total
end

function main(nmax)
    okA = true; okB = true; okC = true
    rangeA = Dict{Int,Int}(); badrange = 0
    firstbadclass = nothing; firstbadabs = nothing
    for n in 1:nmax
        cls = Dict{NTuple{3,Int},Int}(); rng = Dict{Int,Int}(); absB = Dict{Int,Int}()
        for code in 0:(2^n - 1)
            x = [((code >> (k - 1)) & 1) == 1 ? 1 : -1 for k in 1:n]
            S = heights(x); st = PT(x)
            # (a)
            f = findfirst(==(1), S)
            if f !== nothing
                y = x[f+1:end]; sy = PT(y)
                okA &= st.P - st.T == sy.Pw - sy.T - (f - 1)
            end
            # (b)
            U = count(k -> S[k] > 0, st.T+1:n); V = count(k -> S[k] <= 0, 1:st.T)
            @assert U - V == st.P - st.T
            if st.M > 0
                g0 = something(findlast(k -> S[k] == 0, 1:st.T), 0)
                ret = findfirst(k -> S[k] == 0, st.T+1:n)
                if ret !== nothing
                    ρ = ret; B = x[1:g0]; κ = x[st.T+ρ+1:end]
                    okB &= (U == ρ - 1 + PT(κ).P) && (V == length(B) - PT(B).P)
                    key = (st.M, ρ, length(B) + length(κ))
                    cls[key] = get(cls, key, 0) + sign(U - V)
                end
            end
            # (c)
            sφ = PT(phi(x))
            okC &= sφ.P - sφ.T == excursion_formula(x)
            # (d)
            r = st.M - min(minimum(S), 0)
            rng[r] = get(rng, r, 0) + sign(st.P - st.T)
            absB[abs(st.s)] = get(absB, abs(st.s), 0) + sign(st.T - st.Pm)
        end
        minimum(values(rng)) < 0 && (badrange += 1)
        if firstbadclass === nothing
            bad = [(k, v) for (k, v) in cls if v < 0]
            isempty(bad) || (firstbadclass = (n, first(sort(bad))))
        end
        if firstbadabs === nothing
            bad = [(k, v) for (k, v) in absB if v < 0]
            isempty(bad) || (firstbadabs = (n, first(sort(bad))))
        end
    end
    println("n ≤ $nmax")
    println("(a) first passage to 1, every path: ", okA)
    println("(b) tallest excursion, every path that returns to 0 after the maximum: ", okB)
    println("(c) excursion formula at φ(w), every path: ", okC)
    println("(d) lengths n at which some range class has a negative net for Alice: ", badrange)
    println("    first class (M, ρ, |B|+|κ|) with a negative net for Alice: ", firstbadclass)
    println("    first class |S_n| with a negative net for Bob against Carol: ", firstbadabs)
end

main(isempty(ARGS) ? 16 : parse(Int, ARGS[1]))
