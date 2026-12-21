# Checks for the notes on Conjecture 5 (notes/conjecture-5-attempt.typ, "Moderate drift").
#
# For a path w from 0 to s ≥ 1, an upcrossing is a pair (i, j) with S_i = 0, S_j = s and
# 0 < S_t < s for i < t < j.  With c upcrossings (i_1, j_1), …, (i_c, j_c) put
#   Q_k = #{1 ≤ t ≤ i_k : S_t ≤ 0},   R_k = n − (first time the maximum of S on [j_k, n] is attained).
# The script checks, by enumerating all paths,
#   (I0)  Σ_w Σ_k        sign(R_k − Q_k)     = 0      for all n, s ≥ 1,
#   (I1)  Σ_w Σ_{k<c}    sign(R_{k+1} − Q_k) = 0      for all n, s ≥ 1,
#   (c)   c ≤ 2 whenever n < 5s,
#   (G)   D_n(s) = Σ_w Σ_{k<c} [h_k(R_{k+1}) − h_k(R_1)],  h_k(y) = sign(y − Q_k) − sign(y − Q_{k+1}),
#         for all n, s ≥ 1,
#   (D)   D_n(s) = Σ_{w : c = 2, T⁺ < j_2} [sign(R_2 − Q_1) − sign(R_2 − Q_2)]   whenever n < 5s,
# where D_n(s) = #{P⁺ > T⁺, S_n = s} − #{P⁺ < T⁺, S_n = s}, and that the formula (D) fails for
# some n ≥ 5s.  It also prints the positive and the negative part of (G) for a few (n, s),
# leaving out the terms with R_{k+1} = R_1, which cancel.
#
# Usage: julia upcrossing_check.jl [nmax]      (default 20)

function check(n, s)
    S = zeros(Int, n + 1)
    D = 0; I0 = 0; I1 = 0; F = 0; cmax = 0; pos = 0; neg = 0
    for code in 0:(2^n - 1)
        2 * count_ones(code) - n == s || continue
        for k in 1:n
            S[k+1] = S[k] + (((code >> (k - 1)) & 1) == 1 ? 1 : -1)
        end
        # Q^{(i)} and R^{(j)} for every prefix and suffix
        Qp = zeros(Int, n + 1)
        for k in 1:n
            Qp[k+1] = Qp[k] + (S[k+1] <= 0)
        end
        Rs = zeros(Int, n + 1)
        best = S[n+1]; arg = n
        for j in n:-1:0
            if S[j+1] >= best
                best = S[j+1]; arg = j
            end
            Rs[j+1] = n - arg
        end
        T = n - Rs[1]
        D += sign(Rs[1] - Qp[n+1])
        # upcrossings
        Q = Int[]; R = Int[]; J = Int[]
        lastzero = 0; fresh = true
        for t in 1:n
            if S[t+1] == 0
                lastzero = t; fresh = true
            elseif S[t+1] == s && fresh
                push!(Q, Qp[lastzero+1]); push!(R, Rs[t+1]); push!(J, t)
                fresh = false
            end
        end
        c = length(Q); cmax = max(cmax, c)
        for k in 1:c
            I0 += sign(R[k] - Q[k])
        end
        for k in 1:c-1
            I1 += sign(R[k+1] - Q[k])
        end
        if c == 2 && T < J[2]
            F += sign(R[2] - Q[1]) - sign(R[2] - Q[2])
        end
        for k in 1:c-1
            R[k+1] == R[1] && continue
            pos += sign(R[k+1] - Q[k]) - sign(R[k+1] - Q[k+1])
            neg += sign(R[1] - Q[k]) - sign(R[1] - Q[k+1])
        end
    end
    (; D, I0, I1, F, cmax, pos, neg)
end

function main(nmax)
    ok = true
    fails = Tuple{Int,Int}[]
    for n in 1:nmax, s in 1:n
        (n + s) % 2 == 0 || continue
        r = check(n, s)
        ok &= (r.I0 == 0) && (r.I1 == 0) && (r.D == r.pos - r.neg)
        if (n, s) in ((9, 1), (13, 1), (19, 1), (20, 2), (20, 4))
            println("n = $n, s = $s: D = ", r.D, " = ", r.pos, " − ", r.neg)
        end
        if n < 5s
            ok &= (r.cmax <= 2) && (r.D == r.F) && (r.D >= 0)
            ok &= (r.D > 0) == (3s <= n)
        elseif r.D != r.F
            push!(fails, (n, s))
        end
    end
    println("n ≤ $nmax: identities (I0), (I1), (G) for all s ≥ 1, and c ≤ 2, D_n(s) = formula (D) ≥ 0, ",
        "D_n(s) > 0 ⟺ 3s ≤ n, for n < 5s: ", ok)
    println("pairs (n, s) with n ≥ 5s where the formula (D) differs from D_n(s): ",
        length(fails), isempty(fails) ? "" : ", the first being $(fails[1])")
end

main(isempty(ARGS) ? 20 : parse(Int, ARGS[1]))
