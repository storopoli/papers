# Can the swap identities of notes/conjecture-5-attempt.typ ("Moderate drift") certify
# D_n(s) ≥ 0 beyond the range n < 5s?  Two linear programmes.
#
# For a path w from 0 to s ≥ 1, write Q^(i) for the number of times 1 ≤ t ≤ i with S_t ≤ 0
# and R^(j) for n minus the first time at which the maximum of S on [j, n] is attained.  For
# every word m and every function K with K(q, r) = −K(r, q), the swap
# (B, m, C) ↦ (φ⁻¹(C), m, φ(B)) gives  Σ_{w = B m C} K(Q(B), R(C)) = 0.
# A certificate is a choice of kernels with
#       Σ_{0 ≤ i ≤ j ≤ n} K_{w[i+1..j]}(Q^(i), R^(j)) + t ≤ sign(R^(0) − Q^(n))     for every w,
# and summing over w gives D_n(s) ≥ t · #paths.
#
#  LP 1 (one pair (n, s) at a time): the kernel may depend on the word m, on the length and
#       the final height of B, and on (q, r).  Result: the optimal t equals D_n(s)/#paths.  The
#       swaps connect all paths, so this certificate says nothing more than D_n(s) ≥ 0.
#  LP 2 (all 3 ≤ n ≤ N and all s ≥ 1 at once): only pairs with S_i = 0 and S_j = s,
#       K = c · sign(r − q), and c depends only on the pattern of visits to the levels 0 and s
#       between i and j (as in the proof for n < 5s, where c = 1 for a direct upcrossing and
#       c = −1 for two consecutive ones).  Result: t < 0, no such certificate, already for N = 8.
#
# Needs the packages JuMP and HiGHS.  Usage: julia certificate_lp.jl

using JuMP, HiGHS

function path_data(n, code)
    x = [((code >> (k - 1)) & 1) == 1 ? 1 : -1 for k in 1:n]
    S = zeros(Int, n + 1)
    for k in 1:n; S[k+1] = S[k] + x[k]; end
    Q = zeros(Int, n + 1)
    for k in 1:n; Q[k+1] = Q[k] + (S[k+1] <= 0); end
    R = zeros(Int, n + 1); best = S[n+1]; arg = n
    for j in n:-1:0
        if S[j+1] >= best; best = S[j+1]; arg = j; end
        R[j+1] = n - arg
    end
    x, S, Q, R
end

function maximise(rows, rhs, nvars)
    model = Model(HiGHS.Optimizer); set_silent(model)
    @variable(model, c[1:nvars]); @variable(model, t <= 1)
    for (row, b) in zip(rows, rhs)
        @constraint(model, sum(v * c[id] for (id, v) in row; init = 0.0) + t <= b)
    end
    @objective(model, Max, t); optimize!(model)
    objective_value(model)
end

function lp1(n, s)
    vars = Dict{Any,Int}(); rows = Dict{Int,Int}[]; rhs = Int[]
    for code in 0:(2^n - 1)
        2 * count_ones(code) - n == s || continue
        x, S, Q, R = path_data(n, code)
        row = Dict{Int,Int}()
        for i in 0:n, j in i:n
            m = Tuple(x[i+1:j])
            key = (m, i, S[i+1], Q[i+1], R[j+1])
            dual = (m, n - j, s - S[j+1], R[j+1], Q[i+1])
            key == dual && continue
            sgn = key < dual ? 1 : -1
            id = get!(vars, min(key, dual), length(vars) + 1)
            row[id] = get(row, id, 0) + sgn
        end
        push!(rows, row); push!(rhs, sign(R[1] - Q[n+1]))
    end
    maximise(rows, rhs, length(vars)), sum(rhs) / length(rhs)
end

function runs(v)
    out = Tuple{Int,Int}[]
    for a in v
        if !isempty(out) && out[end][1] == a
            out[end] = (a, out[end][2] + 1)
        else
            push!(out, (a, 1))
        end
    end
    Tuple(out)
end

function lp2(N; exact)
    vars = Dict{Any,Int}(); rows = Dict{Int,Int}[]; rhs = Int[]
    for n in 3:N, s in 1:n
        (n + s) % 2 == 0 || continue
        for code in 0:(2^n - 1)
            2 * count_ones(code) - n == s || continue
            x, S, Q, R = path_data(n, code)
            row = Dict{Int,Int}()
            for i in 0:n, j in i+1:n
                (S[i+1] == 0 && S[j+1] == s) || continue
                pattern = runs([S[t+1] == s ? 1 : 0 for t in i:j if S[t+1] == 0 || S[t+1] == s])
                feature = exact ? pattern : count(r -> r[1] == 1, pattern)
                id = get!(vars, feature, length(vars) + 1)
                row[id] = get(row, id, 0) + sign(R[j+1] - Q[i+1])
            end
            push!(rows, row); push!(rhs, sign(R[1] - Q[n+1]))
        end
    end
    maximise(rows, rhs, length(vars)), length(vars)
end

println("LP 1: optimal t and D_n(s)/#paths")
for (n, s) in ((7, 1), (9, 1), (10, 2), (11, 1), (11, 3), (12, 2))
    t, d = lp1(n, s)
    println("  n = $n, s = $s:  t = ", round(t, digits = 6), ",  D_n(s)/#paths = ", round(d, digits = 6))
end
println("LP 2: optimal t (a certificate needs t ≥ 0)")
for N in (8, 11), exact in (false, true)
    t, nv = lp2(N; exact)
    println("  n ≤ $N, coefficients by ", exact ? "the exact pattern of visits" : "the number of upcrossings",
        " ($nv coefficients):  t = ", round(t, digits = 4))
end
