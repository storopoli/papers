# A test of one possible shape of a proof of the refined conjecture of
# notes/conjecture-5-attempt.typ, using only the joint table  J[t, p] = #{T⁺ = t, P⁺ = p}.
#
# Draw each path as an arrow from T⁺ to P⁺ on the levels 0..n.  P⁺ and T⁺ have the same law,
# so every level has as many arrows in as out.  A win is an ascending arrow (T = a < P = b), a
# loss a descending one (T = j > P = i).  The refined conjecture says that at every level v at
# least as many wins leave v as losses arrive at v.  A natural way to prove it would be a
# tiling: every loss (j → i) is closed into a cycle by a chain of wins
# i = a₀ < a₁ < … < a_k = j, one win from a_{l−1} to a_l for each l, and no win is used twice.
# (Such a tiling uses every win, because what is left would be balanced and ascending.)
# Result: a tiling exists for n = 3, 4 and for no 5 ≤ n ≤ 16, not even with fractional
# multiplicities.  So the wins and losses cannot be matched level by level in this way.
#
# Needs the packages JuMP and HiGHS.  Usage: julia chain_decomposition.jl [nmax]   (default 16)

using JuMP, HiGHS

function joint(n)
    J = zeros(Int, n + 1, n + 1)
    for c in 0:(2^n - 1)
        s = 0; m = 0; t = 0; p = 0
        for k in 1:n; s += ((c >> (k - 1)) & 1) == 1 ? 1 : -1; s > 0 && (p += 1); if s > m; m = s; t = k; end; end
        J[t + 1, p + 1] += 1
    end
    J
end

function feasible(J, integer)
    n = size(J, 1) - 1
    md = Model(HiGHS.Optimizer); set_silent(md)
    # f[a, b, j]: number of wins (T = a, P = b) used in chains that close a loss with T = j  (a < b ≤ j)
    idx = [(a, b, j) for a in 0:n for b in (a+1):n for j in b:n if J[a+1, b+1] > 0]
    @variable(md, f[idx] >= 0, integer = integer)
    for a in 0:n, b in (a+1):n
        J[a+1, b+1] > 0 || continue
        @constraint(md, sum(f[(a, b, j)] for j in b:n) == J[a+1, b+1])
    end
    for j in 0:n, v in 0:(j-1)
        inflow = AffExpr(0.0); outflow = AffExpr(0.0)
        for a in 0:(v-1); J[a+1, v+1] > 0 && add_to_expression!(inflow, f[(a, v, j)]); end
        for b in (v+1):j; J[v+1, b+1] > 0 && add_to_expression!(outflow, f[(v, b, j)]); end
        @constraint(md, inflow + J[j+1, v+1] == outflow)     # J[j+1, v+1] = losses with T = j, P = v
    end
    optimize!(md); termination_status(md)
end

for n in 3:(length(ARGS) >= 1 ? parse(Int, ARGS[1]) : 16)
    J = joint(n)
    println("n = $n   fractional tiling: ", feasible(J, false), "   integer tiling: ", n <= 14 ? feasible(J, true) : "not run")
end
