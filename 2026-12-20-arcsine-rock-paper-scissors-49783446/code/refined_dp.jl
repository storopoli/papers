# Exact integer check of the refined form of Conjecture 5 (notes/conjecture-5-attempt.tex).
#
# For a game in which X should beat Y, put
#     R(v) = #{Y = v < X} - #{X = v < Y},
# the surplus of wins over losses among the paths whose smaller score is v.  The sum of R(v)
# over v is #{X > Y} - #{X < Y}.  The refined conjecture says R(v) >= 0 for every v, for
#     game 1:  X = P+,   Y = Tmax        and        game 2:  X = Tmax,  Y = P-.
#
# The path is split at its first maximum (time u, height m), as in exact_dp.jl.  With
#     game 1:  j = #{1 <= k <= u : S_k <= 0},  i = #{k > u : S_k > 0},   P+ = u - j + i,
#     game 2:  j = #{1 <= k <= u : S_k >= 0},  i = #{k > u : S_k < 0},   P- = u - j + i,
# the two segments are independent given (u, m).  All arithmetic is in Int128 and exact, which
# limits NMAX to 126.
# Usage: julia -t auto refined_dp.jl NMAX out.csv
const NMAX = parse(Int, ARGS[1])
@assert NMAX <= 126
const I = Int128
# pre[u+1, j+1]: number of paths that first hit m at time u with j = #{1 <= k <= u : cond(S_k)}
function pre_dp(m, cond)
    N = NMAX; out = zeros(I, N + 1, N + 1)
    if m == 0; out[1, 1] = 1; return out; end
    off = N + 1
    cur = zeros(I, m + N, N + 1); nxt = similar(cur)
    cur[0 + off, 1] = 1
    for u in 1:N
        fill!(nxt, 0)
        for s in max(-(u - 1), -N):min(m - 1, u - 1), j in 0:(u - 1)
            p = cur[s + off, j + 1]; p == 0 && continue
            for d in (-1, 1)
                t = s + d; c = cond(t) ? 1 : 0
                if t == m; out[u + 1, j + 1 + c] += p
                elseif t >= -N; nxt[t + off, j + 1 + c] += p; end
            end
        end
        cur, nxt = nxt, cur
    end
    out
end
# post[L+1, i+1]: number of paths of length L that stay <= 0 with i = #{1 <= k <= L : cond(m + S_k)}
function post_dp(m, cond)
    N = NMAX; cur = zeros(I, N + 1, N + 1); nxt = similar(cur); out = zeros(I, N + 1, N + 1)
    cur[1, 1] = 1; out[1, 1] = 1
    for L in 1:N
        fill!(nxt, 0)
        for d in 0:(L - 1), i in 0:(L - 1)
            p = cur[d + 1, i + 1]; p == 0 && continue
            for e in (-1, 1)
                t = d + e; t < 0 && continue
                nxt[t + 1, i + 1 + (cond(m - t) ? 1 : 0)] += p
            end
        end
        cur, nxt = nxt, cur
        for i in 0:L; out[L + 1, i + 1] = sum(@view cur[:, i + 1]); end
    end
    out
end
function main()
    N = NMAX
    # hi[g, n, v+1] = #{Tmax = v, i > j};  lo[g, n, v+1] = #{u - j + i = v, i < j};  tot = totals
    hi = zeros(I, 2, N, N + 1); lo = zeros(I, 2, N, N + 1); tot = zeros(I, 2, N, 2)
    lk = ReentrantLock()
    Threads.@threads for m in 0:N
        h = zeros(I, 2, N, N + 1); l = zeros(I, 2, N, N + 1); t = zeros(I, 2, N, 2)
        for (g, cpre, cpost) in ((1, s -> s <= 0, s -> s > 0), (2, s -> s >= 0, s -> s < 0))
            pre = pre_dp(m, cpre); post = post_dp(m, cpost)
            for u in m:(m == 0 ? 0 : N), L in 0:(N - u)
                n = u + L; n == 0 && continue
                for j in 0:u
                    pj = pre[u + 1, j + 1]; pj == 0 && continue
                    for i in 0:L
                        q = post[L + 1, i + 1]; q == 0 && continue
                        if i > j; h[g, n, u + 1] += pj * q; t[g, n, 1] += pj * q
                        elseif i < j; l[g, n, u + i - j + 1] += pj * q; t[g, n, 2] += pj * q; end
                    end
                end
            end
        end
        lock(lk) do; hi .+= h; lo .+= l; tot .+= t; end
    end
    # game 1: P+ > Tmax <=> i > j, so R(v) = hi - lo.   game 2: Tmax > P- <=> i < j, so R(v) = lo - hi.
    R(g, n) = g == 1 ? [hi[1, n, v + 1] - lo[1, n, v + 1] for v in 0:n] : [lo[2, n, v + 1] - hi[2, n, v + 1] for v in 0:n]
    open(ARGS[2], "w") do io
        println(io, "n,A>B,B>A,B>C,C>B,min_v R_AB(v),min_v R_BC(v)")
        for n in 1:N
            RA = R(1, n); RB = R(2, n)
            @assert sum(RA) == tot[1, n, 1] - tot[1, n, 2]
            @assert sum(RB) == tot[2, n, 2] - tot[2, n, 1]
            println(io, join((n, tot[1, n, 1], tot[1, n, 2], tot[2, n, 2], tot[2, n, 1], minimum(RA), minimum(RB)), ","))
        end
    end
    println("refined inequality for every level v and every n <= $N:  Alice-Bob ", all(all(>=(0), R(1, n)) for n in 1:N),
        ",  Bob-Carol ", all(all(>=(0), R(2, n)) for n in 1:N))
    marg(g, n) = (g == 1 ? tot[1, n, 1] - tot[1, n, 2] : tot[2, n, 2] - tot[2, n, 1]) // (I(1) << n)
    println("exact margins >= 1/16 for 3 <= n <= $N:  ", all(marg(1, n) >= 1 // 16 && marg(2, n) >= 1 // 16 for n in 3:N))
end
main()
