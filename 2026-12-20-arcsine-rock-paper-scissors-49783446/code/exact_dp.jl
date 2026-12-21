# Exact win/loss probabilities for the simple random walk, for all n <= NMAX, by dynamic programming.
#   game 1: P+ versus Tmax      game 2: Tmax versus P-
# The path is split at its first maximum (time u, height m). By Lemma 2 of the paper,
#   P+ > Tmax  <=>  #{k > u : S_k > 0}  >  #{k <= u : S_k <= 0},
#   Tmax > P-  <=>  #{k <= u : S_k >= 0} >  #{k > u : S_k < 0},
# and the two segments are independent given (u, m).
# Arithmetic is double precision; every quantity is a sum of products of nonnegative numbers.
# Usage: julia -t auto exact_dp.jl NMAX [out.csv]
using Printf
const NMAX = parse(Int, ARGS[1])
# pre[u+1, j+1]: prob that walk first hits m at time u with j = #{1<=k<=u : cond(S_k)}
function pre_dp(m, cond)   # cond(s)::Bool
    N = NMAX; off = N + 1            # positions -N..m-1
    cur = zeros(m + N, N + 1); nxt = similar(cur)
    out = zeros(N + 1, N + 1)
    cur[0 + off, 1] = 1.0
    for u in 1:N
        fill!(nxt, 0.0)
        lo = max(-u + 1, -N) ; 
        for s in max(-(u-1), -N):min(m-1, u-1), j in 0:(u-1)
            p = cur[s + off, j + 1]; p == 0.0 && continue
            for d in (-1, 1)
                t = s + d
                if t == m
                    out[u + 1, j + 1 + (cond(t) ? 1 : 0)] += p/2
                elseif t >= -N
                    nxt[t + off, j + 1 + (cond(t) ? 1 : 0)] += p/2
                end
            end
        end
        cur, nxt = nxt, cur
    end
    out
end
# post[L+1, i+1]: prob that walk of length L stays <= 0 with i = #{1<=k<=L : cond(m + S_k)}
function post_dp(m, cond)
    N = NMAX
    cur = zeros(N + 1, N + 1); nxt = similar(cur)   # depth d = 0..N
    out = zeros(N + 1, N + 1)
    cur[1, 1] = 1.0; out[1, 1] = 1.0
    for L in 1:N
        fill!(nxt, 0.0)
        for d in 0:(L-1), i in 0:(L-1)
            p = cur[d + 1, i + 1]; p == 0.0 && continue
            for e in (-1, 1)
                t = d + e; t < 0 && continue
                nxt[t + 1, i + 1 + (cond(m - t) ? 1 : 0)] += p/2
            end
        end
        cur, nxt = nxt, cur
        for i in 0:L; out[L + 1, i + 1] = sum(@view cur[:, i + 1]); end
    end
    out
end
function main()
    N = NMAX
    res = zeros(N, 4)   # per n: win1, lose1, win2, lose2
    lk = ReentrantLock()
    Threads.@threads for m in 1:N
        local r = zeros(N, 4)
        # game 1: P+ > Tmax  <=>  #{k>u: S_k>0} > #{k<=u: S_k<=0}
        # game 2: Tmax > P-  <=>  #{k<=u: S_k>=0} > #{k>u: S_k<0}
        for (g, cpre, cpost) in ((1, s->s<=0, s->s>0), (2, s->s>=0, s->s<0))
            pre = pre_dp(m, cpre); post = post_dp(m, cpost)
            for u in m:N, L in 0:(N-u)
                n = u + L; w = 0.0; l = 0.0
                # cumulative of post[L]: 
                cum = 0.0; tot = sum(@view post[L+1, 1:L+1])
                # iterate j ascending, maintain P(post < j), P(post > j)
                below = 0.0
                for j in 0:u
                    pj = pre[u+1, j+1]
                    eq = j <= L ? post[L+1, j+1] : 0.0
                    above = tot - below - eq
                    if pj != 0.0
                        if g == 1; w += pj*above; l += pj*below      # post count > pre count => win
                        else;      w += pj*below; l += pj*above; end # pre count > post count => win
                    end
                    below += eq
                end
                r[n, 2g-1] += w; r[n, 2g] += l
            end
        end
        lock(lk) do; res .+= r; end
    end
    # m = 0 (walk never positive): Tmax = 0 = P+ (tie in game 1), Tmax = 0 < P- (loss in game 2)
    for n in 1:N; res[n,4] += Float64(binomial(big(n), n ÷ 2) / big(2)^n); end
    if length(ARGS) >= 2
        open(ARGS[2], "w") do io
            println(io, "n,alice_beats_bob,bob_beats_alice,bob_beats_carol,carol_beats_bob")
            for n in 1:N; @printf(io, "%d,%.12f,%.12f,%.12f,%.12f\n", n, res[n,1], res[n,2], res[n,3], res[n,4]); end
        end
    end
    for n in (3,4,5,6,8,10,12,16,20,24,32,50,64,100,128,200,256,300,400)
        n > N && break
        w1,l1,w2,l2 = res[n,:]
        @printf("n=%4d  P+>Tmax %.6f  P+<Tmax %.6f  share %.5f | Tmax>P- %.6f  Tmax<P- %.6f  share %.5f\n", n,w1,l1,w1/(w1+l1),w2,l2,w2/(w2+l2))
    end
    ok = all(res[n,1] > res[n,2] && res[n,3] > res[n,4] for n in 3:N)
    println("cycle inequalities strict for all 3 <= n <= $N : ", ok)
    println("min margins: ", minimum(res[3:N,1] .- res[3:N,2]), "  ", minimum(res[3:N,3] .- res[3:N,4]))
end
main()
