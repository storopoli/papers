# Exact enumeration of all 2^n simple-random-walk paths (exact integer counts).
#   P+ = #{k : S_k > 0},  Tmax = first index of the maximum,
#   P- = #{k : S_k < 0},  Tmin = first index of the minimum.
# Prints, for each n, whether the four statistics have identical distributions and the
# numbers of paths on which each player beats the next one in the cycle.
function enumerate_paths(n)
    W = zeros(Int, 4, 4); dist = zeros(Int, 4, n + 1)
    for bits in 0:(2^n - 1)
        s = 0; M = 0; m = 0; U = 0; V = 0; pp = 0; pn = 0
        for k in 1:n
            s += ((bits >> (k - 1)) & 1) == 1 ? 1 : -1
            if s > M; M = s; U = k; end
            if s < m; m = s; V = k; end
            pp += s > 0; pn += s < 0
        end
        x = (pp, U, pn, V)
        for i in 1:4
            dist[i, x[i] + 1] += 1
            for j in 1:4; W[i, j] += x[i] > x[j]; end
        end
    end
    W, all(dist[1, :] == dist[i, :] for i in 2:4)
end
println("n,paths,same_law,A>B,B>A,B>C,C>B,C>D,D>C,D>A,A>D,A>C,C>A,B>D,D>B")
for n in 2:(length(ARGS) >= 1 ? parse(Int, ARGS[1]) : 24)
    W, same = enumerate_paths(n)
    println(join((n, 2^n, same, W[1,2], W[2,1], W[2,3], W[3,2], W[3,4], W[4,3], W[4,1], W[1,4], W[1,3], W[3,1], W[2,4], W[4,2]), ","))
end
