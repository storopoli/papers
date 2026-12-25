# Exhaustive checks behind notes/conjecture-5-attempt.tex, for all 2^n paths.
# For each n it reports whether
#   (a) R_AB(v) >= 0 for every level v           (refined conjecture, Alice against Bob),
#   (b) the same within every class S_n = s      (and for which s the class total D_n(s) is > 0),
#   (c) the joint law of (P+, Tmax) given S_n = s is symmetric whenever 3s > n,
#   (d) R_BC(v) >= 0 for every level v           (refined conjecture, Bob against Carol),
#   (e) Bob's net count against Carol is >= 0 given the time of the first return to 0.
# Here R(v) = #{Y = v < X} - #{X = v < Y} for a game in which X should beat Y.
# Usage: julia refined_enumerate.jl [NMAX]
function check(n)
    JA = zeros(Int, n + 1, n + 1, n + 1)   # [number of heads, P+, Tmax]
    JB = zeros(Int, n + 1, n + 1)          # [Tmax, P-]
    F = zeros(Int, n + 1)                  # Bob-Carol net count by first return time (0: none)
    for bits in 0:(2^n - 1)
        s = 0; M = 0; T = 0; pp = 0; pn = 0; f = 0
        for k in 1:n
            s += ((bits >> (k - 1)) & 1) == 1 ? 1 : -1
            if s > M; M = s; T = k; end
            pp += s > 0; pn += s < 0
            if s == 0 && f == 0; f = k; end
        end
        JA[(n + s) ÷ 2 + 1, pp + 1, T + 1] += 1; JB[T + 1, pn + 1] += 1; F[f + 1] += sign(T - pn)
    end
    R(m) = [sum(m[v+2:end, v+1]) - sum(m[v+1, v+2:end]) for v in 0:n]   # m[X+1, Y+1]
    cls = [JA[k+1, :, :] for k in 0:n]
    a = all(>=(0), R(sum(cls)))
    b = all(all(>=(0), R(m)) for m in cls)
    pos = [2k - n for k in 0:n if sum(R(cls[k+1])) > 0]
    c = all(cls[k+1] == cls[k+1]' for k in 0:n if 3 * (2k - n) > n)
    d = all(>=(0), R(JB))
    e = all(>=(0), F)
    println("n=$n  (a) $a  (b) $b, D_n(s)>0 for s in $(first(pos)):2:$(last(pos))", pos == collect(first(pos):2:last(pos)) ? "" : " (with gaps)",
        "  (c) $c  (d) $d  (e) $e")
end
for n in 3:(length(ARGS) >= 1 ? parse(Int, ARGS[1]) : 24); check(n); end
