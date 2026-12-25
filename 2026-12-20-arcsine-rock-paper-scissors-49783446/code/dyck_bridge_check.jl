# Numbers quoted in the section "Third round" of notes/conjecture-5-attempt.tex.
#
#  (1) D_n(1) from the Dyck form:  D_{2m+1}(1) = Σ_d Σ_k sgn(α_k − β_k), where d runs over the
#      Dyck paths of length 2m, α_k = #{j < k : d_j ≤ d_k} and β_k = #{j > k : d_j ≥ d_k};
#      compared with the direct enumeration of paths for n ≤ 19.  For each m: how many Dyck
#      paths have a negative net count, the smallest net count, and how many have a negative
#      count together with their mirror image.
#  (2) D_n(0) for even n ≤ 20, and the net count of the class of bridges of length 8 whose
#      excursions are, up to sign and order, two of length 2 and one of height 2 and length 4.
#  (3) The heuristic "arcsine against uniform": h(r) = √r (2 g(r) − 1) − (1 − 1/r) with
#      g(r) = E min(1, r·A), A arcsine distributed.
#
# Usage: julia dyck_bridge_check.jl [mmax]     (default 12)

function dyck(m)
    out = Vector{Vector{Int}}()
    function rec(h, ups, downs)
        if ups == m && downs == m; push!(out, copy(h)); return; end
        if ups < m; push!(h, h[end] + 1); rec(h, ups + 1, downs); pop!(h); end
        if downs < ups; push!(h, h[end] - 1); rec(h, ups, downs + 1); pop!(h); end
    end
    rec([0], 0, 0); out
end
function net(d)
    N = length(d); s = 0
    for k in 1:N
        α = count(j -> d[j] <= d[k], 1:k-1); β = count(j -> d[j] >= d[k], k+1:N)
        s += sign(α - β)
    end
    s
end
function PT(code, n)
    s = 0; m = 0; t = 0; p = 0
    for k in 1:n; s += ((code >> (k - 1)) & 1) == 1 ? 1 : -1; s > 0 && (p += 1); if s > m; m = s; t = k; end; end
    p, t, s
end
function D(n, s0)       # direct enumeration
    tot = 0
    for code in 0:(2^n - 1); p, t, s = PT(code, n); s == s0 && (tot += sign(p - t)); end
    tot
end
word(d) = join(d[i+1] > d[i] ? '+' : '-' for i in 1:length(d)-1)

mmax = length(ARGS) >= 1 ? parse(Int, ARGS[1]) : 12
println("(1) n = 2m+1:  D_n(1) by the Dyck form | by enumeration | Dyck paths | with negative net | smallest net | negative with mirror image")
for m in 1:mmax
    Ds = dyck(m); nets = Dict(d => net(d) for d in Ds)
    tot = sum(values(nets)); neg = [d for d in Ds if nets[d] < 0]
    pairneg = count(d -> nets[d] + nets[reverse(d)] < 0, Ds)
    direct = 2m + 1 <= 19 ? string(D(2m + 1, 1)) : "-"
    println("    n = $(2m+1):  $tot | $direct | $(length(Ds)) | $(length(neg)) | $(minimum(values(nets))) | $pairneg")
    m == 5 && println("        the negative Dyck path for n = 11: increments ", word(neg[1]), ", net ", nets[neg[1]])
end

println("(2) D_n(0) for n = 2, 4, …, 20: ", join((D(n, 0) for n in 2:2:20), ", "))
let n = 8, tot = 0, cnt = 0
    for code in 0:(2^n - 1)
        p, t, s = PT(code, n); s == 0 || continue
        ex = Vector{Int}[]; cur = Int[]; h = 0
        for k in 1:n; h += ((code >> (k - 1)) & 1) == 1 ? 1 : -1; push!(cur, abs(h)); if h == 0; push!(ex, cur); cur = Int[]; end; end
        sort(ex) == [[1, 0], [1, 0], [1, 2, 1, 0]] || continue
        tot += sign(p - t); cnt += 1
    end
    println("    bridges of length 8 with excursions {2, 2, 4 of height 2} up to sign and order: $cnt paths, net $tot")
end

g(r; N = 2_000_000) = sum(min(1.0, r * sin((i - 0.5) / N * π / 2)^2) for i in 1:N) / N
h(r) = sqrt(r) * (2g(r) - 1) - (1 - 1 / r)
println("(3) h(r) = √r (2 g(r) − 1) − (1 − 1/r):")
for r in (1.0, 1.1, 1.25, 1.5, 1.75, 1.9, 2.0, 3.0); println("    r = $r   g = $(round(g(r), digits = 4))   h = $(round(h(r), digits = 4))"); end
let lo = 1.5, hi = 2.0
    for _ in 1:30; mid = (lo + hi) / 2; h(mid) < 0 ? (lo = mid) : (hi = mid); end
    println("    h changes sign at r ≈ ", round(lo, digits = 3))
end
