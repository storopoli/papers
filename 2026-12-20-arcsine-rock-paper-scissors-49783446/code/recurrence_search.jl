# Is there a generating-function proof of Conjecture 5?  (notes/conjecture-5-attempt.tex)
#
# If the number of paths on which Alice beats Bob satisfied a linear recurrence with polynomial
# coefficients, positivity of the net count could be attacked through that recurrence.  This
# script looks for one in the exact counts of data/refined_dp.csv (n <= 120), for the whole
# sequence and for odd and even n separately, by computing ranks modulo the prime 2^61 - 1.
# A rank deficiency modulo a prime is necessary for a recurrence over the rationals, so
# "no recurrence" below is rigorous for the stated sizes.  The central binomial coefficients
# are run through the same code as a control.
# Usage: julia recurrence_search.jl ../data/refined_dp.csv
const p = UInt64(2)^61 - 1
mulm(a::UInt64, b::UInt64) = UInt64((UInt128(a) * b) % p)
function powm(a::UInt64, e::Int); r = UInt64(1); while e > 0; isodd(e) && (r = mulm(r, a)); a = mulm(a, a); e >>= 1; end; r; end
invm(a) = powm(a, Int(p - 2))
function rankmod!(M)
    m, n = size(M); r = 0
    for c in 1:n
        piv = 0
        for i in (r+1):m; if M[i, c] != 0; piv = i; break; end; end
        piv == 0 && continue
        r += 1
        for k in 1:n; M[r, k], M[piv, k] = M[piv, k], M[r, k]; end
        iv = invm(M[r, c])
        for k in c:n; M[r, k] = mulm(M[r, k], iv); end
        for i in (r+1):m
            f = M[i, c]; f == 0 && continue
            for k in c:n; M[i, k] = (M[i, k] + p - mulm(f, M[r, k])) % p; end
        end
        r == m && break
    end
    r
end
rows = [parse.(BigInt, split(l, ",")[1:5]) for l in readlines(ARGS[1])[2:end]]
seqs = ["wins A>B" => [r[2] for r in rows], "net A−B" => [r[2]-r[3] for r in rows],
        "wins B>C" => [r[4] for r in rows], "net B−C" => [r[4]-r[5] for r in rows],
        "central binomial (control)" => [binomial(BigInt(n), n ÷ 2) for n in 1:length(rows)]]
for (name, a) in seqs, sub in (:all, :odd, :even)
    b = sub == :all ? a : sub == :odd ? a[1:2:end] : a[2:2:end]
    bm = [UInt64(mod(x, p)) for x in b]; N = length(b); found = ""
    for tot in 2:(N - 6), r in 1:min(15, tot - 1)
        tot % (r + 1) == 0 || continue
        d = tot ÷ (r + 1) - 1; neq = N - r; neq >= tot + 5 || continue
        M = zeros(UInt64, neq, tot)
        for n in 1:neq, j in 0:r, e in 0:d; M[n, j*(d+1)+e+1] = mulm(bm[n+j], powm(UInt64(n), e)); end
        if rankmod!(M) < tot; found = "order $r, degree $d ($tot unknowns, $neq equations)"; break; end
    end
    println(rpad(name, 28), rpad(sub, 5), ": ", found == "" ? "no recurrence of order r ≤ 15 and degree d with (r+1)(d+1) ≤ $(N-20)" : found)
end
