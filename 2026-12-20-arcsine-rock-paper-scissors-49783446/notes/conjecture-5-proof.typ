// A computer-assisted proof of Conjecture 5 of "The arcsine laws play rock-paper-scissors".
// Compile with:  typst compile conjecture-5-proof.typ
#set document(title: "A computer-assisted proof of Conjecture 5", author: "Jose Storopoli")
#set page(paper: "us-letter", margin: (x: 1.3in, top: 1.2in, bottom: 1.25in), numbering: "1")
#set text(font: "New Computer Modern", size: 11pt, lang: "en")
#set par(justify: true, leading: 0.62em, spacing: 0.62em, first-line-indent: 1.4em)
#set heading(numbering: "1.1")
#show heading: set text(size: 11.5pt)
#show heading: set block(above: 1.5em, below: 0.9em)
#set enum(indent: 0.6em)
#set list(indent: 0.6em)
#set table(stroke: none, inset: (x: 7pt, y: 3.5pt))
#show figure.where(kind: table): set figure.caption(position: top)
#show figure.caption: set text(size: 9.5pt)

#let thm-env(supp, italic: true) = (body, name: none) => figure(
  kind: "thm", supplement: supp, numbering: "1",
  block(width: 100%, above: 0.9em, below: 0.9em)[
    #set par(first-line-indent: 0em)
    *#supp #context counter(figure.where(kind: "thm")).display("1")#if name != none [ (#name)].*
    #if italic { emph(body) } else { body }
  ],
)
#show figure.where(kind: "thm"): set align(start)
#show figure.where(kind: "thm"): set block(breakable: true, above: 1.05em, below: 1.05em)
#let lemma = thm-env([Lemma])
#let proposition = thm-env([Proposition])
#let conjecture = thm-env([Conjecture])
#let theorem = thm-env([Theorem])
#let remark = thm-env([Remark], italic: false)
#let proof(body) = block(width: 100%, above: 0.8em, below: 0.9em)[
  #set par(first-line-indent: 0em)
  _Proof._ #body #h(1fr) $square$
]

#set math.equation(numbering: none)
#let eqn(body) = math.equation(block: true, numbering: "(1)", body)
#let Pp = $P_n^+$
#let Pm = $P_n^-$
#let Tp = $T_n^+$
#let PP = $bb(P)$
#let ch = $cosh$
#let sh = $sinh$
#let dif = $upright(d)$
#let ii = $upright(i)$
#let beats = $succ$

#align(center)[
  #text(size: 15pt, weight: "bold")[A computer-assisted proof of Conjecture 5]
  #v(0.4em)
  companion to _The arcsine laws play rock–paper–scissors_ · December 2026
]
#v(0.8em)

#block(inset: (x: 1.6em))[
  #set par(first-line-indent: 0em)
  #set text(size: 10pt)
  *Status.* This note proves the cycle $P^+ beats T^+ beats P^- beats T^- beats P^+$ for the simple
  random walk and every $n >= 3$. The proof is computer-assisted. For $3 <= n <= 500$ it is an
  exact integer computation. For $n >= 500$ it bounds the distance between the finite-$n$
  probabilities and their Brownian limits by a contour integral, which is estimated with
  rigorous disc arithmetic in double precision. The proof has not been checked in Lean and has not been refereed.
  @sec:trust lists what a reader has to trust.
]

= Statement and plan

Notation is that of the paper: $S_k$ is the simple random walk, $Pp$ and $Pm$ count the
$1 <= k <= n$ with $S_k > 0$ and $S_k < 0$, and $Tp$ is the first time the maximum is attained.
Put
$ Q_n^A = PP(Pp < Tp) + 1/2 PP(Pp = Tp), quad quad Q_n^B = PP(Tp < Pm) + 1/2 PP(Tp = Pm) . $
By the symmetry lemma of the paper, the conjecture at $n$ says $Q_n^A < 1/2$ and $Q_n^B < 1/2$.
The margins of the two games are $1 - 2 Q_n^A$ and $1 - 2 Q_n^B$. By the corollary to the limit
theorem $Q_n^A -> c_A = 1 - p_1$ and $Q_n^B -> c_B = 1 - p_2$, and the certified bounds of the
paper give $c_A <= 0.442606$ and $c_B <= 0.453544$.

#theorem[
  For the simple random walk both margins are at least $1/16$ for $3 <= n <= 500$, and
  $ |Q_n^A - c_A| <= 0.0470, quad quad |Q_n^B - c_B| <= 0.0316 quad quad (n >= 500) . $
  Hence $Q_n^A <= 0.4897$ and $Q_n^B <= 0.4852$ for $n >= 500$, and
  $P^+ beats T^+ beats P^- beats T^- beats P^+$ for every $n >= 3$.
] <thm:main>

The first statement is an exact count (`exact_counts.jl`, `data/exact_counts_500.csv`): the
Peak lemma turns each game into a comparison of one count before the maximum with one count
after it, and a dynamic programme over the height of the maximum adds up integers of at most $500$
bits. The counts agree with the independent programme of the paper for $n <= 300$.

For the second statement we find an exact formula for the generating function
$Q(z) = sum_n Q_n z^n$ (@sec:gf), continue it across the unit circle (@sec:cont), and move the
circle in $Q_n - c = 1/(2 pi ii) integral.cont (Q(z) - c/(1 - z)) z^(-n-1) dif z$ to a contour $Gamma$ on which
$|z| >= 1$ and $|z| = 1$ only at $plus.minus 1$, $plus.minus ii$. There we take absolute values.
The resulting bound decreases in $n$, so one evaluation at $n = 500$ covers all $n >= 500$.

= The generating functions <sec:gf>

Fix $0 < z < 1$ and define $lambda > 0$, $ell in (0, 1)$ by
$ 1/z = ch lambda, quad quad ell = tanh lambda/2, quad quad z = (1 - ell^2)/(1 + ell^2) . $
For $V > 0$ put $t = ell V$ and
#eqn($ w = sqrt((2 ell^2 + t^2 (1 + ell^4)) / (1 + ell^4 + 2 ell^2 t^2)), quad
  p = (1 - w)/(1 + w), quad kappa = ell/w, \ D_m = 1 + p^(2m+1) + kappa (1 - p^(2m+1)), quad
  Delta(X) = ch^2 X + V^2 sh^2 X, \ X_m = lambda (m - 1/2), quad Y_m = lambda (m + 3/2), quad
  E = ((1 + V^2)(1 + ell^2)) / ((1 - ell^2)(1 - t^2)) . $) <eq:notation>

#proposition[
  For $0 < z < 1$,
  $ Q^A (z) = (1 + ell^2)/(2 ell (1 + ell)) + sum_(m >= 1) Q_m^A, quad quad
    Q^B (z) = (1 + ell^2)/(ell (1 + ell)) - 1/2 + sum_(m >= 1) Q_m^B, $
  $ Q_m^A = (2 z)/pi integral_0^oo V^2/(1 + V^2) dot (sh lambda m)/(Delta(X_m)) dot (1 + ell^2 t^2)/(1 + t^2)^2
      dot (1 + w^2)/(w (1 + w)) dot (1 - p^(2m) + kappa (1 + p^(2m)) + 2 kappa E p^m)/D_m thin dif V, $
  $ Q_m^B = 2/pi integral_0^oo (1 + ell^2 t^2)/((1 + V^2)(1 - t^4)) dot (2 (1 + ell) p^m)/((1 + w) D_m) dot
      sqrt(1 - ell^2)/(z ell) dot ((1 + V^2) (ch Y_m)/(1 - ell^2) - V^2 ch lambda/2)/(Delta(Y_m)) thin dif V . $
] <prop:gf>

#proof[
  _Splitting at the peak._ Let $m$ be the height of the maximum and $u = Tp$. The path up to
  $u$ is a first passage from $0$ to $m$, and the rest is a path of length $n - u$ from $m$ that stays $<= m$.
  In game A let $j = \#{1 <= k <= u : S_k <= 0}$ and $i = \#{k > u : S_k > 0}$; then
  $Pp - Tp = i - j$. In game B let $j = \#{1 <= k <= u : S_k >= 0}$ and
  $i = \#{k > u : S_k < 0}$; then $Tp - Pm = j - i$. For $m = 0$ game A is a tie, and game B is
  lost by Bob unless $n = 0$. The walk stays $<= 0$ for $n$ steps with generating
  function $(1 - e^(-lambda))/(1 - z) = (1 + ell^2)/(ell (1 + ell))$, which gives the terms outside the sums.

  _The kernel._ For $1 < |y| = r < 1/z$ let $K(y) = (y + 1)/(2 y (y - 1))
  = 1/2 y^(-1) + sum_(k >= 1) y^(-k-1)$. Then $1/(2 pi ii) integral.cont y^k K(y) dif y$ is $1$,
  $1/2$, $0$ for $k > 0$, $k = 0$, $k < 0$. So
  $Q_m^A = 1/(2 pi ii) integral.cont K(y) F(y) G(1/y) dif y$, where $F$ and $G$ are the generating functions of
  the two pieces, each step carrying $z/2$, with weight $y$ for each $k$ counted by $j$ and $1/y$ for each
  $k$ counted by $i$. In game B the roles of $i$ and $j$ are exchanged.

  _The two pieces._ Both are solutions of $H(s) = h(s) [delta + z/2 (H(s - 1) + H(s + 1))]$, $delta in {0, 1}$, with a
  weight $h$ that is constant on each side of the axis. With $ch rho = 1/(z y)$ and $tau = tanh rho/2$,
  solving on both sides and matching at two neighbouring sites gives, for $m >= 1$,
  $ F(y) = 1/y dot ((1 - tau) ch lambda/2)/(ch X_m + tau/ell sh X_m), quad quad
    G(x) = (ch omega)/(sh omega/2) dot (Omega sh omega m + ch omega m + E)/(Omega ch omega (m + 1/2) + sh omega (m + 1/2)), $
  where $ch omega = 1/(z x)$, $Omega = ell^(-1) tanh omega/2$ and $E = (1 - x)/(x (1 - z))$. For game B
  the first passage has transform $sh(omega/2)(1 + 1/ell) \/ [Omega ch omega (m + 1/2) + sh omega (m + 1/2)]$, and the
  second piece, with $c = 1/(1 - z)$ and $c + Delta' = y/(1 - z y)$, has transform
  $ 2 sh lambda/2 dot (c (ell sh lambda (m + 1) + tau ch lambda (m + 1)) + Delta' tau)/(ell ch Y_m + tau sh Y_m) . $

  _Collapsing the contour._ As a function of $y$, $tau^2 = (1 - z y)/(1 + z y)$, so $tau$ is analytic with
  $"Re" tau > 0$ off the cut ${y "real", |y| >= 1/z}$. There the denominators do not vanish, because
  $coth X > 0$ for real $X > 0$. The factor $G(1/y)$ is analytic for $|y| >= 1$, and so is the
  first-passage factor in game B. The integrand is $O(|y|^(-2))$ at infinity. So the circle can be moved out
  until it surrounds the cut. On the cut put $y = ch lambda \/ cos v$, $0 < v < pi$, and
  $t = tan v/2 = ell V$. On the two sides $tau = minus.plus ii t$, and the jumps are
  $ (2 ii V)/y dot (sh lambda m)/(Delta(X_m)) quad "and" quad
    -2 ii V dot 2 sh lambda/2 dot (c ch lambda/2 + Delta' ch Y_m)/(Delta(Y_m)), quad quad Delta'/c = - (1 + V^2)/((1 - ell^2) V^2) . $
  Finally $(y + 1)/(y - 1) = (1 + ell^2 t^2)/(ell^2 + t^2)$, $tanh^2 omega/2 = w^2$, $e^(-omega) = p$, and
  $E$ takes the form in @eq:notation. Collecting factors gives the two formulas. At $t = 1$ the factors $1/(1 - t^2)$ are compensated by
  $p^m$, see @eq:regular.
]

*Second chart.* The formulas keep their form under $ell -> 1/ell$, $t -> 1/t$, which maps
$z$ to $-z$, $V$ to $1/V$, $w$ to $1/w$ and $p$ to $-p$, and shifts $lambda$ by $plus.minus ii pi$.
In the new variables, again called $ell$, $t$, $V$, $w$, so that $z(ell) = (1 - ell^2)/(1 + ell^2)$,
$ Q^A (-z(ell)) = (1 + ell^2)/(2 (1 + ell)) + sum_(m >= 1) (-1)^m tilde(Q)_m^A, quad
  Q^B (-z(ell)) = (1 + ell^2)/(1 + ell) - 1/2 + sum_(m >= 1) (-1)^m tilde(Q)_m^B, $
$ tilde(Q)_m^A = (2 z(ell))/pi integral V^2/(1 + V^2) dot (sh lambda m)/(Delta(X_m)) dot (1 + ell^2 t^2)/(1 + t^2)^2 dot
    (1 + w^2)/(1 + w) dot N_m/D_m thin dif V, $
$ tilde(Q)_m^B = 4/pi dot ((1 + ell^2)(1 + ell) z(ell)^2)/sqrt(1 - ell^2) integral V^2/(1 + V^2) dot (1 + ell^2 t^2)/(1 + t^2)^2 dot
   ((1 + w^2) p^(m-1))/((1 + w)^3 D_m) dot M_m/(Delta(Y_m)) thin dif V, $
with $M_m = ell/sqrt(1 - ell^2) - (-1)^m (ell^2 + t^2)/(1 - ell^2) sh Y_m$ and $N_m = 1 + p^(2m) + kappa (1 - p^(2m)) + 2 (-1)^m (ell^2 + t^2)/(1 + ell^2) dot (1 - ell^2)/(1 + t^2) dot (1 + w^2)/(1 + w)^2 p^(m-1)$.
Here we used the identity
#eqn($ p/(1 - t^2) = ((1 - ell^2)^2 (1 + w^2))/((1 + ell^2)^2 (1 + t^2) (1 + w)^2), $) <eq:regular>
which also shows that nothing is singular at $t = 1$. That these formulas give $Q(-z(ell))$ and not only a transformed integral is shown after @lem:regular. The algebra was tested to
60 digits (`selftest.jl`).

= Continuation and the contour <sec:cont>

Let $theta = arg ell$. Let $cal(L)$ be the closed region of the $ell$-plane bounded by the segment $[0, 1]$, the arc
$|ell| = 1$, $0 <= theta <= 45 degree$, and the path $gamma$ that runs along the ray $theta = 55 degree$ from $0$ to
$0.8 e^(55 degree ii)$ and then straight to $e^(ii pi \/ 4)$. The points $0$ and $e^(ii pi\/4)$ are removed. The map
$ell |-> z(ell)$ sends the part with $theta <= 45 degree$ to the quarter of the unit disc with
$"Re" z >= 0 >= "Im" z$, and it sends $gamma$ to a curve from $1$ to $-ii$ outside the disc, since
$|z|^2 = 1 - 4 "Re" ell^2 \/ |1 + ell^2|^2$. Let $Gamma$ consist of $z(gamma)$, $-z(gamma)$ and their complex conjugates.

#lemma[
  Let $ell in cal(L)$ and let $t = ell V$ run through the ray $arg t = 17.5 degree$. Then, for all $m >= 1$,
  $"Re" w > 0$, $|p| < 1$, $D_m != 0$, $Delta(X_m) != 0$, $Delta(Y_m) != 0$ and $1 + V^2 != 0$. For
  $theta = 0$ the same holds on every ray $0 <= arg t <= 17.5 degree$.
] <lem:regular>

#proof[
  _The factor $Delta$._ On $cal(L)$ we have $0 <= arg lambda <= 70 degree$: the function $arg lambda$ is harmonic, so
  it is enough to check the boundary. It is $0$ for $theta = 0$. On the arc $lambda = "artanh"(cos theta) + ii pi\/2$, with
  argument at most $60.8 degree$. On $gamma$ it is checked by computer, as part of (iii). For $X = a + ii b$ with $arg X = arg lambda$,
  $coth X = (sh 2a - ii sin 2b)/(ch 2a - cos 2b)$. Since $|sin 2b| <= 2b$ and $sh 2a >= 2a$, its argument is at least
  $-arg X$. It is positive only if $2b > pi$, and then it is at most
  $arctan(1\/sh(pi\/tan 70 degree)) < 36 degree$. So $arg(ell coth X) in [-70 degree, 91 degree]$, while
  $Delta(X) = 0$ would require $ell coth X = plus.minus ii t$, with argument $107.5 degree$ or $-72.5 degree$. Similarly $1 + V^2 = 0$
  would require $ell^2 = -t^2$, with argument $-145 degree$ or $215 degree$.

  _The factor $D_m$, (i) $|z| < 1$._ Since $"Re" t^2 >= 0$, $|cos v| = |(1 - t^2)/(1 + t^2)| <= 1$. The quantity
  $D_m$ vanishes only if the recursion for $G$ without the constant term has a non-zero solution that vanishes at $m + 1$ and decays at
  $-oo$. This would be an eigenvector with eigenvalue $1$ of a matrix $1/2 W^(1\/2) A W^(1\/2)$, where $A$ is the
  adjacency matrix of a path and the diagonal matrix $W$ has entries $z$ and $z^2 cos v$. Its norm is at most $|z| < 1$. Also $w^2$
  is not in $(-oo, 0]$, because $w = tanh omega/2$ with $|e^(-omega)| < 1$. In general $w$ is the principal root, so $"Re" w >= 0$ and $|p| <= 1$ always.

  _(ii) $45 degree <= theta <= 55 degree$, $|ell| <= 0.18$._ Let $|t| <= 2.8$. In the formula for $w^2$ the numerator
  has argument in $[34 degree, 111 degree]$ and the denominator in $[-1 degree, 31 degree]$. So $arg w in [1 degree, 56 degree]$, which gives $|p| < 1$ and
  $|w - ell| < |w + ell|$, hence $w D_m = (w + ell) + (w - ell) p^(2m+1) != 0$. For $|t| >= 2.8$ see @lem:tail.

  _(iii) $theta >= 45 degree$, $|ell| >= 0.18$._ This region was covered by $1776$ discs in $ell$ and, for each, by discs in $t$ and $1/t$ around the whole ray. On each
  product the computer verified $"Re" w > 0$, $arg lambda < 70 degree$ and $D_m != 0$ for all $m$ (`middle.jl region`). These discs stop at distance $10^(-4)$ from $e^(ii pi\/4)$. Between $10^(-6)$ and
  $10^(-4)$ another $784$ discs were checked for $|log |t|| <= 3.6$. The remaining cases, $|log |t|| >= 3.5$ at distance at most $10^(-4)$ and all $t$ at distance at most $10^(-6)$, are part of @lem:ii.

  For $theta = 0$ everything is real except $t$, and the arguments above apply.
]

The point $ell = 1$ is $z = 0$, where $Q$ is analytic anyway. The integrals and sums converge locally uniformly in $ell$. Rotating the $V$-contour at real $z$ from $arg t = 0$ to $17.5 degree$ and then
moving $ell$ through $cal(L)$, we see that @prop:gf continues $Q$ from $(0, 1)$ to $z(cal(L))$, and by conjugation to
$overline(z(cal(L)))$ with $arg t = -17.5 degree$. The second chart continues it further. On the arc $|ell| = 1$, $-45 degree < arg ell < 0$, the point $ell' = 1\/ell = overline(ell)$ lies in $cal(L)$, the ray
$arg t = -17.5 degree$ becomes the ray $arg t' = 17.5 degree$ for $t' = 1\/t$, and the substitution turns the integrals of @prop:gf into those of the second chart. These are analytic in
$ell'$ on $cal(L)$ by @lem:regular, since they have the same denominators, so they give the continuation of $Q$ across the arc $z in (0, ii)$ to $z = -z(ell')$, $ell' in cal(L)$. Together with
conjugation, $Q$ is continued analytically to the region inside $Gamma$ and up to $Gamma$, except possibly at $plus.minus 1$ and $plus.minus ii$. In the disc this is of course the power series.

#lemma[
  For $n >= 0$ and both games,
  #eqn($ |Q_n - c| <= 1/pi integral_gamma { |Q(z(ell)) - c/(1 - z(ell))| + |Q(-z(ell)) - c/(1 + z(ell))| } dot (4 |ell| thin |dif ell|)/(|1 + ell^2|^2 |z(ell)|^(n+1)) . $) <eq:J>
] <lem:contour>

#proof[
  The function $Q(z) - c/(1 - z)$ is analytic inside $Gamma$. We have to show that small arcs around
  $plus.minus 1$, $plus.minus ii$ contribute nothing in the limit; then Cauchy's theorem, the symmetry $Q(overline(z)) = overline(Q(z))$ and
  $dif z = -4 ell dif ell \/ (1 + ell^2)^2$ give the claim. Near $z = 1$ put $g(ell) = ell^2 (Q - c/(1 - z))$. For
  $theta <= 44 degree$ the approach to $1$ is non-tangential in the disc, so $g -> 0$ uniformly by Abel's theorem, as $Q_n -> c$. On
  $theta = 55 degree$, $|g| <= |ell| thin C(|ell|) -> 0$ by @sec:one. In the sector between, $|g|$ grows at most
  like a power of $1/|ell|$, because by the proof of @lem:regular every denominator is bounded below by a power of $|ell|$ and
  the terms decay like $e^(-m "Re" lambda)$. By the Phragmén–Lindelöf principle $g$ is bounded in the sector, and by
  Lindelöf's theorem $g -> 0$ uniformly there. An arc $|ell| = eta$ has length $O(eta^2)$ in $z$, so its contribution tends to $0$. The
  same argument works at $z = -1$, where $(1 + z) Q(z) -> 0$ non-tangentially, and by @sec:minus on the ray. Near
  $plus.minus ii$, $Q$ is bounded on $Gamma$ and in a sector around it by @lem:ii, and $|Q| <= 1/(1 - |z|)$ in the disc, so by the same principle $Q$ is bounded.
]

Write $ell = rho e^(ii theta)$. The path $gamma$ is split into $rho <= 0.18$, where the two terms of @eq:J need a comparison with the
limit or some cancellation, and the rest, where absolute values are enough.

= The part near $z = 1$ <sec:one>

Let $theta = 55 degree$, $rho <= 0.18$, and for $m >= 1$ let
$ nu = m + 1/2, quad epsilon = 1/nu, quad x = 2 rho nu, quad mu = lambda nu, quad F_m = lambda/2 Q_m . $
For $rho -> 0$ with $x$ fixed, $F_m$ tends to $f(mu)$, where $f = f_0$ for game A and $f = g_0$ for game B are the inner
integrals of the paper, $f_0(mu) = 2/pi integral_0^oo K_1(mu, v) R_1(mu, sqrt(2 + v^2)) dif v$ and
$g_0(mu) = 2/pi integral_0^oo K_2(mu, v) R_2 (mu, sqrt(2 + v^2)) dif v$. By the limit theorem $integral_0^oo f(mu) dif mu = c$. By
the same angle conditions as in @lem:regular this also holds along the ray through $lambda$, whose argument is between $55 degree$ and
$56.2 degree$. So $c = lambda integral_0^oo f(lambda y) dif y$, and
#eqn($ Q - c/(1 - z) = c (2/lambda^2 - 1/(1 - z)) &+ [Q_0 - 2/lambda integral_0^1 f(lambda y) dif y] \
   &+ 2/lambda sum_(m >= 1) [F_m - integral_m^(m+1) f(lambda y) dif y], $) <eq:split>
where $Q_0$ is the term outside the sum in @prop:gf. Put
$T_m = nu |F_m - integral_m^(m+1) f(lambda y) dif y|$. Since $|lambda| = 2 rho |"artanh"(ell)\/ell|$,
$rho$ times the last sum is at most $|ell\/"artanh" ell| sum_m T_m\/nu$. The bounds for $T_m$ come from four sources.

- _The integrand._ With $S = x V$ and $u = log |S|$ write $F_m = integral I(x, epsilon, S) dif u$ and
  $f(mu) = integral I_0(x, epsilon, S) dif u$; the second integrand depends on $epsilon$ only through $mu$. Then
  $I - I_0 = integral_0^epsilon partial_epsilon (I - I_0)$. The derivative is analytic and bounded down to $epsilon = 0$. It was
  enclosed on a grid of $721$ cells in $x in [0.002, 30]$, $111$ cells in $epsilon in [0, 2\/3]$ and all nodes $u in 0.1 ZZ$ with $|t| <= 3$. For
  $m <= 12$ the difference $I - I_0$ was enclosed directly at $epsilon = 1\/(m + 1/2)$.
- _The trapezoid rule._ For a function that is analytic in $|"Im" u| <= a$, the trapezoid sum with step $h$ differs from the integral by at most the
  sum of the $L^1$ norms on the two edges, divided by $e^(2 pi a \/ h) - 1$. With $a = 12 degree$ and $h = 0.1$ the factor is $1.93 dot 10^(-6)$. The norms were bounded
  on the same grid.
- _The average of $f$._ $|f(lambda nu) - integral_m^(m+1) f(lambda y) dif y| <= 1/(24 (nu - 1\/2)^2) sup |mu^2 f''(mu)|$, with the
  supremum over the segment. It was tabulated for $0.0012 <= |mu| <= 45$, and it is at most $6$ for $|mu| <= 0.0031$.
- _The range $|t| >= 2.8$_ is covered by the following lemma.

#lemma(name: [Tail])[
  Let $theta = 55 degree$, $rho <= 0.2$, $|t| = r >= 2.8$, $5.5 degree <= arg t <= 29.5 degree$ and $m >= 1$. Put
  $q = 1\/w$, $s_k = 1.084 thin r k (sh y_k)/y_k$ with $y_k = 0.542 x k$, and $d(s) = 0.992 s^2 - epsilon^2$. Then
  $|q| <= 0.362$, $|arg q| <= 55.6 degree$, $|D_m| >= 1.41 |q|$, and the integrands with respect to $u$ satisfy
  $ abs(I^A)\/epsilon &<= 0.336 dot (s_(1-epsilon) (1 + rho) + r epsilon)/d(s_(1 - epsilon)) dot (1 + rho^2 r^2)/(1 + 1.03 r^2 + r^4) (6.7 rho + 5.55), \
    abs(I^A_0)\/epsilon &<= 0.6425 dot s_1/d(s_1) (1.02 rho/r + 2.25 P), quad quad abs(I^B_0)\/epsilon <= 4.34 rho/(r epsilon) P, quad quad P = e^(-1.65 r\/epsilon), \
    abs(I^B)\/epsilon &<= 1.735 dot rho/(r epsilon) dot (1 + rho^2 r^2)/(r^4 - 1) dot (3.24 thin s_(1+epsilon)^2/(1 + ch a) + epsilon^2 (1 + r^2) ch a)/d(s_(1+epsilon)), quad quad a = "Re" Y_m . $
  The bound for $D_m$ also holds for $45 degree <= theta <= 55 degree$ and $arg t = 17.5 degree$.
] <lem:tail>

#proof[
  _The numbers $q$ and $D_m$._ We have $q^2 = (t^(-2) (1 + ell^4) + 2 ell^2)/(1 + ell^4 + 2 ell^2 t^(-2))$. The two terms in the numerator have
  moduli at most $0.1283$ and $0.08$. Their arguments, in $[-59.1 degree, -10.9 degree]$ and $110 degree$, differ by at least $120 degree$ and less than $170 degree$, so the
  modulus of the sum is at most $0.1283$. The denominator differs from $1$ by at most $0.012$. This gives the claims on $q$. Let $hat(p) = -p = (1 - q)/(1 + q)$ and $omega = |q|$. Then
  $ 1 - |hat(p)|^2 = (4 "Re" q)/(|1 + q|^2) >= (2.26 omega)/(1 + 1.13 omega + omega^2), quad
     1 - |hat(p)|^3 >= (1 - |hat(p)|^2) (1 + 1/2 |hat(p)|^2) >= 1.81 omega, $
  where the last expression divided by $omega$ is decreasing in $omega$ and was evaluated at $omega = 0.362$. As
  $D_m = 1 - hat(p)^(2m+1) + ell q (1 + hat(p)^(2m+1))$, we get $|D_m| >= |1 - hat(p)^(2m+1)| - 0.4 omega >= 1.41 omega$.

  _The integrand $I^A$._ Let $N$ be the numerator in $Q_m^A$. With $eta = |1 - hat(p)^(2m+1)| >= 1.81 omega$,
  $ frac(abs(1 - p^(2m)), abs(D_m)) <= (eta + 2 omega)/(eta - 0.4 omega) <= 2.71, quad quad frac(abs(kappa) abs(1 + p^(2m)), abs(D_m)) <= (2 rho)/1.41, \
    frac(2 abs(lambda kappa E), abs(D_m)) <= (2 dot 2.03 dot 1.16)/1.41 <= 3.4, $
  so $|lambda N\/D_m| <= 2.03 rho (2.71 + 0.29) + 3.4 <= 6.7 rho + 5.55$. Next, $"Re" lambda >= 1.084 rho$, so
  $epsilon |V sh X| >= s_k$ for $X = lambda k nu$, and $|Delta(X)| >= |1 + V^2| |sh X|^2 - 1$, that is $epsilon^2 |Delta(X)| >= d(s_k)$ because $|V|^(-2) <= 0.0052$. Also
  $|sh lambda m| <= |sh X_m| (1 + rho) + rho$, since $|1 - ell^2| >= 1$. Finally $|1 + t^2|^2 >= 1 + 1.03 r^2 + r^4$,
  $abs(1 + w^2) \/ abs(w(1 + w)) = abs(1 + q^2)\/abs(1 + q) <= 1$, $|z| <= 1.0435$ and $|V^2\/(1 + V^2)| <= 1.009$. All bounds decrease in $s$, so $|V sh X|$ may be replaced by its lower bound.

  _The integrand $I^B$._ The factor $2 (1 + ell) p^m\/((1 + w) D_m)$ is at most $2 dot 1.13\/1.41 <= 2.6$. For $arg X = phi <= 56.2 degree$ we have
  $|sh X| <= sec phi thin sh "Re" X$, and integration along the ray from $lambda\/2$ to $Y_m$ gives
  $|ch Y_m - ch lambda\/2| <= sec^2 phi thin (ch a - 1) <= 3.24 thin (sh^2 a)/(1 + ch a)$. The rest of the last bracket divided by $1 + V^2$ is at most
  $rho^2 ch a + 1.009 rho^2\/r^2$.

  _The limit integrands._ Here $kappa$ is replaced by $kappa_0 = ell\/sqrt(2 ell^2 + t^2)$, $|kappa_0| <= 1.01 rho\/r$, and $p^m$ by a number of modulus at most $P$, because
  $"Re" (2 nu "artanh"(ell) sqrt(2 + V^2)) >= 1.65 r\/epsilon$. The estimates are the same.
]

For $x <= 0.002$ the table was replaced by a separate estimate that is uniform in $x$, with $V\/(1 + V^2)$ and $V^2\/(1 + V^2)$ as explicit factors
(`zero_row.jl`). It gives $T_m <= 0.92$ for game A and $T_m <= 0.024$ for game B, apart from the curvature term. For $x > 30$ see @sec:far. The bracket with
$Q_0$ in @eq:split was enclosed directly (`m0.jl`). The largest value of $T_m$ in the tables is $0.4$, so for $rho -> 0$ we have
$rho |Q - c/(1 - z)| <= C(rho) = O(log 1\/rho)$, as was used in @lem:contour. Summation over $398$ cells in $rho in [10^(-12), 0.18]$ gives the first two
rows of @tab:sum (`sum1.jl`). For example $C^A (0.05) <= 0.38$ and $C^B (0.05) <= 0.48$.

= The part near $z = -1$ <sec:minus>

Now $theta = 55 degree$, $rho <= 0.18$ in the second chart. Put
$ H_m = (2 z)/pi integral_0^oo V^2/(1 + V^2) dot (sh lambda m)/(Delta(X_m)) dif V = z (sh lambda m) (e^(-X_m))/(sh X_m) . $
This is the main part of $tilde(Q)_m^A$ for small $rho$. Its alternating sum is not absolutely small, but
$ sum_(m >= 1) (-1)^m H_m = z [ -(1 + ell)/2 + sh lambda/2 sum_(m >= 1) (-1)^m (2 e^(-3 X_m))/(1 - e^(-2 X_m)) ] . $
With $psi(X) = 2 e^(-3 X)\/(1 - e^(-2X))$ the last sum is at most the total variation of $psi$ along the ray from $X_1 = lambda\/2$, hence
at most $sup |X^2 psi'(X)| \/ |X_1|$, and the supremum is at most $1.06$. For the remainder $tilde(Q)_m^A - H_m$, whose integrand is that of $H_m$ times
$(1 + ell^2 t^2)/(1 + t^2)^2 dot (1 + w^2)/(1 + w) dot N_m\/D_m - 1$, and for $tilde(Q)_m^B$ absolute values suffice. For $|t| >= 3$ and
$arg t = 17.5 degree$ the argument of @lem:tail gives for the two integrands $A_m$, $B_m$ with respect to $u$, with $g = (1 + rho^2 r^2)/(1 + 1.638 r^2 + r^4)$,
$ |A_m| <= 0.662 epsilon (s_(1-epsilon) (1 + rho) + r epsilon)/d(s_(1-epsilon)) (1 + 4.69 g |w|^2), quad quad
  |B_m| <= 1.81 g epsilon ((r^2 + 0.04) s_(1+epsilon) + r epsilon)/d(s_(1+epsilon)), $
since $|N_m| <= 4.2$, $|D_m| >= 1.41\/|w|$, $|(1 + w^2)/(1 + w)| <= |w|$ and $|(ell^2 + t^2)/(1 + t^2)| <= 1$. Here
$|w|^2 <= (r^2 (1 + rho^4) + 2 rho^2)\/|1 + ell^4 + 2 ell^2 t^2|$, and the denominator is at least $max(0.5735, 2 rho^2 r^2 - 1) - 1.1 rho^4$. The result for
$10^(-12) <= rho <= 0.18$ is in @tab:sum (`nearm1.jl`). The program's bound for the sum of absolute values is about $0.1\/rho$ for small $rho$. The true size is
of order $log 1\/rho$, but this is enough, because the integrand in @eq:J has a factor $rho$.

= The middle part <sec:middle>

For $rho >= 0.18$ on $gamma$ we bound every term of both charts by the integral of its absolute value over discs in $ell$ and in $t$ or $1/t$
(`middle.jl path`). All $m$ beyond a cut-off $M$ are treated together: $p^m$, $e^(-X_m)$ and so on are replaced by discs around $0$ that contain them for every
$m > M$, and the terms are at most a common constant times $e^(-(m - 1) "Re" lambda)$. The path was followed up to distance $10^(-6)$ from $e^(ii pi \/ 4)$. The weight $|z|^(-501)$ makes everything negligible except near the two ends.

#lemma[
  Let $ell = e^(ii pi\/4) (1 - delta e^(ii phi))$ with $-35 degree <= phi <= 2 degree$. If $0 <= delta <= 1.1 dot 10^(-4)$ and $|log |t|| >= 3.5$, then
  $"Re" w > 0$ and $D_m != 0$ for all $m >= 1$. If $0 <= delta <= 10^(-6)$, this holds for all $t$ on the ray, and for each of the four families $Q_m^A$, $Q_m^B$, $tilde(Q)_m^A$, $tilde(Q)_m^B$ the integrals of the
  absolute values, summed over $m$, are at most $60$.
] <lem:ii>

#proof[
  For $delta <= 10^(-6)$ and $|log |t|| <= 3.5$ the computer verifies $D_m != 0$ and finds at most $0.72$ for the sums (`middle.jl path`). Let $|t| <= 0.031$ and $delta <= 1.1 dot 10^(-4)$ and $q = 1\/w$. Then
  $q^2 = (1 + ell^4 + 2 ell^2 t^2)/(2 ell^2 + t^2 (1 + ell^4))$, and $1 + ell^4 approx 4 delta e^(ii phi)$. So $q^2$ is close to a sum of two numbers with arguments in
  $[-126 degree, -87 degree]$ and $35 degree$ and moduli $2 delta$ and $|t|^2$. Hence $|q|^2 >= 0.3 |t|^2$, $|q| <= 0.04$, $arg q in [-63 degree, 18 degree]$ and $"Re" q >= 0.45 |q|$. As in @lem:tail,
  $1 - |hat(p)|^3 >= 2.5 |q|$ and $|D_m| >= (2.5 - 2.01) |q| >= 0.4 |q|$. The numerators are bounded: $|N| <= 5$, $|1 + q^2| <= 1.01$, and $|Delta(X)|^(-1) <= 3.1 dot 4 e^(-2 "Re" X)$ since
  $"Re" lambda >= 0.88$. This gives for the integrand of $tilde(Q)_m^A$, the largest of the four, at most $300 |V|^2\/|q|^2 dot e^(-0.88 (m - 1)) <= 1000 thin e^(-0.88(m-1))$, and an integral over $|V| <= 0.031$ of
  at most $31 e^(-0.88 (m - 1))$. For $1\/|t| <= 0.031$ the roles are exchanged: $|w| <= 0.04$, $"Re" w >= 0.45 |w|$, $|kappa (1 - p^(2m+1))| >= 2.5$ and so $|D_m| >= 0.4$; the integrand of $Q_m^A$ with respect to $1\/V$ is
  the largest and has the same bound. Summation over $m$ gives less than $60$.
]

With the terms outside the sums and $c\/(1 minus.plus z)$, which are below $3$, the two last pieces contribute at most $2 dot 63\/pi dot 2.01 dot 10^(-6) <= 1.3 dot 10^(-4)$ to @eq:J.

= Large $m$ and very small $rho$ <sec:far>

_Terms with $x > 30$, $rho >= 10^(-12)$._ The method for $m > M$ of @sec:middle applies on $theta = 55 degree$ with $M approx 15\/rho$. It gives
$|Q_m| <= C\/rho dot e^(-(m - 1) "Re" lambda)$ with $C <= 1$ for all four families, uniformly on $599$ cells in $rho$. The sum over $m > M$ carries a factor $e^(-17)$, and
the contribution to @eq:J, together with that of $integral_30^oo |f|$, is at most $1.2 dot 10^(-5)$ (`middle.jl far`).

_The range $rho <= 10^(-12)$._ Near $z = 1$ the terms with $x <= 30$ are covered by the tables, which include $epsilon = 0$; as $T_m <= 2$, they contribute less than $10^(-9)$. For the rest we use crude estimates.

#lemma[
  Let $theta = 55 degree$ and $rho <= 10^(-12)$. Then $|F_m - f(mu)| <= 10^4 rho^(1\/2) e^(-x\/4)$ for both games if $x >= 30$. For all $m >= 1$
  the integrals of the absolute values of the integrands of $tilde(Q)_m^A$ and $tilde(Q)_m^B$ are at most $10^6 e^(-x\/4)$.
] <lem:tiny>

#proof[
  Let $arg X = arg lambda$, so $arg coth X in [-56.2 degree, 14 degree]$, while $plus.minus ii V$ have arguments $52.5 degree$ and $-127.5 degree$. The angles between these directions are at least $38 degree$, so
  $|Delta(X)| >= 0.58 max(|ch X|^2, |V sh X|^2)$, and with $L = lambda m$
  $ integral frac(abs(V sh L), abs(Delta(X_m))) thin frac(dif abs(V), abs(V)) <= 2/0.58 dot frac(abs(sh L), abs(ch X_m sh X_m)) <= 30 thin e^(-"Re" X_m \/ 2) . $
  The same holds for the factors in game B, where $|ch Y_m - ch lambda\/2| <= 3.3 (ch "Re" Y_m - 1)$. For $|t| <= 2.8$ all other factors are bounded: $|1 + t^2| >= 1$, $|w| <= 2.9$,
  $|kappa| <= 0.72$, and $|D_m| >= 0.23$, because $|arg kappa| <= 38 degree$ gives $|D_m| >= 0.78 |1 + p^(2m+1)|$ and $|1 + p^(2m+1)| >= 0.3$: with $omega = 2 "artanh" w$, either the real part of
  $e^(-(2m+1) omega)$ is non-negative, or $(2 m + 1) "Im" omega >= pi\/2$ and then $(2m + 1) "Re" omega >= 0.36$, as $arg omega <= 77 degree$. For $|t| >= 2.8$ use @lem:tail and its analogue in @sec:minus. The product of these
  bounds is below $10^6$. This proves the second claim.

  For the first claim split at $|V| = rho^(-1\/2)$. For larger $|V|$ both integrands are at most $10^3 e^(-x\/3) \/ |V|$ with respect to $u$, by the bounds just given and @lem:tail. For smaller $|V|$ we have
  $|t| <= rho^(1\/2)$, $|w| <= 2 rho^(1\/2)$, and each algebraic factor of $I$ is the corresponding factor of $I_0$ times $1 + O(rho^(1\/2))$ with a constant at most $10$.
  The exponentials change by factors $e^(O(rho))$, except $p^m$ and its powers, whose exponent $2 nu "artanh"(w)$ changes by a relative amount of $O(rho)$; these terms are at most $e^(-0.7 x (1 + |V|))$ in modulus, which absorbs the change. The
  denominators $|D_m|$ and $|Delta| e^(-2 "Re" X)$ are bounded below as before. So $|I - I_0| <= 10^3 rho^(1\/2) e^(-x\/3) min(|V|, |V|^(-1))$.
]

For $rho <= 10^(-12)$ the first claim contributes at most $4/pi integral_0^(10^(-12)) sum_(m > 15\/rho) 10^4 rho^(1\/2) e^(-rho nu\/2) dif rho <= 3 dot 10^(-5)$ to @eq:J, and the second at most
$4/pi dot 10^(-12) dot 2.1 dot 10^6 <= 3 dot 10^(-6)$. The difference between $f(mu)$ and the average of $f$ in @eq:split is at most $1/(24 (nu - 1\/2)^2) sup |mu^2 f''|$ with
$sup |mu^2 f''| <= 1$ for $|mu| >= 29$; summed over $m > 15\/rho$ this is below $rho$ and contributes nothing visible. We allow $10^(-4)$ for all three.

= The result <sec:trust>

#figure(
  table(
    columns: 4, align: (left, right, right, left),
    table.hline(),
    [Part of @eq:J, $n = 500$], [game A], [game B], [script],
    table.hline(stroke: 0.5pt),
    [near $z = 1$, comparison with the limit], [0.02476], [0.02879], [`sum1.jl`],
    [near $z = 1$, first term of @eq:split], [0.00074], [0.00076], [`sum1.jl`],
    [near $z = -1$], [0.01900], [0.00145], [`nearm1.jl`],
    [middle, up to $10^(-6)$ from $plus.minus ii$], [0.00224], [0.00036], [`middle.jl path`],
    [$x > 30$], [0.00002], [0.00001], [`middle.jl far`],
    [estimates by hand], [0.00023], [0.00023], [@sec:middle, @sec:far],
    table.hline(stroke: 0.5pt),
    [total], [*0.04698*], [*0.03158*], [`total.jl`],
    [allowed: $1/2 - c$], [0.05739], [0.04645], [],
    table.hline(),
  ),
  caption: [Upper bounds for the parts of @eq:J. All entries are rounded up.],
) <tab:sum>

The totals in @tab:sum are below $1/2 - c_A >= 0.05739$ and $1/2 - c_B >= 0.04645$, which proves @thm:main. #h(1fr) $square$

*What has to be trusted.*
+ _The arithmetic._ The bounds use complex discs with double-precision centres and radii (`disks.jl`). Every operation adds a bound for its rounding error. For $+$, $-$, $times$, $div$ and the
  square root this uses only the IEEE standard. For `exp`, `log`, `sin`, `cos`, `sinh`, `cosh` and `atan` of real doubles it assumes a relative error below $2^(-49)$, about eight units in the
  last place. The Julia library aims at about one unit, so there is a margin, but this is an assumption.
+ _The code._ It was tested, not verified. `selftest.jl` compares the disc operations, all integrands, the $epsilon$-derivatives, the tables of $T_m$ and the estimates by hand with 60-digit
  arithmetic at random points, without a failure. `endtoend.jl` evaluates the contour integral itself in floating point and recovers the exact $Q_n$ for $n = 3, 10, 40, 100, 300, 500$ to within $1.3 dot 10^(-4)$, the size of the part $rho < 5 dot 10^(-4)$
  that it leaves out.
+ _The constants $c_A$, $c_B$._ Their bounds are those of the appendix of the paper, which are computed in double precision with a safety factor. The totals leave room for an error of $0.01$ in them.
+ _The exact counts_ for $n <= 500$, by an integer programme.

Nothing in this note is formalised in Lean. The proof needs Lindelöf's theorem, contour integrals and about $45$ minutes of processor time in compiled floating-point code, which is out of reach of kernel evaluation in the present form. To rerun
everything use `code/effective_rate/run_all.sh`; the output of the last run is in `data/effective_rate.txt`.

