// Notes on Conjecture 5 of "The arcsine laws play rock-paper-scissors".
// Compile with:  typst compile --root .. conjecture-5-attempt.typ
#set document(title: "Notes on Conjecture 5", author: "Jose Storopoli")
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
#let remark = thm-env([Remark], italic: false)
#let proof(body) = block(width: 100%, above: 0.8em, below: 0.9em)[
  #set par(first-line-indent: 0em)
  _Proof._ #body #h(1fr) $square$
]

#let Pp = $P_n^+$
#let Pm = $P_n^-$
#let Tp = $T_n^+$
#let PP = $bb(P)$

#align(center)[
  #text(size: 15pt, weight: "bold")[Notes on Conjecture 5: an attempt, and what it leaves open]
  #v(0.4em)
  companion to _The arcsine laws play rock–paper–scissors_ · December 2026
]
#v(0.8em)

#block(inset: (x: 1.6em))[
  #set par(first-line-indent: 0em)
  #set text(size: 10pt)
  *Update.* A fourth round found a computer-assisted proof by the route of @sec:rate. Conjecture 5
  is now Theorem 5 of the paper, and the proof is in its Appendix B. The present notes are kept as the
  record of the first three rounds; the combinatorial questions in them are still open.

  *Status after the third round.* Conjecture 5 is *not* proved here. Neither inequality
  (A) nor (B) is proved for all $n$. These notes record the approaches that were tried, the
  statements that were proved along the way (@lem:trunc, @prop:drift, @lem:up, @prop:moderate,
  @lem:straddle, @lem:exch, @lem:reform, @lem:dyck, @prop:bridge), two sharper conjectures that the computations
  support (@conj:refined, @conj:exch), and the ideas that were tested and failed, each with
  its smallest counterexample. The main new result of the second round is @prop:moderate:
  within the paths that end at height $s >= 1$, Alice wins at least as often as she loses
  whenever $n < 5 s$, by an explicit non-negative formula. The case $n >= 5 s$, which
  contains everything that matters for large $n$, is open. The third round (@sec:third) looked
  for a partition of the paths into classes on each of which Alice does not lose, which is
  what any structured injection would give. It found two exact descriptions of the game, a
  sign pattern in the number of upcrossings, and no such partition: every natural one has a
  class with a negative count. Everything called a lemma or a
  proposition has a complete proof below. Everything else is labelled as computation or as
  conjecture.
]

= The problem

Notation is that of the paper: $S_0 = 0$, $S_k = X_1 + dots.c + X_k$ with fair $plus.minus 1$
steps, $Pp = \#{1 <= k <= n : S_k > 0}$, $Pm = \#{1 <= k <= n : S_k < 0}$, and $Tp$ is the first
time in $0..n$ at which $S$ is maximal; $M_n = S_(Tp)$. By the symmetry lemma, Conjecture 5 is
the conjunction of
$ "(A)" quad \#{Pp > Tp} > \#{Pp < Tp}, quad quad "(B)" quad \#{Tp > Pm} > \#{Tp < Pm} quad quad (n >= 3), $
where $\#{dots}$ counts paths of length $n$. Write
$ A_n = \#{Pp > Tp} - \#{Pp < Tp}, quad B_n = \#{Tp > Pm} - \#{Tp < Pm}, $
and, for the game between Alice and Bob restricted to a final height,
$ D_n (s) = \#{S_n = s, thin Pp > Tp} - \#{S_n = s, thin Pp < Tp}, quad A_n = sum_s D_n (s). $

= Approaches, in the order tried

+ *An injection from losing paths to winning paths.* Not found. The search produced the
  structural results of @sec:proved and the sharper @conj:refined, which says exactly which
  kind of injection should exist. The natural candidates fail (@sec:fail). A second round
  replaced the single injection by a family of exact sign-reversing involutions
  (@lem:up). They prove the inequality by final height for $n < 5 s$ (@prop:moderate) and
  leave a signed remainder beyond.
+ *A stronger statement that might be easier.* For Alice against Bob the inequality appears
  to hold for every multiset of real increments, summed over its orderings
  (@conj:exch). This gives an induction on $n$ for half of the cases (@lem:exch), but no
  proof. The same strengthening is false for Bob against Carol.
+ *Generating functions and a positivity argument.* No closed form was found, and there is
  evidence that none of the usual kind exists (@sec:gf).
+ *Induction or monotonicity in $n$.* The natural recursions do not close (@sec:induction).
+ *An effective rate of convergence.* Not attempted in the first three rounds. It is what
  worked in the fourth (@sec:rate).
+ *Classes, pairings and local moves (third round).* If an injection from losses to wins
  respected some structure of the path, Alice's net count would be $>= 0$ on every class of
  that structure. The natural structures were tested and all fail (@sec:third and
  @sec:fail), as do injections by local moves and a tiling of the joint table of $(Tp, Pp)$.
  What survives is a sign pattern in the number of upcrossings, and a description of the game
  on bridges that shows the mechanism but does not sum to a proof.

= What is proved <sec:proved>

== Truncation

#lemma(name: [Truncation])[
  If $S_n <= 0$, then $Pp = P_(n-1)^+$ and $Tp = T_(n-1)^+$.
] <lem:trunc>

#proof[
  The time $n$ is not counted by $Pp$. Since $S_n <= 0 = S_0 <= M_(n-1)$, the maximum of
  $S_0, dots, S_n$ equals $M_(n-1)$ and is first attained at $T_(n-1)^+ <= n - 1$.
]

So the game between Alice and Bob is decided at the last time at which the walk is positive.
Two consequences, both checked numerically for $n <= 14$:
$ D_n (s) = D_(n-1)(s - 1) + D_(n-1)(s + 1) quad (s <= 0), $
and, cutting a path that ends at a height $<= 0$ at its last positive time $nu$ (where
$S_nu = 1$; paths that are never positive are ties),
#math.equation(block: true, numbering: "(1)", $ A_n = sum_(s >= 1) D_n (s) + sum_(nu = 1)^(n-1) D_nu (1) binom(n - 1 - nu, floor((n - 1 - nu) \/ 2)), $) <eq:reduction>
because $binom(l, floor(l\/2))$ is the number of paths of length $l$ that stay $<= 0$. Hence (A)
for all $n$ would follow from $D_n (s) >= 0$ for all $n$ and all $s >= 1$, with strict
inequality somewhere. Only paths that end above the axis matter.

== Symmetry under a strong drift

#proposition(name: [Strong drift])[
  Let $n >= 1$ and let $s$ be an integer with $3 s > n$. On the set of paths with $S_n = s$
  there is an involution $iota$ with $P_n^+ compose iota = Tp$ and $T_n^+ compose iota = Pp$.
  In particular the joint law of $(Pp, Tp)$ given $S_n = s$ is symmetric, and $D_n (s) = 0$.
] <prop:drift>

#proof[
  A path with $S_n = s$ has $k$ up-steps and $d$ down-steps with $k - d = s$ and $k + d = n$,
  and $3 s > n$ means $k > 2 d$, so $s > d >= 0$. Let $lambda$ be the last time with
  $S_lambda <= 0$ and $mu$ the first time with $S_mu >= s$; then $S_lambda = 0$ and $S_mu = s$.

  _Claim: $lambda < mu$._ Otherwise $mu < lambda$, and the path climbs from $0$ to $s$ on
  $[0, mu]$, descends from $s$ to $0$ on $[mu, lambda]$ and climbs from $0$ to $s$ on
  $[lambda, n]$. This needs at least $s$ down-steps, so $d >= s = k - d$, that is $k <= 2 d$.

  Hence the path is a concatenation $beta_1 dot m dot beta_2$, where $beta_1$ (the steps up to
  $lambda$) and $beta_2$ (the steps after $mu$) are bridges, and $m$ runs from $0$ to $s$ and
  stays strictly between $0$ and $s$ in between. All times after $lambda$ are positive and all
  heights before $mu$ are below $s <= M_n$, so
  $ n - Pp = |beta_1| - P^+(beta_1), quad quad n - Tp = |beta_2| - T^+(beta_2), $
  where $P^+$ and $T^+$ of a bridge are computed for the bridge as a walk started at $0$.

  Let $phi$ be Sparre Andersen's rearrangement: it lists the steps $x_k$ with $S_k > 0$ in
  decreasing order of $k$, followed by the steps with $S_k <= 0$ in increasing order of $k$.
  It is a bijection of the set of paths of a given length, it permutes the steps, and
  $T^+ compose phi = P^+$ @feller2[Section XII.8]. Since it permutes the steps, it maps bridges
  to bridges and preserves the number of down-steps. Put
  $ iota(beta_1 dot m dot beta_2) = phi^(-1)(beta_2) dot m dot phi(beta_1). $
  The bridge $phi^(-1)(beta_2)$ has at most $d < s$ up-steps, so it stays below $s$, and the
  bridge $phi(beta_1)$, started at height $s$, has at most $d < s$ down-steps, so it stays
  positive. Therefore the decomposition of $iota(w)$ is $(phi^(-1)(beta_2), m, phi(beta_1))$,
  the map $iota$ is an involution, and
  $ n - P_n^+(iota(w)) = |beta_2| - P^+(phi^(-1)(beta_2)) = |beta_2| - T^+(beta_2) = n - T_n^+(w), $
  and in the same way $n - T_n^+(iota(w)) = |beta_1| - T^+(phi(beta_1)) = n - P_n^+(w)$.
]

The proof uses only three classical properties of $phi$: it is a bijection, it permutes the
steps, and $T^+ compose phi = P^+$. With the convention above these were also checked by
enumeration for $n <= 14$, and the conclusion of the proposition was checked directly for
$n <= 24$ (and in Lean for $n <= 12$).

The proposition is sharp: $D_n (s) >= 1$ for $3 s <= n < 5 s$ by @prop:moderate below, and in
the computed range $n <= 20$, $D_n (s) > 0$ exactly when $3 s <= n$ and the path has at least
two up-steps, and $D_n (s) = 0$ otherwise. For $s >= 1$
with $3 s <= n$ a path may reach height $s$ before its last visit to $0$. The paths with
$lambda < mu$ are _not_ balanced by themselves in that range (for $n = 5$ and $s = 1$ they
give $3$ losses and $2$ wins), because $iota$ no longer maps this set to itself.

== Moderate drift: upcrossings and a formula for $n < 5 s$ <sec:moderate>

Fix $s >= 1$ and a path with $S_n = s$. For $0 <= i <= n$ put
$ Q^((i)) = \#{1 <= t <= i : S_t <= 0}, quad quad
  R^((i)) = n - min{t >= i : S_t = max_(i <= u <= n) S_u}, $
the number of non-positive times up to $i$, and the time left after the first maximum of the
path from time $i$ on. Then $n - Pp = Q^((n))$ and $n - Tp = R^((0))$, so Alice wins when
$R^((0)) > Q^((n))$ and loses when $R^((0)) < Q^((n))$. An _upcrossing_ is a pair of times
$i < j$ with $S_i = 0$, $S_j = s$ and $0 < S_t < s$ for $i < t < j$. Distinct upcrossings are
disjoint, and there is at least one, since the path goes from $0$ to $s$. Let
$(i_1, j_1), dots, (i_c, j_c)$ be the upcrossings in increasing order and put
$ Q_k = Q^((i_k)), quad R_k = R^((j_k)), quad
  h_k (y) = "sgn"(y - Q_k) - "sgn"(y - Q_(k+1)) quad (1 <= k < c). $

#lemma(name: [Upcrossing identities])[
  Let $n >= 1$ and $s >= 1$. For every path with $S_n = s$,
  $ Q^((n)) = Q_c, quad R^((0)) = R_1, quad Q_1 < Q_2 < dots.c < Q_c, quad R_1 >= R_2 >= dots.c >= R_c, $
  so that $h_k >= 0$. Summing over the paths with $S_n = s$,
  $ sum_w sum_(k=1)^c "sgn"(R_k - Q_k) = 0, quad quad sum_w sum_(k=1)^(c-1) "sgn"(R_(k+1) - Q_k) = 0, $
  and consequently
  $ D_n (s) = sum_w sum_(k=1)^(c-1) [h_k (R_(k+1)) - h_k (R_1)]. $
] <lem:up>

#proof[
  _The pathwise statements._ After time $j_c$ the path does not return to $0$, because it
  ends at $s >= 1$ and a return to $0$ would be followed by another upcrossing. Between $i_c$
  and $j_c$ it is positive. Hence $Q^((n)) = Q_c$. Before $j_1$ the path is below
  $s <= M_n$, so the first maximum is not before $j_1$ and $R^((0)) = R_1$. The $Q_k$ increase
  strictly because the time $i_(k+1)$ is counted by $Q_(k+1)$ and not by $Q_k$, and the $R_k$ do not
  increase because the first maximum on $[j_(k+1), n]$ is not before the first maximum on
  $[j_k, n]$.

  _The first identity._ Call a path of length $l$ from $0$ to $0$ a bridge. Cutting a path at
  the two times of its $k$-th upcrossing gives a triple $(B, m, C)$, where $B$ and $C$ are
  bridges and $m$ runs from $0$ to $s$ and stays strictly between $0$ and $s$ in between.
  Conversely, the concatenation of any such triple is a path from $0$ to $s$ in which
  $(|B|, |B| + |m|)$ is an upcrossing. So pairs $(w, k)$ with $1 <= k <= c(w)$ correspond
  bijectively to triples, with no condition linking $B$, $m$ and $C$, and
  $ Q_k = |B| - P^+(B), quad quad R_k = |C| - T^+(C), $
  where $P^+$ and $T^+$ are computed for $B$ and $C$ as walks started at $0$. As in the proof
  of @prop:drift, Sparre Andersen's $phi$ maps bridges to bridges of the same length and
  $T^+ compose phi = P^+$. So $(B, m, C) |-> (phi^(-1)(C), m, phi(B))$ is an involution of the
  set of triples, and it exchanges the values of $Q_k$ and $R_k$:
  $|C| - P^+(phi^(-1)(C)) = |C| - T^+(C)$ and $|B| - T^+(phi(B)) = |B| - P^+(B)$. It
  therefore changes the sign of $"sgn"(R_k - Q_k)$, and the sum vanishes.

  _The second identity._ For $k < c$ cut the path at $i_k$ and at $j_(k+1)$. This gives a triple
  $(B, m', C)$ in which $B$ and $C$ are bridges and $m'$ is a path from $0$ to $s$ that
  begins with an upcrossing, ends with an upcrossing and has no other upcrossing. Conversely,
  let $w$ be the concatenation of such a triple. No time strictly inside an upcrossing has
  height $0$ or $s$, and the two junctions have heights $0$ and $s$, so every upcrossing of
  $w$ lies inside one of the three pieces, and the two upcrossings of $m'$ are consecutive
  upcrossings of $w$. So pairs $(w, k)$ with $k < c(w)$ correspond bijectively to such
  triples, again with no condition linking the three pieces, and $Q_k = |B| - P^+(B)$,
  $R_(k+1) = |C| - T^+(C)$. The same involution gives the second identity.

  _The formula for $D_n (s)$._ For a single path,
  $ sum_(k=1)^(c-1) [h_k (R_(k+1)) - h_k (R_1)]
    = sum_(k=1)^(c-1) "sgn"(R_(k+1) - Q_k) - sum_(k=1)^(c) "sgn"(R_k - Q_k) + "sgn"(R_1 - Q_c), $
  because the terms $"sgn"(R_1 - Q_k)$ telescope. The last term is
  $"sgn"(R^((0)) - Q^((n)))$, the outcome of the game. Summing over $w$ and using the two
  identities gives the claim.
]

#proposition(name: [Moderate drift])[
  Let $s >= 1$ and $n < 5 s$. Then every path with $S_n = s$ has at most two upcrossings, and
  $ D_n (s) = sum_(w : thin c = 2, thin Tp < j_2) [ "sgn"(R_2 - Q_1) - "sgn"(R_2 - Q_2) ] >= 0. $
  Moreover $D_n (s) >= 1$ if $3 s <= n < 5 s$ and $n - s$ is even.
] <prop:moderate>

#proof[
  An upcrossing takes at least $s$ steps, and between two upcrossings the path descends from
  $s$ to $0$, which takes at least $s$ steps. So $c$ upcrossings need $(2 c - 1) s <= n$, and
  $n < 5 s$ gives $c <= 2$. By @lem:up only paths with $c = 2$ contribute, and
  $D_n (s) = sum_(c = 2) [h_1 (R_2) - h_1 (R_1)]$.

  Let $c = 2$. If $Tp >= j_2$ then $R_1 = R_2$ and the term vanishes. Let $Tp < j_2$, and
  let $d$ be the first time after $j_1$ at which the path is at $0$; then $Tp < d <= i_2$.
  From the first maximum, of height at least $s$, the path needs at least $s$ steps to reach
  $0$, so $Tp <= d - s$, and $n - i_2 >= s$. Hence
  $ R_1 = n - Tp >= (n - i_2) + (i_2 - d) + s >= (i_2 - d) + 2 s. $
  On the other hand $Q_2 <= Q_1 + (i_2 - d + 1)$ and $Q_1 <= i_1$. The path uses at least
  $3 s$ steps after $i_1$, so $i_1 <= n - 3 s <= 2 s - 1$, and $i_1$ is even because
  $S_(i_1) = 0$, so $i_1 <= 2 s - 2$. Therefore $Q_2 <= (i_2 - d) + 2 s - 1 < R_1$, and
  $h_1 (R_1) = "sgn"(R_1 - Q_1) - "sgn"(R_1 - Q_2) = 0$. What is left is the sum in the
  statement, and each of its terms is $h_1 (R_2) >= 0$.

  For the last claim write $n = 3 s + 2 l$ and take the path that makes $s$ up-steps, $s$
  down-steps, $l$ times a down-step followed by an up-step, and $s$ up-steps. It has $c = 2$,
  $Tp = s < j_2 = n$, $Q_1 = 0$, $Q_2 = 2 l + 1$ and $R_2 = 0$, so its term is
  $"sgn"(0) - "sgn"(-2 l - 1) = 1$.
]

With @prop:drift this gives the sign of $D_n (s)$ for all $n < 5 s$: it is $0$ for
$n < 3 s$ and positive for $3 s <= n < 5 s$. The identities of @lem:up, the formula of
@prop:moderate and the bound $c <= 2$ were also checked by enumeration for $n <= 20$
(`code/upcrossing_check.jl`).

*Why the argument stops at $5 s$.* For $n >= 5 s$ the terms $-h_k (R_1)$ of @lem:up no longer
vanish: a path may reach its maximum early, come back to $0$ and stay near $0$ for long
enough that $R_1 = n - Tp$ falls in the window $[Q_k, Q_(k+1)]$. The formula of
@prop:moderate is false at $(n, s) = (5, 1)$ and at $16$ further pairs with $5 s <= n <= 20$.
After cancelling the terms with $R_(k+1) = R_1$, the formula of @lem:up reads
$D_19 (1) = 28823 - 13862$, $D_20 (2) = 25582 - 7158$ and $D_20 (4) = 2187 - 28$: the
negative part is real, and for $s = 1$ it is about half of the positive part. An injection
of the negative terms into the positive ones would prove $D_n (s) >= 0$ and hence (A); none
was found. More identities of the same kind exist: for every word $m$ and every
antisymmetric $K$, $sum_(w = B m C) K(Q^((|B|)), R^((|B| + |m|))) = 0$, the sum being over all
ways of writing a path with $S_n = s$ as a prefix, the factor $m$ and a suffix. @sec:fail
reports what a search among them gave.

== The straddling identity and a sharper conjecture

#lemma(name: [Straddling identity])[
  Let $X$ and $Y$ be integer-valued functions on a finite set with the same distribution.
  Then for every integer $v$
  $ \#{Y = v < X} - \#{X = v < Y} = \#{X < v < Y} - \#{Y < v < X}. $
] <lem:straddle>

#proof[
  Classify the points by the position of $X$ and of $Y$ relative to $v$. Equality of
  $\#{X = v}$ and $\#{Y = v}$ gives
  $\#{X = v > Y} + \#{X = v < Y} = \#{Y = v > X} + \#{Y = v < X}$, and equality of
  $\#{X < v}$ and $\#{Y < v}$ gives
  $\#{X < v = Y} + \#{X < v < Y} = \#{Y < v = X} + \#{Y < v < X}$. Adding the two identities
  gives the claim.
]

For a game in which $X$ should beat $Y$ put
$ R(v) = \#{Y = v < X} - \#{X = v < Y}, $
the surplus of wins over losses among the outcomes whose _smaller_ score is $v$. Then
$sum_v R(v) = \#{X > Y} - \#{X < Y}$. Write $R_n^"AB"$ for $(X, Y) = (Pp, Tp)$ and $R_n^"BC"$ for
$(X, Y) = (Tp, Pm)$, so that $A_n = sum_v R_n^"AB" (v)$ and $B_n = sum_v R_n^"BC" (v)$.

#conjecture(name: [Refined cycle])[
  For every $n$ and every $v$, $R_n^"AB" (v) >= 0$ and $R_n^"BC" (v) >= 0$. Moreover
  $R_n^"AB" (v) >= 0$ holds within every class of paths with a given final height $S_n$.
] <conj:refined>

By @lem:straddle and Proposition 1 of the paper, $R_n^"AB" (v) >= 0$ says that at least as many
of Alice's losses as of her wins have the two scores strictly on opposite sides of $v$: the
mean of $Pp - Tp$ is zero, Alice wins often and by little, and loses rarely and by a lot, and
this is true level by level. @conj:refined gives the weak inequalities $A_n >= 0$ and $B_n >= 0$. For the strict ones a
positive level is needed. In the computed range $R_n^"AB" (2) = binom(n - 3, floor((n-3)\/2))$
($3 <= n <= 14$) and $R_n^"BC" (1) = 1$ ($3 <= n <= 16$); neither formula is proved for all $n$.

#remark[
  The first sentence of @conj:refined is equivalent to the existence, for every $n$, of a
  bijection $f$ of the set
  of paths with $T_n^+ compose f = Pp$ (a Sparre Andersen bijection) that maps every path
  with $Pp < Tp$ to a path with $Pp > Tp$, and of the analogous bijection for $(Tp, Pm)$.
  Indeed such an $f$ maps ${Pp = v < Tp}$ into ${Tp = v < Pp}$, and conversely, if
  $\#{Pp = v < Tp} <= \#{Tp = v < Pp}$ for every $v$, a bijection from ${Pp = v}$ onto
  ${Tp = v}$ with this property can be chosen for each $v$ separately. Along the orbits of $f$
  the sequence $v_i = T_n^+(f^i (w))$ would then never descend twice in a row. The first
  identity in the proof of @lem:straddle also gives $R(v) = \#{X = v > Y} - \#{Y = v > X}$, so
  one may equally ask for a bijection $F$ with $P_n^+ compose F = Tp$ that maps losses to wins.
] <rem:bij>

*Evidence for @conj:refined.* All of it is exact integer computation.
- All $2^n$ paths for $n <= 24$: both inequalities for every $v$, and the first one within
  every class $S_n = s$ (`code/refined_enumerate.jl`, `data/refined_enumeration.txt`).
- A dynamic programme over the time and height of the first maximum, in 128-bit integers, for
  $n <= 120$: both inequalities for every $v$ (`code/refined_dp.jl`, `data/refined_dp.csv`).
  The same run gives $A_n\/2^n >= 1\/16$ and $B_n\/2^n >= 1\/16$ for $3 <= n <= 120$ in exact
  integer arithmetic. The paper's computation for Proposition 4 is in double precision.
- In Lean: both inequalities for $n <= 16$ ($n <= 8$ in the kernel), and the version by final
  height for $n <= 13$ (`ArcsineCycle/Refined.lean`).

Some values have closed forms in the computed range ($n <= 14$):
$R_n^"AB" (0) = R_n^"AB" (1) = 0$, $R_n^"AB" (2) = binom(n-3, floor((n-3)\/2))$ for $n >= 3$,
and $R_n^"AB" (3) = binom(n-5, floor((n-5)\/2) - 1)$ for $n >= 7$. These were not proved.

== An exchangeable strengthening of (A) <sec:exch>

Let $x = (x_1, dots, x_n)$ be real numbers. For a permutation $sigma$ consider the walk
$S_k = x_(sigma(1)) + dots.c + x_(sigma(k))$, with $P^+$ and $T^+$ defined as before (strict
positivity, first maximum), and put
$ N_"A" (x; v) &= \#{sigma : T^+ = v < P^+} - \#{sigma : P^+ = v < T^+}, \
  N_"A" (x) &= sum_v N_"A" (x; v) = \#{sigma : P^+ > T^+} - \#{sigma : P^+ < T^+}. $
Write $R_(n,s)^"AB" (v)$ for the surplus $R_n^"AB" (v)$ restricted to the paths with $S_n = s$.

#lemma[
  + _Coin tossing is a special case._ Let $0 < epsilon < 1\/n$ and let $x$ consist of $k$
    entries $1 - epsilon$ and $n - k$ entries $-1 - epsilon$. Then
    $N_"A" (x; v) = k! thin (n-k)! thin R_(n, 2k-n)^"AB" (v)$, and so
    $N_"A" (x) = k! thin (n-k)! thin D_n (2 k - n)$.
  + _Removal._ If $x_1 + dots.c + x_n <= 0$, then $N_"A" (x; v) = sum_(i=1)^n N_"A" (x^((i)); v)$,
    where $x^((i))$ is $x$ without its $i$-th entry.
  + _A dominant increment._ If $x_i > sum_(j != i) |x_j|$ for some $i$, then the joint law of
    $(P^+, T^+)$ over the $n!$ orderings is symmetric, and $N_"A" (x; v) = 0$ for every $v$.
] <lem:exch>

#proof[
  (1) The partial sums of an ordering of $x$ are $S_t - t epsilon$, where $S$ is a
  $plus.minus 1$ path with $k$ up-steps. Since $t epsilon < 1$, $S_t - t epsilon > 0$ exactly
  when $S_t > 0$, and for $u < t$, $S_u - u epsilon > S_t - t epsilon$ exactly when
  $S_u >= S_t$. So the shifted walk has the same $P^+$ as $S$, and its unique maximum is at
  the first maximum of $S$. Each path arises from $k! thin (n-k)!$ orderings.

  (2) This is @lem:trunc: the last partial sum is $<= 0$, so it is not counted by $P^+$ and
  is not a new maximum. Group the orderings by their last entry.

  (3) Write an ordering as $alpha$, then $x_i$, then $gamma$. Every partial sum from the
  position of $x_i$ on is positive and larger than every earlier one, so
  $n - P^+ = |alpha| - P^+(alpha)$ and $n - T^+ = |gamma| - T^+(gamma)$. Sparre Andersen's
  $phi$ is defined for real increments, is a bijection of the orderings of a given sequence
  and satisfies $T^+ compose phi = P^+$ @feller2[Section XII.8]. The involution
  $(alpha, gamma) |-> (phi^(-1)(gamma), phi(alpha))$ exchanges $P^+$ and $T^+$, as in
  @prop:drift.
]

#conjecture(name: [Exchangeable form of (A)])[
  For every $n$, every $x in RR^n$ and every $v$, $N_"A" (x; v) >= 0$. In particular
  $N_"A" (x) >= 0$: for every walk with exchangeable increments,
  $PP(P_n^+ > T_n^+) >= PP(P_n^+ < T_n^+)$.
] <conj:exch>

By part (1) of @lem:exch, @conj:exch contains the statement of @conj:refined about Alice and
Bob within a class $S_n = s$, hence $D_n (s) >= 0$ for all $s$, hence (A), by @eq:reduction
and $D_3 (1) = 1$. By part (2) and induction on $n$ it is enough to prove it for vectors with
a positive sum, and part (3) is the analogue of @prop:drift. Unlike Conjecture 5 it does not
need the steps to be symmetric or identically distributed.

*Evidence.* For $3000$ random vectors with $3 <= n <= 8$ (Gaussian entries, with and without
drift, and with entries of very different sizes) both $N_"A" (x) >= 0$ and
$min_v N_"A" (x; v) >= 0$ hold (`code/exchangeable_check.jl`, `data/exchangeable_check.txt`).
About $9000$ further vectors gave the same result in runs that are not kept in the
repository: integer entries in $[-4, 4]$, all shifted by $-1\/1000$ or with a random subset
of the entries shifted by $1\/1000$, so that some ties remain; a random search that tries to
decrease $N_"A"$; and a few vectors with $n = 9$ and $n = 10$. For $n = 3$ the conjecture can be checked by hand: if $a, b > 0 > -c$ and
$a + b > c$, then $N_"A" (a, b, -c) = 2$ when $c > max(a, b)$ and $0$ otherwise, and
$N_"A" = 0$ for the other sign patterns with a positive sum. The two extra wins are the
orderings $(a, -c, b)$ and $(b, -c, a)$, which go above the final height, then below $0$,
and end in between, as in @prop:moderate.

*It cannot be refined much further.* Among the same $3000$ vectors, Alice's net count is
negative for some fixed first increment in $2421$ cases, for some fixed last increment in
$1274$ cases, and on some class of cyclic rotations of one ordering in $2035$ cases.

#remark[
  The corresponding statement for Bob against Carol is false, even after symmetrising. With
  $N_"B" (x) = \#{sigma : T^+ > P^-} - \#{sigma : T^+ < P^-}$ and
  $x = (-16, -9, -31, -6, 61, -7, -40)$, no sub-sum of which vanishes,
  $N_"B" (x) = -5040$ and $N_"B" (-x) = 5016$. So for the walk whose increments are a uniformly
  random ordering of $x$ or of $-x$, each with probability $1\/2$, Carol beats Bob. A proof of (B) must
  therefore use more of the structure of the $plus.minus 1$ walk than (A) seems to need. For
  the $plus.minus 1$ walk itself, Bob's net count is $>= 0$ within every class
  $|S_n| = "const"$ for $n <= 17$ (`code/reformulation_check.jl`), and it is negative within
  every class $S_n = s < 0$ for $3 <= n <= 16$.
] <rem:bc>

== Three reformulations of the game between Alice and Bob <sec:reform>

Write $U = \#{k > Tp : S_k > 0}$ and $V = \#{1 <= k <= Tp : S_k <= 0}$, so that
$Pp - Tp = U - V$ by the Peak lemma. For a path $y$ let $P^(>=)(y)$ be the number of
$k >= 1$ with $y_k >= 0$.

#lemma[
  + _First passage to $1$._ If the path first reaches height $1$ at time $2 l + 1$ and $y$ is
    the rest of the path, restarted at $0$, then $Pp - Tp = P^(>=)(y) - T^+(y) - 2 l$. With
    $C_l$ the $l$-th Catalan number and
    $E_L (c) = \#{y : P^(>=)(y) - T^+(y) > c} - \#{y : P^(>=)(y) - T^+(y) < c}$ for paths $y$
    of length $L$,
    $ A_n = sum_(l >= 0) C_l thin E_(n - 2 l - 1)(2 l). $
  + _The tallest excursion._ Let $M_n >= 1$ and suppose that the path returns to $0$ after
    $Tp$. Let $e$ be its excursion that contains $Tp$, so that the path is $B dot e dot kappa$
    with a bridge $B$, and let $rho$ be the time from $Tp$ to the end of $e$. Then
    $V = |B| - P^+(B)$ and $U = rho - 1 + P^+(kappa)$: Alice wins exactly when
    $P^+(kappa) + rho - 1 > |B| - P^+(B)$.
] <lem:reform>

#proof[
  (1) The $2 l$ times before the first passage are non-positive and the time $2 l + 1$ is
  positive, and for later times $S_k > 0$ exactly when $y >= 0$, so
  $Pp = 1 + P^(>=)(y)$. The maximum is attained after the first passage, so
  $Tp = 2 l + 1 + T^+(y)$. There are $C_l$ paths of length $2 l + 1$ that first reach $1$ at
  their last step, and a path that never reaches $1$ is a tie.

  (2) The excursion $e$ is positive, so the non-positive times up to $Tp$ are those of $B$,
  and the positive times after $Tp$ are the $rho - 1$ times of $e$ strictly between $Tp$ and
  its end, and the positive times of $kappa$.
]

Both statements were also checked path by path for $n <= 17$ (`code/reformulation_check.jl`).
Part (1) relates the game to the weak count $P^(>=)$: the term $l = 0$ is
$E_(n-1)(0) >= A_(n-1)$, but the terms with $l >= 1$ carry a handicap and are negative, and
their sum is large (for $n = 12$ the first term is $990$ and $A_12 = 314$). Part (2) shows
where Alice's advantage comes from: the bonus $rho - 1$, and the fact that $kappa$ is a free
path while $B$ is a bridge. It does not give a proof class by class: the net count within
the class of paths with given $(M_n, rho, |B| + |kappa|)$ is negative from $n = 6$ on, first for
$(1, 1, 4)$.

*A formula for $phi$.* The third reformulation computes the outcome of the game at $phi(w)$
from the excursions of $w$. Let $w$ consist of excursions followed by a final piece $mu$
without zeros, let $c$ be the number of positive excursions and $s^+ = max(S_n, 0)$, and for
an excursion $epsilon$ let $kappa_epsilon$ be $s^+$ plus the number of positive excursions
after $epsilon$. Then, if $w$ has a positive time,
$ P_n^+(phi(w)) - T_n^+(phi(w)) = & c - bb(1){s^+ = 0} - a(mu) \
  & + sum_(epsilon "negative") \#{t in epsilon : -S_t < kappa_epsilon}
  - sum_(epsilon "positive") \#{t in epsilon' : S_t > kappa_epsilon}, $
where $epsilon'$ is $epsilon$ without its last two times and $a(mu)$ is the number of times
of $mu$, other than its last, at which $mu$ is at or above its final height ($a(mu) = 0$ if
$S_n <= 0$). This follows by reading off the two counts of the Peak lemma for $phi(w)$,
which is the positive steps of $w$ in reverse order followed by the others; it was checked
for every path with $n <= 17$ and is not written out as a proof here. Tall positive
excursions early in $w$ and shallow negative excursions late in $w$ favour Alice at
$phi(w)$. By @rem:bij, @conj:refined asks for more paths with $Pp = v$ that have this
expression positive than paths with $Pp = v$ and $Tp > v$.

== Third round: two exact pictures and a sign pattern <sec:third>

*Paths that end at height $1$.* By @eq:reduction the numbers $D_nu (1)$ carry the whole
contribution to $A_n$ of the paths that end at or below the axis. They have a description
in which the game is played on a Dyck path with a marked point.

#lemma(name: [Dyck form of $D_n (1)$])[
  Let $n = 2 m + 1$. A _Dyck path_ is a sequence $d_0, dots, d_(2 m)$ of non-negative
  integers with $d_0 = d_(2 m) = 0$ and steps $plus.minus 1$. For such a path and
  $0 <= k <= 2 m$ put
  $ alpha_k = \#{j < k : d_j <= d_k}, quad quad beta_k = \#{j > k : d_j >= d_k}. $
  There is a bijection from the pairs $(d, k)$ onto the paths of length $n$ with $S_n = 1$
  under which $Pp - Tp = alpha_k - beta_k$. Hence
  $ D_n (1) = sum_d sum_(k=0)^(2 m) "sgn"(alpha_k - beta_k). $
] <lem:dyck>

#proof[
  Let $delta_j = d_j - d_(j-1)$. To $(d, k)$ assign the path with the steps
  $-delta_(k+1), dots, -delta_(2 m), +1, -delta_1, dots, -delta_k$. Its heights are
  $d_k - d_j$ at time $j - k$ for $k < j <= 2 m$, and $d_k + 1 - d_j$ at time
  $2 m - k + 1 + j$ for $0 <= j <= k$; it ends at height $1$. Since
  $d >= 0$, the maximum is $d_k + 1$ and it is first attained at time $2 m - k + 1$, so
  $Tp = 2 m - k + 1$. The positive times are the $j > k$ with $d_j < d_k$ and the $j <= k$
  with $d_j <= d_k$, so $Pp = (2 m - k - beta_k) + (alpha_k + 1)$ and
  $Pp - Tp = alpha_k - beta_k$.

  Conversely let $w$ have $S_n = 1$, first maximum $M$ at time $T$, and put $k = n - T$,
  $d_j = M - S_(T + j)$ for $0 <= j <= k$ and $d_j = M - 1 - S_(j - k)$ for $k < j <= 2 m$.
  The two definitions fit at $j = k$ because $S_n = 1$, the values are non-negative because
  $S <= M$ everywhere and $S <= M - 1$ before $T$, and $d_(2 m) = M - 1 - S_(T - 1) = 0$. This
  inverts the map.
]

In words: read the path cyclically from its first maximum. It is a valley $d$ (depth below
the record) closed by one up-step, and the original path starts at the point $k$ of the
valley. Alice's margin is the number of earlier points that are not deeper minus the number
of later points that are not shallower. Both $sum_k alpha_k$ and $sum_k beta_k$ count the
pairs $j < k$ with $d_j <= d_k$, so the margins add up to $0$ on every Dyck path, and the
claim $D_n (1) >= 0$ says that, over all Dyck paths, positive margins are more frequent
than negative ones. The mirror image $(d_(2 m - j))_j$ with the point $2 m - k$ has the
margin $\#{j : d_j < d_k} - \#{j : d_j > d_k} - (alpha_k - beta_k)$, so a point and its
mirror point cannot both lose when at least as many points are shallower than it as are
deeper. The inequality is not true Dyck path by Dyck path: Alice's net count on the
$2 m + 1$ points of one path is $>= 0$ for $n <= 9$, it is $-1$ for the Dyck path with the
increments $+ - + - + - + + - -$ ($n = 11$), and a path together with its mirror image
first has a negative count at $n = 15$. The exceptions are few and small: for $n = 15$ only
$5$ of the $429$ Dyck paths are negative, each with count $-1$, while $D_15 (1) = 1039$;
for $n = 25$ they are $5855$ of $208012$, with smallest count $-4$, and
$D_25 (1) = 848614$ (`code/dyck_bridge_check.jl`, `data/dyck_bridge_check.txt`).

*Bridges.* For paths that end at $0$ the game can be read off the excursions.

#proposition(name: [The game on bridges])[
  Let $w$ be a path with $S_n = 0$ that has a positive excursion. Among its positive
  excursions let $e^*$ be the first one of maximal height, $ell^*$ its length, $t^*$ the
  first time of its maximum, counted from the start of $e^*$, and $L^-$ the total length of
  the excursions before $e^*$. Then
  $ Tp = L^- + t^*, quad quad Pp = sum_(e "positive") (|e| - 1). $
  + Fix a multiset of signed excursions in which one positive excursion is strictly taller
    than the other positive ones, and let $L$ be the total length of the others. Over the
    distinct orderings of the multiset, Alice's net count is $>= 0$ if $2 (Pp - t^*) >= L$
    and $<= 0$ if $2 (Pp - t^*) <= L$.
  + Among the bridges of length $n$ in which one excursion is strictly taller in absolute
    height than all the others, is positive, and has length at least the number of
    excursions plus one, Alice's net count is $>= 0$.
] <prop:bridge>

#proof[
  The maximum of the path is attained first inside $e^*$, which gives $Tp$, and a positive
  excursion of length $l$ has $l - 1$ positive times.

  (1) $Pp$ and $t^*$ do not depend on the ordering, and Alice wins when $L^- < c$ and loses
  when $L^- > c$, where $c = Pp - t^*$. Reversing the order of the excursions is an
  involution of the set of orderings and replaces $L^-$ by $L - L^-$. So the net count is
  $\#{L^- < c} - \#{L^- < L - c}$, which is $>= 0$ if $c >= L - c$ and $<= 0$ if
  $c <= L - c$.

  (2) Let $nu$ be the number of excursions. Reverse the order of the excursions, reverse
  each of them in time, and change the sign of every excursion except $e^*$. This is an
  involution $Theta$ of the set of bridges in the statement. In $Theta(w)$ the positive
  excursions are $e^*$ and the negative excursions of $w$, the excursions before $e^*$ have
  total length $L - L^-$, and the first maximum of the reversed $e^*$ is at $ell^* - t^(**)$,
  where $t^(**) >= t^*$ is the last time of the maximum of $e^*$. With $m = Pp - Tp$,
  $ m(w) + m(Theta(w)) & = 2 (ell^* - 1) + (L - (nu - 1)) - (L^- + t^*) - (L - L^- + ell^* - t^(**)) \
    & = ell^* - nu - 1 + (t^(**) - t^*) >= 0, $
  so $"sgn"(m(w)) + "sgn"(m(Theta(w))) >= 0$ for every $w$. Summing over the set gives the
  claim.
]

Part (1) shows the mechanism in its simplest form. In terms of the excursions,
$ 2 (Pp - t^*) - L = 2 (ell^* - t^* - 1) + sum_(e "positive", thin e != e^*) (|e| - 2) - sum_(e "negative") |e| : $
the descent of the tallest positive excursion counts twice for Alice, every other positive
excursion counts for her and every negative one against her. Part (1) does not prove
$D_n (0) >= 0$, because the classes with a negative sign have their own weights, and the
classes of (2) leave out the bridges whose tallest excursion is negative or short. Finer
pairings fail: the class of all bridges with the same multiset of unsigned excursions has a
negative count at $n = 8$ (two excursions of length $2$ and one of height $2$ and length
$4$: the $24$ bridges have net count $-3$). The numbers $D_n (0)$ are
$0, 1, 2, 9, 33, 126, 477, 1823, 6997, 26898$ for $n = 2, 4, dots, 20$
(`code/dyck_bridge_check.jl`). The statements of @prop:bridge were also checked bridge by
bridge for $n <= 16$ (`code/structure_check.jl`).

*A sign pattern in the number of upcrossings.* With the upcrossings of @sec:moderate, split
the paths with $S_n = s >= 1$ by their number $c$ of upcrossings. For every $n <= 16$ and
every $s >= 1$: Alice's net count is $<= 0$ on the paths with $c = 1$; it is $>= 0$ on the
paths with $c = k$ for every $k >= 2$; and it is $>= 0$ on the paths with $c <= 2$ taken
together (`code/structure_check.jl`). For $(n, s) = (15, 1)$ the counts for
$c = 1, 2, dots$ are $-141, 276, 402, 302, 146, 45, 8, 1$, and for $(16, 2)$ they are
$-743, 1509, 385, 14$ (`data/structure_check.txt`). If the last two
statements held for all $n$ and $s$, then $D_n (s) >= 0$ for all $s >= 1$, and (A) would
follow in its weak form by @eq:reduction. @prop:moderate is the case in which no path has
more than two upcrossings. A path with one upcrossing consists of a bridge $B$ that stays
below $s$, the upcrossing, and a path $C$ from $s$ to $s$ that stays above $0$, and Alice
wins when $|C| - T^+(C) > |B| - P^+(B)$. Without the two constraints the net count would be
$0$ by the swap in the proof of @lem:up; with them it is negative. The same computation shows two more
patterns with a single negative class, for $4 <= n <= 16$: among the classes of paths with a
given $M_n - S_n$ only the class $M_n = S_n$ is negative, and among the classes with a given
number of visits to the maximum only the class of a unique maximum is negative. None of
these observations is proved.

*Why lengths cannot be paired: a heuristic.* In part (2) of @lem:reform Alice wins when
$P^+(kappa) + rho - 1 > |B| - P^+(B)$. For a long bridge $B$ the right-hand side is close to
uniform on $[0, |B|]$, and for a long free path $kappa$ the count $P^+(kappa)$ is close to
$|kappa|$ times an arcsine variable $cal(A)$. Ignore $rho$ and the condition that $B$ and
$kappa$ stay below the maximum, and compare the lengths $(|B|, |kappa|) = (b, r b)$ with the
exchanged lengths $(r b, b)$, $r > 1$. Alice wins with probability
$g(r) = bb(E) min(1, r cal(A))$ in the first case and $1\/(2 r)$ in the second, and the
first case has $sqrt(r)$ times the weight of the second, since there are about
$2^b \/ sqrt(b)$ bridges of length $b$. The weighted net result
$sqrt(r) (2 g(r) - 1) - (1 - 1\/r)$ is negative for $1 < r < 1.89$ (for example $-0.032$ at
$r = 1.5$; `code/dyck_bridge_check.jl`). So in this approximation the two length classes together are a loss for Alice
when $kappa$ is moderately longer than $B$: a uniform variable beats a slightly longer
arcsine variable often enough to outweigh the difference in weight. This is a property of
the limit, not a small-$n$ effect. It is not a proof that pairings of this kind fail, since
$rho$ and the confinement were ignored, but it agrees with the failures found by
enumeration: Alice's advantage cannot come from the lengths of $B$ and $kappa$ alone.

= What fails <sec:fail>

== Candidate injections

Each of the following was tested by enumeration. "Fails at $n$" gives the smallest length at
which the corresponding statement is false.

- *The classical rearrangement.* Sparre Andersen's $phi$ satisfies $T^+ compose phi = P^+$,
  so by @rem:bij it is the first candidate. It fails at $n = 5$: the path $-+++-$ has
  $P^+ = 3 < T^+ = 4$, and $phi$ maps it to $-++-+$, which has $T^+ = 3 > P^+ = 2$, a loss
  again. The number of losses that $phi$ maps to a loss or a tie is $1, 2, 6, 9, 22, 44, 100,
  184, 411$ for $n = 5, dots, 13$. The inverse $phi^(-1)$ also fails at $n = 5$ ($-+++-$ goes
  to $+-++-$, a tie), and so does the variant of $phi$ built from weak inequalities and the
  last maximum, conjugated by time reversal. For Bob against Carol the map
  $g(w) = phi(-w)$ has $T^+ compose g = P^-$. It does better: $g$ sends every loss to a win
  for $n <= 8$ and fails at $n = 9$, and $g^(-1)$ fails at $n = 7$.
- *Any bijection that keeps the same block structure as $phi$.* Both ${Tp = v}$ and
  ${Pp = v}$ are in bijection with pairs $(a, b)$ of a positive path $a$ of length $v$ and a
  non-negative path $b$ of length $n - v$: for $Tp = v$, read the steps before the maximum
  backwards and the steps after it with the opposite sign; for $Pp = v$, take the steps
  $x_k$ with $S_k > 0$ and, with the opposite sign, the steps with $S_k <= 0$, both in
  increasing order of $k$. In these coordinates $phi$ is the identity. Fix $v$ and the final heights of $a$
  and of $b$. In some of these classes the losing paths with $Pp = v$ outnumber the winning
  paths with $Tp = v$, and in some the losing paths with $Tp = v$ outnumber the winning paths
  with $Pp = v$ (both first at $n = 5$). So no injection of either kind can preserve these
  two heights, and in particular none is obtained from $phi$ by permuting or reversing the
  excursions of $a$ and $b$.
- *Cyclic rotations of the steps.* Alice's net count is negative on the rotation class of
  $+-++--$ ($n = 6$).
- *Flipping the signs of excursions* (classes of paths with a given $|S|$). Fails at $n = 4$
  for Alice against Bob and at $n = 9$ for Bob against Carol.
- *Conditioning on the last zero* for Bob against Carol. Bob's net count given the time of
  the last zero is $>= 0$ for $n <= 14$, but it is $-3$ for $n = 15$ and last zero at time $8$.
- *The three-piece decomposition of @prop:drift* outside the range $3 s > n$, as noted after
  the proposition.
- *Compositions of the natural maps.* Take reversal, change of sign, rotation of the steps
  by one place, the four rearrangements of Sparre Andersen type that are bijections ($phi$,
  its variant with weak inequalities, and their two mirror images) and the inverses of
  these four. All compositions of at most four of these eleven maps were formed, $5216$
  different ones on the paths of length $5$. For Alice against Bob none of them maps every
  loss to a win for both $n = 5$ and $n = 6$. For Bob against Carol the best ones, among them
  the change of sign alone, work for $5 <= n <= 8$ and fail at $n = 9$
  (`code/bijection_search.jl`).
- *Permuting the excursions.* By the formula for $phi$ in @sec:reform one may ask for the
  inequality of @conj:refined within the class of paths that have the same final piece and
  the same excursions in some order. It fails at $n = 5$: the class of $-+++-$ has one
  element, which is a loss at $w$ and at $phi(w)$.
- *A linear certificate from the swap identities.* The proof of @prop:moderate is a pointwise
  inequality: for every path, the outcome is at least a fixed combination of the terms
  $"sgn"(R^((j)) - Q^((i)))$ of the identities, with coefficient $1$ for a direct upcrossing
  between $i$ and $j$ and $-1$ for two consecutive ones. A linear programme looked for such
  a combination valid for all $n <= N$ and all $s >= 1$ at once, with $S_i = 0$, $S_j = s$ and
  a coefficient that depends only on the pattern of visits to the levels $0$ and $s$ between
  $i$ and $j$. There is none for $N = 8$, and none for $N = 11$. If instead the coefficient
  may depend on everything that the swap preserves, a certificate exists exactly when
  $D_n (s) >= 0$, because the swaps connect all paths; this says nothing new
  (`code/certificate_lp.jl`, `data/certificate_lp.txt`).
- *Cycles of $phi$.* Since $T^+ compose phi = P^+$, Alice's net count on a cycle of $phi$
  is the number of ascents minus the number of descents of $Tp$ along the cycle. It is
  negative on some cycle, first at $n = 10$.
- *Rotations and reversal together.* Among the classes of paths under cyclic rotation of
  the steps and reversal of their order, some have a negative count, first at $n = 7$.
- *Permuting the valleys.* For $S_n = s >= 1$, extend the path periodically. Between two
  consecutive records there is a valley, and a rotation class is a cyclic sequence of $s$
  valleys. The class of all paths with the same multiset of valleys can have a negative
  count, first at $n = 7$. For $s = 1$ this class is one Dyck path (@lem:dyck) and fails at
  $n = 11$. This and the two preceding items are in `code/structure_check.jl`.
- *A tiling of the joint table.* Draw each path as an arrow from $Tp$ to $Pp$. Every level
  has as many arrows in as out, and @conj:refined says that at every level at least as many
  wins leave as losses arrive. One could hope to close every loss, an arrow from $j$ down to
  $i$, into a cycle with a chain of wins $i = a_0 < a_1 < dots.c < a_k = j$, using no win
  twice. This is a linear feasibility problem in the numbers $\#{Tp = t, Pp = p}$. It has a
  solution for $n = 3, 4$ and none for $5 <= n <= 16$, not even a fractional one
  (`code/chain_decomposition.jl`).
- *Local moves.* In the setting of @conj:exch, with losers the orderings with $P^+ = v < T^+$
  and winners those with $T^+ = v < P^+$, a matching algorithm looked for an injection from
  losers to winners that changes the ordering by one move of a given kind: a rotation, moving
  one entry, exchanging two adjacent blocks, reversing a block, or an adjacent transposition.
  For each kind there are random vectors and levels without such an injection already for
  $n = 4$; at $n = 7$ this happens for $70$ (exchange of blocks) to $163$ (adjacent
  transposition) of the $163$ classes tested (`code/local_moves.jl`,
  `data/local_moves.txt`). In the same $640$ random vectors the winners were never fewer
  than the losers, as @conj:exch predicts.
- *Single crossing of the gap.* Since $Pp$ and $Tp$ have the same mean, $A_n >= 0$ would
  follow if $\#{Pp - Tp = g} - \#{Tp - Pp = g}$ changed sign only once as $g$ grows. It
  nearly does, but not exactly: for $n = 15$ the differences for $g = 10, dots, 14$ are
  $-70, -156, -194, 1, -429$. For Bob against Carol the pattern is less regular.

A few conditional statements survive every test. For $n <= 24$, Bob's net count against Carol
is $>= 0$ given the time of the first return to $0$ (and $0$ if there is no return). The two
signs of the first excursion must be taken together: given a positive first excursion of
length $4$, the net count is $-114$ at $n = 14$. For $n <= 17$, Bob's net count against Carol
is $>= 0$ given $|S_n|$, and Alice's net count against Bob is $>= 0$ given the range
$M_n - min_k S_k$ (`code/reformulation_check.jl`). The last statement fails if the final
height is fixed as well.

== Generating functions <sec:gf>

This approach was not carried through, and the reason is heuristic, not a theorem. Splitting
at the maximum gives two independent pieces given the height $m$ of the maximum, as in
Section 3 of the paper. The margin is then a sum over $m$ of a comparison of the two counts
of the Peak lemma, and such sums over $m$ are typically Lambert-type series, not rational or
algebraic functions. This is consistent with the Brownian limit, where $p_1$ and $p_2$ are
double integrals without a known closed form. As a test, no linear recurrence with
polynomial coefficients of order $r <= 15$ and degree $d$ with $(r+1)(d+1) <= 100$ is satisfied
by the first $120$ terms of $A_n$, $B_n$, $\#{Pp > Tp}$ or $\#{Tp > Pm}$, and none with
$(r+1)(d+1) <= 40$ by their terms of odd or of even index (`code/recurrence_search.jl`, which
finds the recurrence of the central binomial coefficients as a control). So a proof of
positivity through a closed form or a recurrence looks unlikely.

== Induction on $n$ <sec:induction>

*Last step.* With $Delta = T_(n-1)^+ - P_(n-1)^-$, and "record" meaning
$S_n > M_(n-1)$,
$ B_n - 2 B_(n-1) = - \#{Delta in {0, 1}, thin S_n < 0} + \#{"record", Delta = 0} + 2 thin \#{"record", Delta < 0}, $
and there is a similar identity for $A_n$ (both checked for $n <= 14$). The right-hand side
is a difference of counts of near-ties and of late records, and it changes sign with $n$
($B_n - 2 B_(n-1) = -1, 2, -2, 1, -1, 2, -4, 4, 1, 0, -2$ for $n = 4, dots, 14$). Controlling it
needs the joint law of $Delta$ near $0$ and the record event, which does not look easier
than the conjecture.

*Last step, exchangeable form.* For a vector $x$ with a positive sum the analogue of
@lem:trunc is false, and one finds instead
$N_"A" (x) = sum_i N_"A" (x^((i))) + E_1 - E_2$. Here $E_1$ counts the orderings without a
record at the last step whose first $n - 1$ entries have $P^+ - T^+ in {0, -1}$. $E_2$ counts
the orderings with a record at the last step whose first $n - 1$ entries give a win for
Alice, twice if some partial sum is $<= 0$, and those whose first $n - 1$ entries give a tie
and have some partial sum $<= 0$. For the $plus.minus 1$ walk this reads
$D_n (s) = D_(n-1)(s - 1) + D_(n-1)(s + 1) + E_1 - E_2$ for $s >= 1$, which was checked for
$n <= 16$. The difference $E_1 - E_2$ has no sign: $D_4 (2) = 0 < D_3 (1) + D_3 (3) = 1$.

*First return to zero.* If the first excursion is negative and has length $f$, the rest of the
path $w'$ determines the outcome: with $Delta' = T^+(w') - P^-(w')$, Bob wins when
$Delta' >= 0$, ties when $Delta' = -1$ and loses when $Delta' <= -2$, provided $w'$ reaches
height $1$; if it does not, Bob loses. Comparing with the game played on $w'$ alone, this
branch has net count at least $B_(n-f)$ times the number of negative excursions of length
$f$ whenever $f < n$, which is the induction step one wants. The other branch does not cooperate: after a positive
first excursion the net count is negative for some $f$, as noted above.

*Monotonicity.* Neither $A_n \/ 2^n$ nor $B_n \/ 2^n$ is monotone: both oscillate with the
parity of $n$. Moreover $B_n \/ 2^n$ is about $0.100$ for $15 <= n <= 30$ and $0.0982$ at
$n = 120$, on its way down to $2 p_2 - 1 approx 0.0943$, while $A_n \/ 2^n$ is $0.083$ at
$n = 20$ and $0.100$ at $n = 120$, on its way up to $2 p_1 - 1 approx 0.1165$.

== An effective rate <sec:rate>

The margins at $n = 120$ are $0.1001$ and $0.0982$ and the limits are $0.1165$ and $0.0943$, so a
bound on the distance to the limit of about $0.09$ beyond the computed range is enough. The first
three rounds did not pursue this, because local limit theorems with explicit error terms for both
pieces of the path looked like a long project. The fourth round avoids them. There is an exact integral
formula for the generating functions $sum_n Q_n z^n$ of the losing probabilities. It continues
analytically beyond the unit circle, and Cauchy's formula on a contour outside the circle gives explicit
bounds for $|Q_n - lim Q_n|$ at $n >= 2500$ that are small enough. Together with a computation for
$3 <= n <= 2500$ this proves the conjecture, with every margin at least $1\/16$. The computer estimates the contour integral in
rigorous disc arithmetic. See Appendix B of the paper, `code/effective_rate/` and
`data/effective_rate.txt`.

= What remains open

+ A proof of Conjecture 5 without a computer, or a formal one. The first three rounds were looking
  for a combinatorial proof, and none was found.
+ @conj:refined, which is stronger, and by @rem:bij is a precise combinatorial target: a
  Sparre Andersen bijection under which a loss is always followed by a win.
+ $D_n (s) >= 0$ for $s >= 1$ and $n >= 5 s$, which with @prop:moderate implies (A) by
  @eq:reduction. By @lem:up this is the inequality
  $sum_w sum_k h_k (R_1) <= sum_w sum_k h_k (R_(k+1))$.
+ @conj:exch, which implies (A) and is a statement about permutations of real numbers. By
  @lem:exch only vectors with a positive sum remain.
+ Bob's net count against Carol given the time of the first return to $0$, or given
  $|S_n|$. By @rem:bc no argument that works for every multiset of increments can prove
  (B).
+ The sign pattern of @sec:third: for $S_n = s >= 1$, Alice's net count is $>= 0$ on the
  paths with at most two upcrossings, and on the paths with exactly $k$ upcrossings for
  every $k >= 3$. Together these give $D_n (s) >= 0$.
+ $D_n (1) >= 0$ in the form of @lem:dyck, a statement about a uniform Dyck path with a
  uniform marked point.

= Formal verification

`ArcsineCycle/Refined.lean` proves @lem:trunc and @lem:straddle for all $n$, proves that
@conj:refined implies the weak forms $\#{Pp < Tp} <= \#{Pp > Tp}$ and $\#{Tp < Pm} <= \#{Tp > Pm}$
for every $n$, and checks @conj:refined and @prop:drift exhaustively for small $n$.
@prop:drift itself is proved only on paper, since Sparre Andersen's bijection is not
formalised. The consequences of @lem:trunc stated after it, and the remark, are also proved
only on paper. Nothing from the second round is formalised: @lem:up, @prop:moderate,
@lem:exch and @lem:reform are proved on paper and checked by the enumerations cited with
them. @lem:up and @prop:moderate rest on the same unformalised bijection as @prop:drift.
The counterexample of @rem:bc is checked in the Lean kernel (`ArcsineCycle/Exchangeable.lean`).
Nothing from the third round is formalised: @lem:dyck and @prop:bridge are proved on
paper and checked by enumeration for $n <= 16$ (`code/structure_check.jl`,
`data/structure_check.txt`), and the sign pattern in the number of upcrossings is a
computation.

#bibliography("../refs.bib", style: "springer-mathphys", title: [References])
