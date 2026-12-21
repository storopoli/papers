// Notes on Conjecture 5 of "The arcsine laws play rock-paper-scissors".
// Compile with:  typst compile conjecture-5-attempt.typ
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
  *Status.* Conjecture 5 is *not* proved here. Neither inequality (A) nor (B) is proved for
  all $n$. These notes record the approaches that were tried, in the order in which they were
  tried, the three statements that were proved along the way (@lem:trunc, @prop:drift,
  @lem:straddle), a sharper conjecture that the computations support (@conj:refined), and the
  ideas that were tested and failed, each with its smallest counterexample. Everything called
  a lemma or a proposition has a complete proof below. Everything else is labelled as
  computation or as conjecture.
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
  kind of injection should exist. The natural candidates fail (@sec:fail).
+ *Generating functions and a positivity argument.* No closed form was found, and there is
  evidence that none of the usual kind exists (@sec:gf).
+ *Induction or monotonicity in $n$.* The two natural recursions do not close (@sec:induction).
+ *An effective rate of convergence.* Not attempted beyond extending the exact range
  (@sec:rate).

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

The proposition is sharp in the computed range: for $n <= 20$, $D_n (s) > 0$ exactly when
$3 s <= n$ and the path has at least two up-steps, and $D_n (s) = 0$ otherwise. For $s >= 1$
with $3 s <= n$ a path may reach height $s$ before its last visit to $0$. The paths with
$lambda < mu$ are _not_ balanced by themselves in that range (for $n = 5$ and $s = 1$ they
give $3$ losses and $2$ wins), because $iota$ no longer maps this set to itself.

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

One conditional statement survives every test: for $n <= 24$, Bob's net count against Carol is
$>= 0$ given the time of the first return to $0$ (and $0$ if there is no return). The two
signs of the first excursion must be taken together: given a positive first excursion of
length $4$, the net count is $-114$ at $n = 14$.

== Generating functions <sec:gf>

This approach was not carried through, and the reason is heuristic, not a theorem. Splitting
at the maximum gives two independent pieces given the height $m$ of the maximum, as in
Section 3 of the paper. The margin is then a sum over $m$ of a comparison of the two counts
of the Peak lemma, and such sums over $m$ are typically Lambert-type series, not rational or
algebraic functions. This is consistent with the Brownian limit, where $p_1$ and $p_2$ are
double integrals without a known closed form. As a test, no linear recurrence with
polynomial coefficients of order $r <= 30$ and degree $d$ with $(r+1)(d+1) <= 108$ is satisfied
by the first $120$ terms of $A_n$, $B_n$, $\#{Pp > Tp}$ or $\#{Tp > Pm}$. So a proof of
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

Not attempted. The margins at $n = 120$ are $0.1001$ and $0.0982$ and the limits are
$0.1165$ and $0.0943$, so a bound on the distance to the limit of about $0.09$ beyond the
computed range would be enough. Such a bound would have to come from the exact sum over the
time and height of the maximum, with explicit error terms in the local limit theorems for
both pieces. This is a longer analytic project than these notes, and it would be hard to
formalise.

= What remains open

+ Conjecture 5 itself, for both (A) and (B).
+ @conj:refined, which is stronger, and by @rem:bij is a precise combinatorial target: a
  Sparre Andersen bijection under which a loss is always followed by a win.
+ $D_n (s) >= 0$ for $s >= 1$, which implies (A) by @eq:reduction, and the observation that
  $D_n (s) > 0$ exactly when $3 s <= n$ and the path has at least two up-steps.
+ Bob's net count against Carol given the time of the first return to $0$.

= Formal verification

`ArcsineCycle/Refined.lean` proves @lem:trunc and @lem:straddle for all $n$, proves that
@conj:refined implies the weak forms $\#{Pp < Tp} <= \#{Pp > Tp}$ and $\#{Tp < Pm} <= \#{Tp > Pm}$
for every $n$, and checks @conj:refined and @prop:drift exhaustively for small $n$.
@prop:drift itself is proved only on paper, since Sparre Andersen's bijection is not
formalised. The consequences of @lem:trunc stated after it, and the remark, are also proved
only on paper.

#bibliography("../refs.bib", style: "springer-mathphys", title: [References])
