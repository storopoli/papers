// Failed routes to the level inequality of "The arcsine laws play rock-paper-scissors".
// Compile with:  typst compile --root .. level-inequality-routes.typ
#set document(title: "More routes to the level inequality that failed", author: "Jose Storopoli")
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
#set math.equation(numbering: "(1)")
#show math.equation.where(block: true): it => {
  if it.numbering != none and not it.has("label") {
    counter(math.equation).update(v => v - 1)
    math.equation(it.body, block: true, numbering: none)
  } else { it }
}
#show ref: it => {
  let el = it.element
  if el != none and el.func() == math.equation {
    link(el.location(), numbering(el.numbering, ..counter(math.equation).at(el.location())))
  } else { it }
}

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
#let proof(body) = block(width: 100%, above: 0.8em, below: 0.9em)[
  #set par(first-line-indent: 0em)
  _Proof._ #body #h(1fr) $square$
]
#let sgn = math.op("sgn")
#let PP = $bb(P)$

#align(center)[
  #text(size: 15pt, weight: "bold")[More routes to the level inequality that failed]
  #v(0.4em)
  companion to _The arcsine laws play rock–paper–scissors_ · December 2026
]
#v(0.8em)

#block(inset: (x: 1.6em))[
  #set par(first-line-indent: 0em)
  #set text(size: 10pt)
  *Status.* The inequality of Section 5 of the paper (level by level, for every $n$) is open, and so is a
  proof without a computer of its weak form $PP(X > Y) >= PP(Y > X)$ for every $n$. Appendix C of the paper proves by hand that
  $p_1, p_2 > 1\/2$, which gives the cycle for all sufficiently large $n$. This note says what is missing between that
  result and every $n$, and records routes to the level inequality that were tried after
  `conjecture-5-attempt.typ`.
]

= From large $n$ to every $n$

Appendix C gives no explicit threshold for $n$. To cover every $n >= 3$ one would need an error bound, proved by hand, for the
distance between the walk and its limit. It would have to be below $p_1 - 1\/2 approx 0.058$ and
$p_2 - 1\/2 approx 0.047$ from some small $n$ on, and the hand bounds on $p_1$ and $p_2$ would have to be nearly sharp to use all of this room.
The only such error bound we have is Proposition 13 of the paper, which
is computer-assisted and starts at $n = 2500$. The level-by-level inequality of Section 5 is stronger still. We have
not proved its Brownian analogue either.

= Four counts instead of two

Split the times $1, dots, n$ at the first maximum $T = T_n^+$. For Alice against Bob let
$c$ be the number of positive times up to $T$, $V$ the number of non-positive times up to $T$, $U$ the number of positive times
after $T$, and $N$ the number of non-positive times after $T$. Then $T = c + V$, $P_n^+ = c + U$, and Alice
wins when $U > V$. For Bob against Carol take the negative times up to $T$ as $c$, the non-negative ones as $U$,
and the negative and non-negative times after $T$ as $V$ and $N$; then $T = c + U$, $P_n^- = c + V$ and Bob wins
when $U > V$. In both games the level inequality compares the walks with
$(c, U, V, N)$ and those with $U$ and $V$ exchanged, summed over all quadruples with the same smaller score
$c + min(U, V)$. One would like to exchange $U$ and $V$ for fixed $c$ and $N$. This fails at
once: for $n = 3$ Alice loses on $-++$, which has $(c, U, V, N) = (1, 0, 2, 0)$, and no walk has $(1, 2, 0, 0)$. Partial
sums fail as well. @tab:classes gives the smallest $n$ at which some class has a negative net
count. Only the two level sums survive, and they are equivalent to each other by the straddling identity. So no injection from the losses into the wins can, for every $n$, preserve $c$, or $N$, or $min(U, V)$, or $max(U, V)$.

#figure(
  table(
    columns: 3,
    align: (left, center, center),
    table.hline(stroke: 0.7pt),
    table.header([quantities held fixed], [Alice–Bob], [Bob–Carol]),
    table.hline(stroke: 0.4pt),
    [$c$, $min(U, V)$, $max(U, V)$, $N$], [3], [3],
    [$c$ and $min(U, V)$], [5], [4],
    [$c$ and $max(U, V)$], [3], [3],
    [$c$ and $N$], [3], [3],
    [$min(U, V)$ and $max(U, V)$], [3], [3],
    [$min(U, V)$ and $N$], [5], [4],
    [$max(U, V)$ and $N$], [3], [3],
    [$c$ alone, $min(U, V)$ alone, or $N$ alone], [5], [4],
    [$max(U, V)$ alone], [3], [3],
    [smaller score and $|U - V|$], [3], [3],
    [smaller score and $c$], [5], [4],
    [smaller score, or larger score], [none], [none],
    table.hline(stroke: 0.7pt),
  ),
  caption: [Smallest $n <= 18$ for which some class has a negative net count
    (`code/peak_split_check.cpp`, `data/peak_split_check.txt`).],
) <tab:classes>

= Crossing the walls

The exchangeable form of the first game asks for $N_"A" (x) >= 0$, where $N_"A" (x)$ is Alice's net count over the $n!$ orderings of a
generic real vector $x$. This number changes only when a subset sum of $x$ changes sign. One could hope to start from a vector with
$N_"A" = 0$ and only ever go up. The simplest wall already shows the difficulty.

#lemma[
  Let $z in RR^m$ have no vanishing subset sum, and let $epsilon > 0$ be smaller than the absolute value of every subset sum. Then
  $ N_"A" (z, epsilon) - N_"A" (z, -epsilon) = \#{P^+ - T^+ = 1} - \#{P^+ - T^+ = -1}, $
  where the right-hand side counts orderings of $z$.
]

#proof[
  Fix an ordering of $z$, let $d = P^+ - T^+$ for it, and insert $plus.minus epsilon$ in one of the $m + 1$ places. The sign of $epsilon$
  matters only if the insertion creates a partial sum close to $0$, or a partial sum close to the maximum. The first happens only for the insertion at the
  start, the second only for the insertion right after the maximum.

  Suppose first that the maximum is positive. After an insertion at the start, $T^+$ grows by $1$ for both signs, while $P^+$ grows by $1$
  only for $+epsilon$. The outcome changes by $sgn(d) - sgn(d - 1) = bb(1){d = 0} + bb(1){d = 1}$. After an insertion right after the maximum,
  $P^+$ grows by $1$ for both signs, and $T^+$ grows by $1$ only for $+epsilon$. The outcome
  changes by $sgn(d) - sgn(d + 1) = -bb(1){d = 0} - bb(1){d = -1}$. The sum is $bb(1){d = 1} - bb(1){d = -1}$.

  If no partial sum is positive, then $P^+ = T^+ = 0$ and the two places coincide. For $-epsilon$ both scores stay $0$, for $+epsilon$ both become $1$, and
  the outcome is a tie either way. This agrees with the formula, as $d = 0$.
]

The identity was also checked on $600$ random vectors (`code/small_increment_check.py`,
`data/small_increment_check.txt`). The right-hand side has no sign. For $z = (-14, -10, 6, 9, 12)$ it is $14 - 18 = -4$, so
$N_"A"$ drops by $4$ when a small sixth entry becomes positive. Adding a common drift $t$ to all entries does not help
either: $N_"A" = 0$ for very negative and for very positive $t$, so the changes along the way must have both signs.
The same example shows that the stronger statement
$\#{1 <= P^+ - T^+ <= r} >= \#{1 <= T^+ - P^+ <= r}$ for all $r$, which would have suited an induction, is false for exchangeable steps.

= Conditioning on the height of the maximum

For $3 <= n <= 24$ the net count given $max_k S_k = m$, as a function of $m$,
changes sign at most once in both games, from negative to positive. So it would be enough to find a weight $w(m) > 0$, decreasing in $m$, for which the weighted
sum of the net counts can be shown to be non-negative. We know no such weight. For $n = 5$ the class
$m = 1$ is a net loss for Alice, so the inequality is not true height by height.
