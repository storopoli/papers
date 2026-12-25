// The arcsine laws play rock-paper-scissors
// Compile with:  typst compile paper.typ
#import "@preview/cetz:0.4.2": canvas, draw

// ---------------------------------------------------------------- layout
#let title = [The arcsine laws play rock–paper–scissors]
#set document(title: title, author: "Jose Storopoli")
#set page(paper: "us-letter", margin: (x: 1.3in, top: 1.2in, bottom: 1.25in), numbering: "1")
#set text(font: "New Computer Modern", size: 11pt, lang: "en")
#set par(justify: true, leading: 0.62em, spacing: 0.62em, first-line-indent: 1.4em)
#set heading(numbering: "1.1")
#show heading: set text(size: 11.5pt)
#show heading: set block(above: 1.5em, below: 0.9em)
#show heading.where(level: 2): set text(size: 11pt)
#show heading: it => block({
  if it.numbering != none {
    counter(heading).display(it.numbering)
    h(1em)
  }
  it.body
})
#set enum(indent: 0.6em)
#set list(indent: 0.6em)
#show link: set text(fill: rgb("#1d4f91"))
#show figure.caption: set text(size: 9.5pt)
#set figure.caption(separator: [. ])
#set figure(gap: 1em)
#show figure.where(kind: table): set figure.caption(position: top)
#set table(stroke: none, inset: (x: 7pt, y: 3.5pt))

// number only the displayed equations that carry a label
#set math.equation(numbering: "(1)")
// fractions in running text are written with a slash
#show math.equation.where(block: false): set math.frac(style: "horizontal")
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

// theorem-like environments sharing one counter
#let thm-env(supp, italic: true) = (body, name: none, breakable: true) => figure(
  kind: "thm", supplement: supp, numbering: "1",
  block(width: 100%, above: 0.9em, below: 0.9em, breakable: breakable)[
    #set par(first-line-indent: 0em)
    *#supp #context counter(figure.where(kind: "thm")).display("1")#if name != none [ (#name)].*
    #if italic { emph(body) } else { body }
  ],
)
#show figure.where(kind: "thm"): set align(start)
#show figure.where(kind: "thm"): set block(breakable: true, above: 1.05em, below: 1.05em)
#let theorem = thm-env([Theorem])
#let proposition = thm-env([Proposition])
#let lemma = thm-env([Lemma])
#let corollary = thm-env([Corollary])
#let conjecture = thm-env([Conjecture])
#let remark = thm-env([Remark], italic: false)
#let proof(body, of: none) = block(width: 100%, above: 0.8em, below: 0.9em)[
  #set par(first-line-indent: 0em)
  _Proof#if of != none [ of #of]._ #body #h(1fr) $square$
]

// ---------------------------------------------------------------- notation
#let Pp = $P_n^+$
#let Pm = $P_n^-$
#let Tp = $T_n^+$
#let Tm = $T_n^-$
#let Ap = $A^+$
#let Am = $A^-$
#let tp = $tau^+$
#let tm = $tau^-$
#let beats = $succ$
#let ind = $bb(1)$
#let blue = rgb("#1f5fa8")
#let orange = rgb("#c4501b")

// ---------------------------------------------------------------- title
#align(center)[
  #text(size: 17pt, weight: "bold")[#title]
  #v(0.9em)
  #text(size: 12pt)[Jose Storopoli]\
  #link("mailto:jose@storopoli.com")[`jose@storopoli.com`]
  #v(0.3em)
  December 2026
]
#v(1.2em)

#block(inset: (x: 2.2em))[
  #set par(first-line-indent: 0em)
  #set text(size: 10pt)
  *Abstract.* Toss a fair coin $n$ times and write down four numbers: how many tosses end with
  heads ahead, the toss at which the lead of heads peaks, and the same two numbers for tails.
  By a theorem of Sparre Andersen the four have exactly the same distribution, and the arcsine
  law is their common scaling limit. Yet if two of them are compared and the larger one wins,
  they beat each other in a cycle, like rock–paper–scissors, while the two diagonal match-ups
  are exactly fair. We prove, with the help of a computer, that this happens for every
  $n >= 3$, and that in each match-up of the cycle the favourite's chance of winning exceeds its
  chance of losing by at least $1\/16$. For $n <= 2500$ we compute the probabilities, and beyond
  that we bound the distance to the Brownian limit by a contour integral. In the limit the two
  winning probabilities are explicit double integrals, and we prove
  #box[$0.5573 < p_1 < 0.5591$] and #box[$0.5464 < p_2 < 0.5479$]. We also prove by hand that
  $p_1$ and $p_2$ exceed $1\/2$, which gives the cycle for all large $n$ without a computer. The
  two estimates in this proof are checked in Lean 4. The last zero of the Brownian
  path also has the arcsine law. It beats the time spent positive with probability $1 - 1\/pi$ and
  the time of the maximum with probability $2 - 2 log 2$. We do not know a combinatorial proof of
  the cycle for every $n >= 3$, or closed forms for $p_1$ and $p_2$.

  #v(0.4em)
  *Keywords:* arcsine law, random walk, Brownian motion, nontransitivity, fluctuation theory. \
  *MSC 2020:* 60G50, 60J65, 60C05.
]
#v(0.6em)

// ================================================================ 1
= Introduction

Toss a fair coin $n$ times and let $S_k$ be the lead of heads over tails after $k$ tosses, so
that $S_0 = 0$ and $S_k = X_1 + dots.c + X_k$ with independent steps $X_i = plus.minus 1$. Four
players watch the same sequence of tosses, and each of them records one number.

- _Alice_ records $Pp = \#{1 <= k <= n : S_k > 0}$, the number of tosses after which heads is ahead.
- _Bob_ records $Tp = min{0 <= k <= n : S_k = max_(0 <= j <= n) S_j}$, the toss at which the lead of heads first reaches its maximum.
- _Carol_ records $Pm = \#{1 <= k <= n : S_k < 0}$, the number of tosses after which tails is ahead.
- _Dave_ records $Tm = min{0 <= k <= n : S_k = min_(0 <= j <= n) S_j}$, the toss at which the lead of tails first reaches its maximum.

For every $n$ these four numbers have exactly the same distribution. This is classical, and
still surprising. Sparre Andersen @sparre1953 proved that $Pp$ and $Tp$ are equal in
law for every random walk, and Carol and Dave are the mirror images of Alice and Bob. Divided
by $n$, the common law converges to the arcsine distribution with density
$1 / (pi sqrt(x(1-x)))$ on $(0,1)$. These are the discrete forms of Lévy's arcsine laws for the
time spent positive by a Brownian motion and for the time at which it attains its maximum
@levy1939 @feller1 @morters2010.

Suppose now that two of the players compare their numbers, and that the larger number wins.
The two numbers have the same distribution, so one might expect a fair game, but for every $n >= 3$
four of the six possible games are unfair. For random variables $X$ and $Y$ defined on the same probability space, write
$ X beats Y quad "if" quad PP(X > Y) > PP(Y > X), $
and say that $X$ _beats_ $Y$. We show that
$ Pp beats Tp beats Pm beats Tm beats Pp, $ <eq:cycle>
while the two diagonal games, Alice against Carol and Bob against Dave, are exactly fair. Four
classical statistics that the arcsine laws declare equal in distribution are thus arranged in a
rock–paper–scissors cycle (@fig:cycle).

Three tosses are enough to see the cycle. There are eight sequences, and one can check by hand
(@tab:three) that Alice beats Bob on two of them and loses on one, while Bob
beats Carol on four and loses on three. Our results are as follows.

+ _Finite $n$._ For the simple random walk, @eq:cycle holds for every $n >= 3$, with a margin $PP(X > Y) - PP(Y > X) >= 1/16$ on each edge. The bound is sharp, with equality at $n = 4$ (@thm:all). For $n <= 2500$ we compute the probabilities (@prop:exact). For $n >= 2500$ we prove that they are close enough to their Brownian limits. This second part also needs a computer.
+ _Brownian limit._ Let $Ap$ and $Am$ be the times spent positive and negative by a Brownian motion on $[0,1]$, and $tp$, $tm$ the times of its maximum and minimum. Then $PP(Ap > tp) = p_1$ and $PP(tp > Am) = p_2$, where $p_1$ and $p_2$ are explicit double integrals with $0.5573 < p_1 < 0.5591$ and $0.5464 < p_2 < 0.5479$ (@thm:limit). Consequently @eq:cycle holds for all large $n$, for coin tossing and for every other walk whose steps are symmetric with finite non-zero variance (@cor:walk). This needs only $p_1, p_2 > 1/2$, which we prove by hand in @app:hand.
+ _The last zero._ The last zero $g$ of the Brownian motion is also arcsine distributed. It beats all four of the statistics above, and here the probabilities have closed forms: $PP(g > Ap) = 1 - 1/pi$ and $PP(g > tp) = 2 - 2 log 2$ (@thm:zero).

#figure(
  placement: auto,
  canvas(length: 0.98cm, {
    import draw: *
    let node(pos, top, bot, hw: 0.95) = {
      rect((pos.at(0) - hw, pos.at(1) - 0.48), (pos.at(0) + hw, pos.at(1) + 0.48), radius: 0.12, stroke: 0.6pt)
      content((pos.at(0), pos.at(1) + 0.17), text(size: 9.5pt, top))
      content((pos.at(0), pos.at(1) - 0.2), text(size: 9.5pt, bot))
    }
    let arrow(a, b, col: black, dash: none) = line(a, b, stroke: (paint: col, thickness: 0.8pt, dash: dash), mark: (end: "stealth", fill: col, scale: 1.1))
    // (a) the four-cycle
    let (a, b, c, d) = ((0, 3), (5, 3), (5, 0), (0, 0))
    node(a, [Alice], $P^+$); node(b, [Bob], $T^+$); node(c, [Carol], $P^-$); node(d, [Dave], $T^-$)
    arrow((1.05, 3), (3.95, 3), col: blue); content((2.5, 3.28), text(size: 9pt, fill: blue)[0.558])
    arrow((5, 2.42), (5, 0.58), col: orange); content((5.48, 1.5), text(size: 9pt, fill: orange)[0.547])
    arrow((3.95, 0), (1.05, 0), col: blue); content((2.5, -0.28), text(size: 9pt, fill: blue)[0.558])
    arrow((0, 0.58), (0, 2.42), col: orange); content((-0.48, 1.5), text(size: 9pt, fill: orange)[0.547])
    line((1.05, 2.5), (3.95, 0.5), stroke: (paint: gray, thickness: 0.6pt, dash: "dashed"))
    line((1.05, 0.5), (3.95, 2.5), stroke: (paint: gray, thickness: 0.6pt, dash: "dashed"))
    content((2.5, 1.5), box(fill: white, inset: 2pt, text(size: 9pt, fill: gray.darken(40%))[$1/2$]))
    content((2.5, -1.15), text(size: 9.5pt)[(a)])
    // (b) the last zero
    node((10.6, 3), [last zero], $g$, hw: 1.0)
    node((12.9, 0), [time positive], $A^+$, hw: 1.2)
    node((8.3, 0), [time since last zero], $1 - g$, hw: 1.65)
    arrow((11.05, 2.42), (12.5, 0.58), col: blue); content((12.55, 1.6), text(size: 9pt, fill: blue)[$1 - 1/pi$])
    arrow((11.6, 0), (10.05, 0), col: blue); content((10.82, -0.3), text(size: 9pt, fill: blue)[$1 - 1/pi$])
    line((10.15, 2.42), (8.7, 0.58), stroke: (paint: gray, thickness: 0.6pt, dash: "dashed"))
    content((8.95, 1.6), text(size: 9pt, fill: gray.darken(40%))[$1/2$])
    content((10.6, -1.15), text(size: 9.5pt)[(b)])
  }),
  caption: [(a) The cycle among the four arcsine statistics. An arrow from $X$ to $Y$ means that
    $X$ beats $Y$, and its label is $PP(X > Y)$ in the Brownian limit; dashed lines are fair
    games. (b) In the Brownian limit the last zero $g$ beats the time spent positive, which
    beats $1 - g$, although $g$ and $1 - g$ are evenly matched.],
) <fig:cycle>

*Context.* Nontransitive comparisons of random variables go back to Steinhaus and Trybuła
@steinhaus1959 and were popularised by Efron's dice @gardner1970; see @vuksanovic2021 for a
recent account of which cyclic tuples of probabilities can be realised by independent random
variables. Coin tossing has a nontransitive game of its own, due to Penney @penney1969. Two
players each choose a pattern of three tosses, and the pattern that appears first wins.
Whatever the first player chooses, the second has a better reply @gardner1974. Our four
variables differ from these examples in two ways. They were not designed for the purpose, since
fluctuation theory singles them out, and they are identically distributed, so that no player has an advantage that could be read off from a
histogram of scores. The four are dependent, being functions of the same tosses, and
for dependent variables a cycle is not hard to manufacture: a uniformly random cyclic rotation
of $(1,2,3)$ gives three identically distributed variables with
$PP(X_1 < X_2) = PP(X_2 < X_3) = PP(X_3 < X_1) = 2/3$. It is more surprising to find
one among the arcsine laws.

A question of Litt about coin tossing, much discussed in 2024, has a similar flavour. Alice scores
a point for every HH in the sequence, and Bob scores one for every HT. Their expected scores are
equal, but Bob is more likely to win for every $n >= 3$ @segert2024; see also @grimmett2024, and
@janson2025 for other patterns. In that game the two scores have the same mean but different
distributions. Here even the distributions agree.

The joint behaviour of the arcsine-distributed times of Brownian motion has been studied
recently by Hartmann and Majumdar @hartmann2025, who obtained the joint densities of the last
zero with the occupation time and with the time of the maximum, and a Laplace transform for the
pair formed by the occupation time and the time of the maximum. See also @wang2025 for Brownian
motion with resetting and @chen2026 for the Brownian bridge. Those works are concerned with
correlations. The probabilities for the last zero in @thm:zero could in principle be found by integrating
the joint densities of @hartmann2025, but a direct argument is short. We are not aware of any
previous study of the order comparisons considered here.

*Organisation.* @sec:discrete treats the coin-tossing game, @sec:brownian the Brownian limit,
and @sec:zero the last zero. @sec:open collects remarks and open problems, and @sec:lean describes
the parts that are proved in Lean. @app:bounds proves
the numerical bounds for $p_1$ and $p_2$, @app:proof proves @thm:all for $n >= 2500$, and @app:hand proves
by hand that $p_1, p_2 > 1/2$.

// ================================================================ 2
= The coin-tossing game <sec:discrete>

== Equality in law and symmetry

Throughout this section $S_0 = 0$ and $S_k = X_1 + dots.c + X_k$, and $Pp$, $Tp$, $Pm$, $Tm$ are
defined from $S_0, dots, S_n$ as in the introduction.

#proposition(name: [Sparre Andersen])[
  Let $X_1, dots, X_n$ be independent and identically distributed real random variables. Then
  $Pp$ and $Tp$ have the same distribution. If moreover $X_1$ is symmetric, then $Pp$, $Tp$, $Pm$
  and $Tm$ all have the same distribution.
] <prop:sa>

#proof[
  The first statement is Sparre Andersen's equivalence principle @sparre1953; see also
  Section XII.8 of @feller2. Replacing the walk $S$ by $-S$ exchanges $Pp$ with $Pm$ and $Tp$
  with $Tm$, and if $X_1$ is symmetric then $-S$ has the same law as $S$.
]

For continuous symmetric step distributions the common law does not depend on the distribution
of the steps, $PP(Pp = k) = u_k u_(n-k)$ with $u_k = binom(2k, k) 4^(-k)$ @sparre1953 @sparre1954 @feller2. For the
simple random walk the law is slightly different because of ties, but it is the same for all
four statistics, and in every case $Pp / n$ converges in distribution to the arcsine law.

#lemma(name: [Symmetry])[
  Assume that the steps are symmetric. Then
  $ PP(Pp > Tp) = PP(Pm > Tm), quad PP(Tp > Pm) = PP(Tm > Pp), $
  and the same holds with all inequalities reversed. Moreover $PP(Pp > Pm) = PP(Pm > Pp)$ and
  $PP(Tp > Tm) = PP(Tm > Tp)$.
] <lem:sym>

#proof[
  The map $S |-> -S$ preserves the law of the walk and sends $(Pp, Tp, Pm, Tm)$ to
  $(Pm, Tm, Pp, Tp)$.
]

By @lem:sym, the cycle @eq:cycle is equivalent to the two statements $Pp beats Tp$ and
$Tp beats Pm$, and the two diagonal games are always fair.

== Comparing a count with the time of the peak

The next identity explains where the asymmetry comes from. It holds path by path.

#lemma(name: [Peak lemma])[
  Write $T = Tp$. Then
  $ Pp - Tp &= \#{T < k <= n : S_k > 0} - \#{1 <= k <= T : S_k <= 0}, \
    Tp - Pm &= \#{1 <= k <= T : S_k >= 0} - \#{T < k <= n : S_k < 0}. $
] <lem:peak>

#proof[
  Since $T = \#{1 <= k <= T}$, we have
  $Pp - T = \#{k <= T : S_k > 0} + \#{k > T : S_k > 0} - \#{1 <= k <= T}$, which is the first identity. The second
  one follows in the same way from $Pm = \#{k <= T : S_k < 0} + \#{k > T : S_k < 0}$.
]

In words, Alice beats Bob when the walk spends more time positive _after_ its peak than it
spends non-positive _before_ it, and Bob beats Carol when the walk spends more time
non-negative before the peak than negative after it. The peak is above the axis, so the walk needs time
to climb to it and time to come down from it. The time of the descent counts for Alice in the
first game, and the time of the climb counts for Bob in the second. This is only a heuristic
reason why the first player is ahead in each game. The mirror image of the argument, applied at
the trough, suggests $Pm beats Tm$ and $Tm beats Pp$.

#figure(
  placement: auto,
  canvas(length: 0.6cm, {
    import draw: *
    let s = (0, 1, 2, 1, 2, 3, 2, 3, 4, 3, 2, 1, 0, -1, -2, -1, -2, -3, -2, -1, 0)
    line((0, 0), (20.8, 0), stroke: 0.5pt + gray, mark: (end: "stealth", fill: gray))
    line((0, -3.6), (0, 4.7), stroke: 0.5pt + gray, mark: (end: "stealth", fill: gray))
    for k in (5, 10, 15, 20) {
      line((k, -0.12), (k, 0.12), stroke: 0.5pt + gray)
      content((k, -0.5), text(size: 8pt, fill: gray.darken(50%))[#k])
    }
    for y in (-3, -2, -1, 1, 2, 3, 4) {
      line((-0.12, y), (0.12, y), stroke: 0.5pt + gray)
      content((-0.5, y), text(size: 8pt, fill: gray.darken(50%))[#y])
    }
    content((21.1, 0), text(size: 8.5pt)[$k$], anchor: "west")
    content((0, 5.0), text(size: 8.5pt)[$S_k$], anchor: "south")
    line((8, 0), (8, 4), stroke: (paint: gray, thickness: 0.5pt, dash: "dotted"))
    line((17, 0), (17, -3), stroke: (paint: gray, thickness: 0.5pt, dash: "dotted"))
    line(..range(21).map(k => (k, s.at(k))), stroke: 0.7pt + black)
    for k in range(1, 21) {
      let y = s.at(k)
      if y > 0 { circle((k, y), radius: 0.17, fill: blue, stroke: none) }
      else if y < 0 { rect((k - 0.16, y - 0.16), (k + 0.16, y + 0.16), fill: orange, stroke: none) }
      else { circle((k, y), radius: 0.15, fill: white, stroke: 0.6pt + black) }
    }
    content((8, 4.45), text(size: 8.5pt)[$T^+ = 8$])
    content((17, -3.5), text(size: 8.5pt)[$T^- = 17$])
    circle((13.6, 3.9), radius: 0.17, fill: blue, stroke: none)
    content((14.0, 3.9), text(size: 8.5pt)[$S_k > 0$: counted by $P^+ = 11$], anchor: "west")
    rect((13.44, 2.84), (13.76, 3.16), fill: orange, stroke: none)
    content((14.0, 3.0), text(size: 8.5pt)[$S_k < 0$: counted by $P^- = 7$], anchor: "west")
  }),
  caption: [The four statistics on the sequence HHTHHTHHTTTTTTHTTHHH of $n = 20$ tosses. Here
    Alice scores $11$, Bob $8$, Carol $7$ and Dave $17$.],
) <fig:path>

== Three tosses

@tab:three lists the eight sequences of three tosses. The four columns of scores are
permutations of one another, as @prop:sa requires. Alice beats Bob on HHT and HTH and loses only on THH, while Bob beats Carol on four sequences
and loses on three. By symmetry Carol beats Dave two to one and Dave beats Alice four to three.

#figure(
  placement: auto,
  table(
    columns: 9,
    align: center,
    table.hline(stroke: 0.7pt),
    table.header(
      table.cell(rowspan: 2, align: horizon)[tosses],
      table.cell(colspan: 4)[scores], table.cell(colspan: 4)[winner of the game],
      [A: $P_3^+$], [B: $T_3^+$], [C: $P_3^-$], [D: $T_3^-$], [A–B], [B–C], [C–D], [D–A]),
    table.hline(stroke: 0.4pt),
    [HHH], [3], [3], [0], [0], [–], [B], [–], [A],
    [HHT], [3], [2], [0], [0], [A], [B], [–], [A],
    [HTH], [2], [1], [0], [0], [A], [B], [–], [A],
    [HTT], [1], [1], [1], [3], [–], [–], [D], [D],
    [THH], [1], [3], [1], [1], [B], [B], [–], [–],
    [THT], [0], [0], [2], [1], [–], [C], [C], [D],
    [TTH], [0], [0], [3], [2], [–], [C], [C], [D],
    [TTT], [0], [0], [3], [3], [–], [C], [–], [D],
    table.hline(stroke: 0.4pt),
    table.cell(colspan: 5, align: right)[wins of the first-named : wins of the second-named], [2 : 1], [4 : 3], [2 : 1], [4 : 3],
    table.hline(stroke: 0.7pt),
  ),
  caption: [The game with three tosses. A, B, C, D stand for Alice, Bob, Carol and Dave; a dash
    is a tie.],
) <tab:three>

== Exact computation

For larger $n$ the probabilities can be computed exactly. By @lem:peak the outcome of each game
is determined by one count on each side of the first maximum, and conditionally on the time and
height of the first maximum the two sides of the path are independent. This gives a dynamic
programme that treats all $n <= N$ together in $O(N^4)$ operations.

#proposition(breakable: false)[
  For the simple random walk and every $3 <= n <= 2500$,
  $ PP(Pp > Tp) - PP(Pp < Tp) >= 1/16 quad "and" quad PP(Tp > Pm) - PP(Tp < Pm) >= 1/16, $
  with equality exactly at $n = 4, 5, 6$ in the first case and exactly at $n = 4$ in the second. Hence @eq:cycle holds for all these $n$. For $n = 1$
  and $n = 2$ both differences vanish.
] <prop:exact>

#proof[
  The dynamic programme counts paths, so it only adds and multiplies non-negative integers, none
  of which exceeds $2^n$. We ran it for all $n <= 500$ in exact integer arithmetic. This gives the
  cases of equality, and the numbers of wins and losses agree with an enumeration of all $2^n$ paths for
  $n <= 24$.

  For $500 < n <= 2500$ we ran it in double precision, with probabilities in place of counts. We
  kept only the paths whose maximum is at most $420$ and counted all others as losses. By the
  reflection principle and Hoeffding's inequality those have probability at most
  $2 e^(-420^2 \/ (2 n)) < 10^(-14)$. The programme only adds and multiplies non-negative numbers, and no
  result depends on a chain of more than $5n$ rounded operations. So the relative error is
  below $5 n dot 2^(-53) dot 1.01 < 10^(-11)$. With ties counted as one half, the first-named player loses with
  probability at most $0.4464$ in the first game and at most $0.4524$ in the second, for all
  these $n$. Both are below $15\/32$, so the margins exceed $1\/16$. For $n <= 500$ the double-precision values agree with the
  exact ones to a relative error below $10^(-14)$.
]

// exact numbers of paths, divided by 2^n
#let dp = csv("data/exact_counts_500.csv", row-type: dictionary).map(r => {
  let p(key) = float(r.at(key)) / calc.pow(2.0, int(r.n))
  (n: int(r.n), alice_beats_bob: p("A>B"), bob_beats_alice: p("B>A"), bob_beats_carol: p("B>C"), carol_beats_bob: p("C>B"))
})
#let f4(x) = { let s = str(calc.round(x, digits: 4)); let parts = s.split("."); parts.at(0) + "." + (parts.at(1, default: "") + "0000").slice(0, 4) }
#figure(
  placement: auto,
  table(
    columns: 5,
    align: (right, center, center, center, center),
    table.hline(stroke: 0.7pt),
    table.header([$n$], [$PP(Pp > Tp)$], [$PP(Pp < Tp)$], [$PP(Tp > Pm)$], [$PP(Tp < Pm)$]),
    table.hline(stroke: 0.4pt),
    [3], [$2\/8$], [$1\/8$], [$4\/8$], [$3\/8$],
    [4], [$4\/16$], [$3\/16$], [$8\/16$], [$7\/16$],
    [5], [$9\/32$], [$7\/32$], [$17\/32$], [$13\/32$],
    [6], [$18\/64$], [$14\/64$], [$33\/64$], [$27\/64$],
    [8], [$82\/256$], [$64\/256$], [$136\/256$], [$111\/256$],
    [10], [$352\/1024$], [$278\/1024$], [$547\/1024$], [$447\/1024$],
    ..(20, 50, 100, 200, 500).map(n => {
      let r = dp.at(n - 1)
      ([#n], [#f4(r.alice_beats_bob)], [#f4(r.bob_beats_alice)], [#f4(r.bob_beats_carol)], [#f4(r.carol_beats_bob)])
    }).flatten(),
    table.hline(stroke: 0.4pt),
    [$oo$], [0.5582], [0.4418], [0.5472], [0.4528],
    table.hline(stroke: 0.7pt),
  ),
  caption: [Win and loss probabilities for the simple random walk. The remaining probability in
    each game is that of a tie, which vanishes as $n -> oo$. The last row is the Brownian limit
    of @thm:limit.],
) <tab:exact>

#let panel(wincol, losecol, plim, lab-win, lab-lose, ttl, col, at-win, at-lose) = canvas(length: 1cm, {
  import draw: *
  let (w, h) = (5.4, 4.0)
  let (lo, hi) = (calc.ln(3), calc.ln(500))
  let xx(n) = w * (calc.ln(n) - lo) / (hi - lo)
  let yy(p) = h * (p - 0.1) / 0.5
  for p in (0.1, 0.2, 0.3, 0.4, 0.5, 0.6) {
    line((0, yy(p)), (w, yy(p)), stroke: 0.3pt + gray.lighten(50%))
    content((-0.12, yy(p)), text(size: 7.5pt)[#p], anchor: "east")
  }
  for n in (3, 10, 30, 100, 500) {
    line((xx(n), 0), (xx(n), -0.08), stroke: 0.5pt)
    content((xx(n), -0.3), text(size: 7.5pt)[#n])
  }
  line((0, 0), (w, 0), stroke: 0.5pt); line((0, 0), (0, h), stroke: 0.5pt)
  content((w / 2, -0.75), text(size: 8.5pt)[$n$])
  content((w / 2, h + 0.3), text(size: 9pt, ttl))
  for (p, t) in ((plim, lab-win), (1 - plim, lab-lose)) {
    line((0, yy(p)), (w + 0.1, yy(p)), stroke: (paint: col, thickness: 0.5pt, dash: "dotted"))
  }
  content((w + 0.15, yy(plim) + 0.02), text(size: 7.5pt, fill: col)[#calc.round(plim, digits: 3)], anchor: "west")
  content((w + 0.15, yy(1 - plim) - 0.02), text(size: 7.5pt, fill: col)[#calc.round(1 - plim, digits: 3)], anchor: "west")
  let rows = dp.filter(r => r.n >= 3)
  line(..rows.map(r => (xx(r.n), yy(r.at(wincol)))), stroke: 0.9pt + col)
  line(..rows.map(r => (xx(r.n), yy(r.at(losecol)))), stroke: (paint: col, thickness: 0.9pt, dash: "dashed"))
  content((xx(at-win.at(0)), yy(at-win.at(1))), box(fill: white, inset: 1.5pt, text(size: 8pt, fill: col, lab-win)))
  content((xx(at-lose.at(0)), yy(at-lose.at(1))), box(fill: white, inset: 1.5pt, text(size: 8pt, fill: col, lab-lose)))
})
#figure(
  placement: auto,
  grid(columns: 2, column-gutter: 1.1em,
    panel("alice_beats_bob", "bob_beats_alice", 0.5582, $PP(Pp > Tp)$, $PP(Pp < Tp)$, [Alice against Bob], blue, (60, 0.512), (90, 0.345)),
    panel("bob_beats_carol", "carol_beats_bob", 0.5472, $PP(Tp > Pm)$, $PP(Tp < Pm)$, [Bob against Carol], orange, (30, 0.505), (30, 0.4)),
  ),
  caption: [Exact win (solid) and loss (dashed) probabilities for the simple random walk,
    $3 <= n <= 500$, on a logarithmic scale in $n$. Dotted lines mark the Brownian limits.],
) <fig:exact>

@tab:exact and @fig:exact show the probabilities. The gap between winning and losing stays open
for every $n$.

#theorem[
  For the simple random walk and every $n >= 3$, $Pp beats Tp beats Pm beats Tm beats Pp$, and
  $PP(X > Y) - PP(Y > X) >= 1/16$ on every edge $X beats Y$ of the cycle. Equality holds exactly at $n = 4, 5, 6$ for
  $Pp beats Tp$ and $Pm beats Tm$, and exactly at $n = 4$ for $Tp beats Pm$ and $Tm beats Pp$.
] <thm:all>

#proof[
  By @lem:sym it suffices to consider the first two games. For $3 <= n <= 2500$ the claim is
  @prop:exact. As $n -> oo$ the probabilities converge to the
  Brownian ones, whose margins are $2 p_1 - 1 > 0.11$ and $2 p_2 - 1 > 0.09$ (@thm:limit and @cor:walk), and @prop:rate in
  @app:proof bounds the distance to the limit for every $n >= 2500$. The bound is small enough to keep
  the margins above $1/16$.
]

Both halves of the proof need a computer. In the first we compute probabilities. In the second we bound a
contour integral in floating-point arithmetic, with rigorous bounds for the rounding errors, and
@sec:trust says what has to be trusted there. We have not checked the proof with a proof assistant.

For all sufficiently large $n$ the cycle can be proved without a computer. It follows from
@cor:walk and the inequalities $p_1, p_2 > 1/2$, which are proved by hand in @app:hand. This argument
gives no explicit threshold for $n$.

// ================================================================ 3
= The Brownian limit <sec:brownian>

== Statement

Let $B = (B_s)_(0 <= s <= 1)$ be a standard Brownian motion and define
$ Ap = integral_0^1 ind{B_s > 0} dif s, quad quad Am = integral_0^1 ind{B_s < 0} dif s, $
the times spent positive and negative, and let $tp$ and $tm$ be the times in $[0,1]$ at which
$B$ attains its maximum and its minimum; almost surely these times are unique and
$Am = 1 - Ap$. Each
of $Ap$, $Am$, $tp$, $tm$ has the arcsine law @levy1939. For $x, v > 0$ and $omega > 1$ put
$ K_1(x, v) &= (v^2 sinh x) / ((1 + v^2)(cosh^2 x + v^2 sinh^2 x)), &quad
  R_1(x, omega) &= (omega sinh omega x + cosh omega x - 1 + omega^2) / (omega (omega cosh omega x + sinh omega x)), \
  K_2(x, v) &= (v^2 (cosh x - 1) + cosh x) / ((1 + v^2)(cosh^2 x + v^2 sinh^2 x)), &quad
  R_2(x, omega) &= omega / (omega cosh omega x + sinh omega x), $
and
$ I_j = integral_0^oo integral_0^oo K_j (x, v) thin R_j (x, sqrt(2 + v^2)) dif v dif x, quad j = 1, 2. $ <eq:I>

#theorem[
  We have
  $ PP(Ap > tp) &= PP(Am > tm) = p_1 := 1 - 2/pi I_1, \
    PP(tp > Am) &= PP(tm > Ap) = p_2 := 1 - 2/pi I_2, $
  and
  $ 0.5573 < p_1 < 0.5591, quad 0.5464 < p_2 < 0.5479. $ <eq:enclosure>
  The events ${Ap = tp}$ and ${tp = Am}$ have probability zero, and
  $PP(Ap > Am) = PP(tp > tm) = 1/2$. In particular
  $ Ap beats tp beats Am beats tm beats Ap . $
] <thm:limit>

Numerical quadrature gives $p_1 = 0.558226 dots$ and $p_2 = 0.547154 dots$, inside the
intervals @eq:enclosure. We do not know whether $p_1$ and $p_2$ have closed forms.

#corollary(breakable: false)[
  For the simple random walk, as $n -> oo$,
  $ PP(Pp > Tp) &-> p_1, & quad PP(Pp < Tp) &-> 1 - p_1, \
    PP(Tp > Pm) &-> p_2, & quad PP(Tp < Pm) &-> 1 - p_2 . $
  Consequently the cycle @eq:cycle holds for all sufficiently large $n$. The same is true for
  every random walk whose steps are independent, identically distributed and symmetric with
  finite non-zero variance.
] <cor:walk>

For the simple random walk @app:proof makes the convergence quantitative: for $n >= 2500$ the
probabilities of losing, with ties counted as one half, differ from $1 - p_1$ and $1 - p_2$ by at
most $0.0180$ and $0.0136$ (@prop:rate).

The proof of @thm:limit occupies the rest of this section. The idea is to look at the Brownian
path at an independent exponential time, where it splits at its maximum into two independent
pieces with a simple description, and then to compare one occupation time from each piece.

== Reduction to an exponential time

For $t > 0$ let $Ap_t$, $Am_t$, $tp_t$ be the analogues of $Ap$, $Am$, $tp$ for the path on
$[0, t]$. By Brownian scaling $(Ap_t, Am_t, tp_t)$ has the same law as $t (Ap, Am, tp)$, so
that $PP(Ap_t > tp_t) = PP(Ap > tp)$ for every $t > 0$, and likewise for the other events of
@thm:limit. Let $theta$ be an exponential random variable with mean $2$, independent of $B$.
Integrating over $t$,
$ PP(Ap > tp) = PP(Ap_theta > tp_theta), quad PP(tp > Am) = PP(tp_theta > Am_theta), $ <eq:exptime>
and the same holds with $>$ replaced by $=$.

== Splitting at the maximum

Write $tau = tp_theta$ and $M = B_tau = max_(s <= theta) B_s$. We describe the path before and
after $tau$, the second piece being read backwards from time $theta$.

#lemma(name: [Decomposition at the maximum])[
  Let $xi = M$ and $eta = M - B_theta$, and define
  $ Y^1_s = B_s quad (0 <= s <= tau), quad quad Y^2_s = B_(theta - s) quad (0 <= s <= theta - tau). $
  Then $xi$ and $eta$ are independent exponential random variables with mean $1$. Conditionally
  on $(xi, eta) = (x, y)$, the processes $Y^1$ and $Y^2$ are independent, $Y^1$ is a Brownian
  motion with drift $1$ started at $0$ and stopped when it first hits $x$, and $Y^2$ is a
  Brownian motion with drift $1$ started at $x - y$ and stopped when it first hits $x$.
] <lem:split>

#proof[
  This is classical; see Williams @williams1974 and, for the independence of the two pieces,
  Greenwood and Pitman @greenwood1980 or Chapter VI of @bertoin1996. We recall the argument for
  the law of $(xi, Y^1)$. Let $T_a$ be the first hitting time of $a > 0$ by $B$. On
  ${T_a < theta}$, by the strong Markov property and the lack of memory of $theta$, the path
  after $T_a$ and the remaining lifetime $theta - T_a$ are a fresh Brownian motion and a fresh
  exponential time, independent of the path up to $T_a$. Hence, for $epsilon > 0$, an integer
  $k >= 0$ and a bounded functional $F$ of the path stopped at $T_(k epsilon)$,
  $ EE[F; k epsilon <= M < (k+1) epsilon] = EE[F e^(-T_(k epsilon) \/ 2)] thin PP(T_epsilon > theta)
    = e^(-k epsilon)(1 - e^(-epsilon)) thin EE^((1))[F], $
  where $EE^((1))$ refers to Brownian motion with drift $1$. The last step is the
  Cameron–Martin formula: on paths stopped at $T_a$, the law of Brownian motion with drift $1$
  has density $exp(B_(T_a) - T_a/2) = e^a e^(-T_a/2)$ with respect to Wiener measure. Letting
  $epsilon -> 0$ shows that $xi$ is exponential with mean $1$ and that, given $xi = x$, the
  path up to $tau = T_xi$ is a Brownian motion with drift $1$ stopped at $x$.

  For the second piece, note that $tilde(B)_s = B_(theta - s) - B_theta$, $0 <= s <= theta$,
  is again a Brownian motion run for an independent exponential time, by time reversal and
  symmetry. Its maximum is $eta$, attained at time $theta - tau$, and its path before the
  maximum is $Y^2 - B_theta$. The first part applied to $tilde(B)$ gives the law of
  $(eta, Y^2 - B_theta)$, and $B_theta = xi - eta$. Finally $(xi, Y^1)$ is a function of the
  path of $B$ before $tau$ and $(eta, Y^2 - B_theta)$ a function of the increments of $B$
  after $tau$, and these are independent.
]

Let $P_i$ and $N_i$ denote the total times that $Y^i$ spends in $(0, oo)$ and in $(-oo, 0)$,
for $i = 1, 2$. Since the zero set of $B$ has Lebesgue measure zero, the continuous analogue
of @lem:peak reads, almost surely,
$ Ap_theta - tp_theta = P_2 - N_1, quad quad tp_theta - Am_theta = P_1 - N_2 . $ <eq:peakcont>
By @lem:split, $N_1$ and $P_2$ are conditionally independent given $xi$, and so are $P_1$ and
$N_2$.

== Occupation times of Brownian motion with drift

#lemma[
  Let $x > 0$, $z <= x$, and let $Y$ be a Brownian motion with drift $1$ started at $z$ and
  stopped at its first hitting time $T_x$ of $x$. Let $P$ and $N$ be the times it spends in
  $(0, oo)$ and in $(-oo, 0)$. For $a, b >= 0$ put $omega = sqrt(1 + 2a)$,
  $sigma = sqrt(1 + 2b)$ and $D = cosh omega x + (sigma / omega) sinh omega x$. Then
  $ EE_z [e^(-a P - b N)] = cases(
      e^x e^((sigma - 1) z) \/ D & "if" z <= 0,
      e^(x - z) (cosh omega z + (sigma \/ omega) sinh omega z) \/ D quad & "if" 0 <= z <= x. ) $
] <lem:fk>

#proof[
  Call the right-hand side $u(z)$. It is bounded on $(-oo, x]$, continuously differentiable,
  equal to $1$ at $z = x$, and it solves $u''\/2 + u' = a u$ on $(0, x)$ and
  $u''\/2 + u' = b u$ on $(-oo, 0)$. By Itô's formula
  $u(Y_t) exp(-integral_0^t (a ind{Y_s > 0} + b ind{Y_s < 0}) dif s)$ is a bounded martingale up
  to $T_x$, which is finite almost surely, and the claim follows by optional stopping.
]

#corollary[
  Conditionally on $xi = x$, with $omega = sqrt(1 + 2a)$ and $sigma = sqrt(1 + 2b)$,
  $ EE[e^(-b N_1)] &= e^x / (cosh x + sigma sinh x), &quad EE[e^(-a P_1)] &= e^x R_2(x, omega), \
    EE[e^(-b N_2)] &= (sinh x + sigma (cosh x - 1) + 1/sigma) / (cosh x + sigma sinh x), &quad EE[e^(-a P_2)] &= R_1(x, omega). $
] <cor:transforms>

#proof[
  The formulas for $N_1$ and $P_1$ are @lem:fk with $z = 0$. For $N_2$ and $P_2$ we integrate
  the formula of @lem:fk at $z = x - y$ against the density $e^(-y)$ of $eta$, over $0 < y <= x$
  and $y > x$ separately.
]

== The negative times are mixtures of exponentials

#lemma(breakable: false)[
  Conditionally on $xi = x$, for every $t >= 0$,
  $ PP(N_1 > t) &= 2/pi e^x integral_0^oo K_1(x, v) thin e^(-(1 + v^2) t \/ 2) dif v, \
    PP(N_2 > t) &= 2/pi integral_0^oo K_2(x, v) thin e^(-(1 + v^2) t \/ 2) dif v . $
  In particular the conditional law of $N_1$ has no atoms, and that of $N_2$ has no atoms other
  than at $0$.
] <lem:mix>

#proof[
  Let $G(t)$ be the right-hand side of the first formula. It is continuous and decreases to
  $0$, so $-upright(d) G$ is a positive measure on $(0, oo)$. For $b >= 0$ and $sigma = sqrt(1 + 2b)$,
  since #box[$(1 + v^2)/2 + b$] $= (v^2 + sigma^2)/2$,
  $ integral_0^oo e^(-b t) (-upright(d) G(t))
    = 2/pi e^x integral_0^oo (v^2 sinh x) / ((cosh^2 x + v^2 sinh^2 x)(v^2 + sigma^2)) dif v
    = e^x / (cosh x + sigma sinh x), $
  by the elementary integral
  $integral_0^oo v^2 dif v / ((v^2 + alpha^2)(v^2 + beta^2)) = pi / (2 (alpha + beta))$ with
  $alpha = coth x$ and $beta = sigma$. By @cor:transforms this is the Laplace transform of
  $N_1$, so $-upright(d) G$ is the law of $N_1$ and $G(t) = PP(N_1 > t)$. For $N_2$ the same
  computation, using also
  $integral_0^oo dif v / ((v^2 + alpha^2)(v^2 + beta^2)) = pi / (2 alpha beta (alpha + beta))$,
  gives the transform
  $ ((cosh x - 1) / (sinh x) + 1/sigma) / (cosh x + sigma sinh x)
    = EE[e^(-b N_2)] - tanh(x/2), $
  and $tanh(x/2) = lim_(b -> oo) EE[e^(-b N_2)] = PP(N_2 = 0)$.
]

== Proof of @thm:limit

By @eq:exptime and @eq:peakcont, $1 - p_1 = PP(N_1 >= P_2)$. Condition on $xi = x$. Then $N_1$
and $P_2$ are independent and $N_1$ has no atoms, so by @lem:mix, Fubini's theorem and
@cor:transforms with $a = (1 + v^2)/2$, that is $omega = sqrt(2 + v^2)$,
$ PP(N_1 >= P_2 | xi = x) &= 2/pi e^x integral_0^oo K_1(x, v) thin EE[e^(-(1 + v^2) P_2 \/ 2) | xi = x] dif v \
  &= 2/pi e^x integral_0^oo K_1(x, v) thin R_1(x, sqrt(2 + v^2)) dif v . $
Integrating against the density $e^(-x)$ of $xi$ gives $1 - p_1 = (2/pi) I_1$. In the same
way $1 - p_2 = PP(N_2 >= P_1)$; here $P_1 > 0$ almost surely and $N_2$ has no atoms in
$(0, oo)$, so
$ PP(N_2 >= P_1 | xi = x) = 2/pi integral_0^oo K_2(x, v) thin e^x R_2(x, sqrt(2 + v^2)) dif v, $
and integrating against $e^(-x)$ gives $1 - p_2 = (2/pi) I_2$. The same argument shows that
$PP(N_1 = P_2) = PP(N_2 = P_1) = 0$, hence $PP(Ap = tp) = PP(tp = Am) = 0$.

The statements about $Am$ and $tm$ follow from the symmetry $B |-> -B$, which exchanges $Ap$
with $Am$ and $tp$ with $tm$. The same symmetry gives $PP(tp > tm) = 1/2$, and
$PP(Ap > Am) = PP(Ap > 1/2) = 1/2$ because the arcsine law is symmetric about $1/2$. The
bounds @eq:enclosure are proved in @app:bounds. The cycle needs only $p_1, p_2 > 1/2$, and
@app:hand proves this without a computer. #h(1fr) $square$

== Proof of @cor:walk

Let $B^((n))_t = S_(floor(n t)) / sqrt(n)$ for $0 <= t <= 1$. By Donsker's theorem
$B^((n))$ converges in distribution to $B$ in the Skorokhod space $D[0,1]$ @billingsley1999.
The maps $f |-> "Leb"{t : f(t) > 0}$, $f |-> "Leb"{t : f(t) < 0}$ and
$f |-> inf{t : f(t) = sup f}$ are continuous at every continuous $f$ whose zero set has
Lebesgue measure zero and whose maximum is attained at a unique time, and almost every Brownian
path has these properties; this is the standard route from Brownian motion to the arcsine laws
for random walks (see Chapter 5 of @morters2010). For the step function $B^((n))$ these three
functionals equal $(Pp - ind{S_n > 0})/n$, $(Pm - ind{S_n < 0})/n$ and #box[$Tp / n$]. Hence
$(Pp, Tp, Pm) / n$ converges in distribution to $(Ap, tp, Am)$. Since
$PP(Ap = tp) = PP(tp = Am) = 0$ by @thm:limit, the portmanteau theorem gives the four limits.
The argument uses only Donsker's theorem, so it applies to every random walk with centred
steps of finite non-zero variance, and for symmetric steps @prop:sa and @lem:sym complete the
cycle. #h(1fr) $square$

// ================================================================ 4
= The last zero <sec:zero>

Let $g = sup{s <= 1 : B_s = 0}$ be the last zero of the Brownian motion before time $1$. It is
a third classical functional with the arcsine law @levy1939. Against the four statistics of
the cycle it is the stronger player, and the winning probabilities are explicit.

#theorem[
  We have
  $ PP(g > Ap) &= PP(g > Am) = 1 - 1/pi approx 0.6817, \
    PP(g > tp) &= PP(g > tm) = 2 - 2 log 2 approx 0.6137 . $
  Moreover $PP(Ap > 1 - g) = PP(Am > 1 - g) = 1 - 1/pi$, while $PP(g > 1 - g) = 1/2$.
] <thm:zero>

Thus $g beats Ap beats 1 - g$, each time with probability $1 - 1/pi$, although $g$ and $1 - g$,
the time elapsed since the last zero, are evenly matched (@fig:cycle (b)). The second of these
two variables is a deterministic function of the first.

#proof[
  _Time spent positive._ Conditionally on $g$, the rescaled path $(B_(u g) / sqrt(g))_(0 <= u <= 1)$
  is a standard Brownian bridge, independent of $g$ and of the sign of $B_1$, which is $plus.minus 1$ with
  probability $1/2$ each (see Chapter XII of @revuzyor1999). The time spent positive by a Brownian
  bridge is uniform on $[0,1]$ @levy1939. Hence $Ap = g V + (1 - g) ind{B_1 > 0}$ with $V$
  uniform and independent of $(g, "sgn" B_1)$. On ${B_1 < 0}$ we get $Ap = g V < g$. On
  ${B_1 > 0}$, $Ap > g$ if and only if $V > 2 - 1/g$, which has conditional probability $1$
  if $g <= 1/2$ and $1/g - 1$ otherwise. Since $g$ has density $1/(pi sqrt(s(1-s)))$,
  $ PP(Ap > g | B_1 > 0) = 1/2 + 1/pi integral_(1\/2)^1 (1 - s)^(1\/2) s^(-3\/2) dif s
    = 1/2 + 1/pi (2 - pi/2) = 2/pi, $
  where the integral is evaluated with $s = cos^2 phi$. Therefore $PP(Ap > g) = 1/pi$. The
  statement for $Am$ follows from $B |-> -B$, which leaves $g$ unchanged. Finally
  $PP(Ap > 1 - g) = PP(g > Am)$ since $Am = 1 - Ap$, and $PP(g > 1 - g) = PP(g > 1/2) = 1/2$.

  _Time of the maximum._ The event ${tp_t > g_t}$ is invariant under Brownian scaling, so as in
  @eq:exptime it suffices to compute its probability at the exponential time $theta$. In the
  notation of @lem:split, $tp_theta > g_theta$ means that $B$ has no zero after $tau$, that is,
  that $Y^2$ does not hit $0$. This requires $z = xi - eta > 0$, and a Brownian motion with
  drift $1$ started at $z in (0, x)$ hits $x$ before $0$ with probability
  $(1 - e^(-2z)) / (1 - e^(-2x))$. Hence
  $ PP(tp > g) = integral_0^oo e^(-x) integral_0^x e^(-y) (1 - e^(-2(x - y))) / (1 - e^(-2x)) dif y dif x
    = integral_0^oo e^(-x) tanh(x/2) dif x = 2 log 2 - 1, $
  where the inner integral equals $(1 - e^(-x))^2 / (1 - e^(-2x)) = tanh(x/2)$ and the last
  one is computed with the substitution $u = e^(-x)$. Again $B |-> -B$ gives the statement for
  $tm$.
]

@tab:limit summarises all the pairwise comparisons among $Ap$, $tp$, $Am$, $tm$, $g$ and
$1 - g$. The only entries not covered by Theorems @thm:limit[] and @thm:zero[] are those
comparing $1 - g$ with $tp$ and $tm$, for which we only have a simulation.

#figure(
  placement: auto,
  table(
    columns: 7,
    align: (left, center, center, center, center, center, center),
    table.hline(stroke: 0.7pt),
    table.header([], [$Ap$], [$tp$], [$Am$], [$tm$], [$g$], [$1 - g$]),
    table.hline(stroke: 0.4pt),
    [$Ap$], [—], [*0.558*], [0.500], [0.453], [0.318], [*0.682*],
    [$tp$], [0.442], [—], [*0.547*], [0.500], [0.386], [*0.54*#super[∗]],
    [$Am$], [0.500], [0.453], [—], [*0.558*], [0.318], [*0.682*],
    [$tm$], [*0.547*], [0.500], [0.442], [—], [0.386], [*0.54*#super[∗]],
    [$g$], [*0.682*], [*0.614*], [*0.682*], [*0.614*], [—], [0.500],
    [$1 - g$], [0.318], [0.46#super[∗]], [0.318], [0.46#super[∗]], [0.500], [—],
    table.hline(stroke: 0.7pt),
  ),
  caption: [Brownian limit: the probability that the row statistic exceeds the column
    statistic. Bold entries are wins. Here $0.558 approx p_1$, $0.547 approx p_2$,
    $0.682 approx 1 - 1/pi$ and $0.614 approx 2 - 2 log 2$. Entries marked #super[∗] are Monte
    Carlo estimates.],
) <tab:limit>

// ================================================================ 5
= Remarks and open problems <sec:open>

*A combinatorial proof.* Our proof of @thm:all compares numbers and does not explain why the
first-named player is ahead for every single $n$, and a combinatorial proof would be more
satisfying. Without a computer we can prove the cycle only for sufficiently large $n$ (@app:hand). Sparre Andersen's theorem has bijective proofs,
in which a rearrangement of the steps turns $Pp$ into $Tp$, and @lem:peak reduces each game to
a comparison of one count on each side of the peak. We do not know how to turn either
observation into an injection from the losing paths into the winning ones. The classical
rearrangement, which takes the steps $X_k$ with $S_k > 0$ in decreasing order of $k$ and then
the other steps in increasing order of $k$, turns $Pp$ into $Tp$ but is not such an injection.
For $n = 5$ Alice loses on the path with the steps $-+++-$, where $P_5^+ = 3 < T_5^+ = 4$, and
its image $-++-+$ has $P_5^+ = 2 < T_5^+ = 3$, so she loses there too.

Since $Pp$ and $Tp$ have the same law, they have the same mean. So wherever Alice beats Bob,
her average margin when she wins is smaller than her average margin when she loses: she wins more
often, but by less. The computations suggest that the wins outnumber the losses even when the
smaller of the two scores is fixed. Counting paths of length $n$, we found
$ \#{Tp = v < Pp} & >= \#{Pp = v < Tp}, \
  \#{Pm = v < Tp} & >= \#{Tp = v < Pm} $ <eq:refined>
for every $v$ and every $n <= 120$, in exact integer arithmetic: among the games in which the
smaller score is $v$, the first-named player wins at least as often as they lose. Is
@eq:refined true for every $n$? A proof would give, after summation over $v$, the weak form
$PP(X > Y) >= PP(Y > X)$ of @thm:all for every $n$ without a computer. The first inequality in @eq:refined holds
for every $v$ if and only if there is a bijection $f$ of the set of paths with
$T_n^+ compose f = Pp$ that maps every path on which Alice loses to a path on which she wins:
such an $f$ maps ${Pp = v < Tp}$ into ${Tp = v < Pp}$, and conversely a bijection from
${Pp = v}$ onto ${Tp = v}$ with this property can be chosen for each $v$ separately. The same
holds for the second inequality and the pair $(Tp, Pm)$. So @eq:refined is a precise form of
the injection asked for above: a rearrangement of Sparre Andersen type after which a loss is
always followed by a win.

*Closed forms.* The constants of @thm:zero are elementary, while $p_1$ and $p_2$ are given by
the double integrals @eq:I. Is there a closed form for either of them? The Laplace transform of
the joint law of the occupation time and the time of the maximum found in @hartmann2025 has the
same structure as @cor:transforms and is described there as very hard to invert, but the
probabilities $p_1$ and $p_2$ only require this joint law on a half-plane.

*Universality.* For walks with continuous symmetric steps the common law of the four
statistics does not depend on the step distribution, but their joint law does. For $n = 2$ one
checks directly that $PP(T_2^+ > P_2^-) = 1/2$ and $PP(T_2^+ < P_2^-) = 3/8$ for every such
walk, while Alice and Bob are evenly matched. For $n >= 3$ the probabilities depend on the
distribution, and @tab:universal reports a simulation for four step distributions, two of them
with infinite variance. In every case the first-named player wins more often than they lose,
so the cycle is present. Is @eq:cycle true for every $n >= 3$
and every symmetric step distribution other than the constant $0$?

The two games react differently when the hypotheses are weakened. For Alice against Bob
neither the symmetry nor the independence of the steps seems to matter. We drew $3000$
vectors $x$ of $3 <= n <= 8$ real numbers at random, and for each of them counted the $n!$
walks whose steps are the entries of $x$ in some order. In every case Alice won at least as
often as she lost. If this is true for every $x$, then $PP(Pp > Tp) >= PP(Pp < Tp)$ for every
walk with exchangeable steps, symmetric or not. The corresponding statement for Bob against
Carol is false. Let $x = (-16, -9, -31, -6, 61, -7, -40)$, and let the steps of the walk be
the entries of $x$ in uniformly random order with probability $1\/2$, and the entries of
$-x$ in uniformly random order otherwise. This walk has exchangeable steps and the same law
as its negative. Bob loses on all $5040$ orderings of $x$, and on the orderings of $-x$ he
wins $5016$ times and ties $24$ times, so
$PP(T_7^+ > P_7^-) = 5016\/10080 < 5040\/10080 = PP(T_7^+ < P_7^-)$ and Carol beats Bob.
A proof that Bob beats Carol must therefore use the independence of the steps; their
symmetry is not enough.

For steps in the domain of attraction of a symmetric
stable law of index $alpha < 2$ the limits of the two winning probabilities differ from $p_1$
and $p_2$; for Cauchy steps the simulation gives shares of approximately $0.527$ and $0.568$ at
$n = 10^4$. We do not know these limits as functions of $alpha$.

#figure(
  placement: auto,
  table(
    columns: 7,
    align: (left, center, center, center, center, center, center),
    table.hline(stroke: 0.7pt),
    table.header(
      table.cell(rowspan: 2, align: horizon)[step distribution],
      table.cell(colspan: 3)[Alice against Bob], table.cell(colspan: 3)[Bob against Carol],
      [$n = 3$], [$n = 10$], [$n = 30$], [$n = 3$], [$n = 10$], [$n = 30$]),
    table.hline(stroke: 0.4pt),
    [Gaussian], [0.519], [0.541], [0.548], [0.560], [0.551], [0.548],
    [uniform on $[-1, 1]$], [0.526], [0.545], [0.551], [0.558], [0.549], [0.548],
    [Cauchy], [0.510], [0.521], [0.524], [0.563], [0.567], [0.568],
    [$plus.minus U^(-2)$, $U$ uniform on $(0,1)$], [0.510], [0.512], [0.511], [0.563], [0.574], [0.577],
    table.hline(stroke: 0.7pt),
  ),
  caption: [Share of the decisive games won by the first-named player, that is
    $PP(X > Y) / PP(X != Y)$, for random walks with continuous symmetric steps. Monte Carlo
    with $2.4 times 10^7$ walks per entry; the standard error is about $10^(-4)$.],
) <tab:universal>

*Other families.* The phenomenon is not special to the arcsine law. By Lévy's theorem the
maximum $M_1$ of the Brownian motion on $[0,1]$, its local time $L_1$ at zero and its final
absolute value $|B_1|$ all have the law of $|B_1|$. The reflection principle gives
$PP(M_1 > |B_1|) = 2/3$, and Lévy's identity $(M - B, M) =^d (|B|, L)$ gives
$PP(L_1 > |B_1|) = PP(B_1 > 0) = 1/2$. At an independent exponential time the excursions of $B$
away from $0$ form a Poisson process in the local time (Chapter XII of @revuzyor1999), and this gives
$ PP(L_1 > M_1) = 1/2 integral_0^oo (1 + tanh l/2) e^(-l (1 + coth l) \/ 2) dif l approx 0.5721 . $
So $L_1$ beats $M_1$, which beats $|B_1|$ two to one, and yet $|B_1|$ holds its own against $L_1$.

// ================================================================ 6
= Lean proofs <sec:lean>

Parts of this paper are proved in Lean 4 with Mathlib. The code is in the paper's repository, at
#align(center, block(above: 0.8em, below: 0.8em, text(size: 9.5pt, link("https://github.com/storopoli/papers/tree/main/2026-12-20-arcsine-rock-paper-scissors-49783446/ArcsineCycle")[`https://github.com/storopoli/papers/tree/main/` \ `2026-12-20-arcsine-rock-paper-scissors-49783446/ArcsineCycle`])))
The README there lists the main theorems and what is not formalised. Lean checks the following.

- @lem:sym for coin tossing and @lem:peak, for every $n$, and the cycle with margin at least $1/16$ for $3 <= n <= 18$. The cases $n >= 13$ use compiled evaluation, so there one also has to trust the Lean compiler.
- The bounds of @app:hand. The formal statement starts from the formulas for $K_j$ and $R_j$ in @sec:brownian. It says that the functions $K_j (x, v) thin R_j (x, sqrt(2 + v^2))$ are integrable on $(0, oo)^2$, that $I_1 <= 0.774$ and $I_2 <= 0.7827$, and that $1 - (2\/pi) I_1 > 0.507$ and $1 - (2\/pi) I_2 > 0.501$.
- The algebra and several of the elementary integrals behind @lem:fk, @cor:transforms, @lem:mix and @thm:zero, and the counterexample with exchangeable steps in @sec:open.

@thm:all for all $n >= 3$, the enclosures of @app:bounds, and the probabilistic parts of @thm:limit, @cor:walk and @thm:zero
are not formalised. In particular, Lean does not check that $p_1$ and $p_2$ are the probabilities in
the Brownian limit.

// ================================================================ appendices
#counter(heading).update(0)
#set heading(numbering: "A.1", supplement: [Appendix])

= Bounds for $I_1$ and $I_2$ <app:bounds>

We bound the integrals @eq:I from above and below by Riemann sums in which, on each cell of a
grid, every factor of the integrand is replaced by its maximum or its minimum over the cell.
This requires each factor to be monotone in each variable.

*The integral $I_2$.* The numerator $v^2 (cosh x - 1) + cosh x$ and the two factors
$1 + v^2$ and $cosh^2 x + v^2 sinh^2 x$ of the denominator of $K_2$ are increasing in $x$ and
in $v$. The function $R_2(x, omega) = (cosh omega x + omega^(-1) sinh omega x)^(-1)$ is
decreasing in $x$ and in $omega$, since
$partial_omega (cosh omega x + omega^(-1) sinh omega x) = x sinh omega x + (omega x cosh omega x - sinh omega x)/omega^2 >= 0$.
Hence on a cell $[x_0, x_1] times [v_0, v_1]$ the integrand of $I_2$ is at most
$ (v_1^2 (cosh x_1 - 1) + cosh x_1) / ((1 + v_0^2)(cosh^2 x_0 + v_0^2 sinh^2 x_0)) thin R_2(x_0, sqrt(2 + v_0^2)), $
and at least the same expression with the indices $0$ and $1$ exchanged.

*The integral $I_1$.* Here we first substitute $w = v tanh x$, which removes a boundary layer
near $x = 0$:
$ I_1 = integral_0^oo integral_0^oo w^2 / ((tanh^2 x + w^2)(1 + w^2) cosh x) thin
  R_1(x, sqrt(2 + w^2 / (tanh^2 x))) dif w dif x . $
The factor $w^2 / (tanh^2 x + w^2)$ is increasing in $w$ and decreasing in $x$, and
$1/(1 + w^2)$ and $1\/cosh x$ are decreasing. By @cor:transforms, $R_1(x, omega)$ is a Laplace
transform evaluated at $a = (omega^2 - 1)/2$, so it is decreasing in $omega$ and at most $1$.
It is also decreasing in $x$: writing $X = omega x$ and $R_1 = cal(N) / cal(D)$ with
$cal(N) = omega sinh X + cosh X - 1 + omega^2$ and $cal(D) = omega(omega cosh X + sinh X)$, one
finds
$ cal(N)' cal(D) - cal(N) cal(D)' = omega (omega^2 - 1)(1 - omega sinh X - cosh X) <= 0 . $
Since $omega = sqrt(2 + w^2 / (tanh^2 x))$ is increasing in $w$ and decreasing in $x$, on a cell
$[x_0, x_1] times [w_0, w_1]$ the integrand is at most
$ w_1^2 / (tanh^2 x_0 + w_1^2) dot 1 / (1 + w_0^2) dot 1 / (cosh x_0) dot
  R_1(x_0, sqrt(2 + w_0^2 / (tanh^2 x_1))), $
and at least the expression obtained by exchanging the indices $0$ and $1$.

*Tails.* The lower bounds simply discard the part of the domain outside the grid. For the
upper bounds we use $R_1 <= 1$, so that the integrand of $I_1$ is at most
#box[$1/((1 + w^2) cosh x)$], and $K_2 <= 1/(1 + v^2)$ together with
$R_2 <= 2 e^(-omega x)$ and $omega >= max(v, sqrt(2))$. With a grid covering
$[x_min, x_max] times [w_min, w_max]$, respectively $[x_min, x_max] times [v_min, v_max]$, the
neglected parts are at most
$ pi/2 x_min + pi/2 w_min + pi / (2 w_max) + pi e^(-x_max) quad "and" quad
  pi/2 x_min + pi / (2 sqrt(2)) v_min + 1 / v_max^2 + pi / sqrt(2) e^(-sqrt(2) x_max) . $

*Result.* We used geometric grids of ratio $1.001$ in both variables, with
$x_min = w_min = v_min = 10^(-8)$, and $x_max = 45$, $w_max = 10^6$ for $I_1$ and $x_max = 35$,
$v_max = 2 times 10^3$ for $I_2$. This gives
$ 0.692636 <= I_1 <= 0.695243, quad quad 0.710236 <= I_2 <= 0.712425, $
and therefore $0.557394 <= p_1 <= 0.559055$ and $0.546456 <= p_2 <= 0.547850$, which is
@eq:enclosure. The sums were evaluated in double precision. All formulas were arranged so that
no subtraction of nearly equal quantities occurs (using $cosh x - 1 = 2 sinh^2(x/2)$ and the
function $e^(-X) - 1$ computed accurately for small $X$). So every term has a relative error of at
most $10^(-11)$, if the elementary functions are accurate to a relative error of $2^(-49)$. The terms are
positive, and with at most $33000$ cells in each variable the additions contribute less than
$10^(-11)$. The sums were inflated, respectively deflated, by a relative amount $10^(-9)$, which is
more than enough.

= Proof of @thm:all for $n >= 2500$ <app:proof>

In this appendix $S$ is the simple random walk. We write A for the game of Alice against Bob and B
for the game of Bob against Carol, and put
$ Q_n^A = PP(Pp < Tp) + 1/2 PP(Pp = Tp), quad quad Q_n^B = PP(Tp < Pm) + 1/2 PP(Tp = Pm) . $
These are the probabilities that the first-named player loses, with ties counted as one half. By
@lem:sym the margins of the four games are $1 - 2 Q_n^A$ and $1 - 2 Q_n^B$, each occurring twice. By
@cor:walk and @thm:limit, $Q_n^A -> c_A := 1 - p_1$ and $Q_n^B -> c_B := 1 - p_2$, and
@app:bounds gives $c_A <= 0.442606$ and $c_B <= 0.453544$.

#proposition(name: [Rate of convergence])[
  For every $n >= 2500$,
  $ |Q_n^A - c_A| <= 0.0180 quad "and" quad |Q_n^B - c_B| <= 0.0136 . $
] <prop:rate>

Hence $Q_n^A <= 0.4607$ and $Q_n^B <= 0.4672$ for $n >= 2500$. Both are below $15\/32 = 0.46875$, so all margins exceed $1\/16$, which proves @thm:all for these $n$.

We proceed as follows. In @sec:gf we find an exact integral formula for the generating function
$Q(z) = sum_n Q_n z^n$ of each game. In @sec:cont we continue it across the unit circle and move the
circle in
$ Q_n - c = 1/(2 pi upright(i)) integral.cont (Q(z) - c/(1 - z)) z^(-n-1) dif z $
to a contour $Gamma$ on which $|z| >= 1$, with $|z| = 1$ only at $plus.minus 1$ and
$plus.minus upright(i)$. There we take absolute values. The resulting bound decreases in $n$, so one
evaluation at $n = 2500$ covers all $n >= 2500$. Sections @sec:one[] to @sec:far[] estimate the parts of
the contour, and @sec:trust adds them up and lists what the proof rests on.

Letters are reused: in this appendix $theta$, $x$, $m$, $F$, $G$ and $K$ do not have the
meaning they had in @sec:brownian, except for the functions $K_j$ and $R_j$.

== The generating functions <sec:gf>

Fix $0 < z < 1$ and define $lambda > 0$ and $ell in (0, 1)$ by
$ 1/z = cosh lambda, quad quad ell = tanh lambda/2, quad quad z = (1 - ell^2)/(1 + ell^2) . $
For $V > 0$ put $t = ell V$ and
$ w = sqrt((2 ell^2 + t^2 (1 + ell^4)) / (1 + ell^4 + 2 ell^2 t^2)), quad
  p = (1 - w)/(1 + w), quad kappa = ell/w, \ D_m = 1 + p^(2m+1) + kappa (1 - p^(2m+1)), quad
  Delta(X) = cosh^2 X + V^2 sinh^2 X, \ X_m = lambda (m - 1/2), quad Y_m = lambda (m + 3/2), quad
  E = ((1 + V^2)(1 + ell^2)) / ((1 - ell^2)(1 - t^2)) . $ <eq:notation>

#proposition[
  For $0 < z < 1$,
  $ Q^A (z) = (1 + ell^2)/(2 ell (1 + ell)) + sum_(m >= 1) Q_m^A, quad quad
    Q^B (z) = (1 + ell^2)/(ell (1 + ell)) - 1/2 + sum_(m >= 1) Q_m^B, $
  where, with $Q_m^A$ and $Q_m^B$ now depending on $z$,
  $ Q_m^A &= (2 z)/pi integral_0^oo V^2/(1 + V^2) dot (sinh lambda m)/(Delta(X_m)) dot (1 + ell^2 t^2)/(1 + t^2)^2
      dot (1 + w^2)/(w (1 + w)) \ & quad quad quad times (1 - p^(2m) + kappa (1 + p^(2m)) + 2 kappa E p^m)/D_m thin dif V, \
   Q_m^B &= 2/pi integral_0^oo (1 + ell^2 t^2)/((1 + V^2)(1 - t^4)) dot (2 (1 + ell) p^m)/((1 + w) D_m) dot
      sqrt(1 - ell^2)/(z ell) \ & quad quad quad times 1/(Delta(Y_m)) ((1 + V^2) (cosh Y_m)/(1 - ell^2) - V^2 cosh lambda/2) thin dif V . $
] <prop:gf>

#proof[
  _Splitting at the peak._ Let $m$ be the height of the maximum and $u = Tp$. The path up to
  $u$ is a first passage from $0$ to $m$, and the rest is a path of length $n - u$ that starts at $m$ and stays
  $<= m$. In game A let $j = \#{1 <= k <= u : S_k <= 0}$ and $i = \#{k > u : S_k > 0}$; then
  $Pp - Tp = i - j$ by @lem:peak. In game B let $j = \#{1 <= k <= u : S_k >= 0}$ and
  $i = \#{k > u : S_k < 0}$; then $Tp - Pm = j - i$. For $m = 0$ game A is a tie, and Bob loses
  game B unless $n = 0$. The numbers of walks that stay $<= 0$ for $n$ steps, divided by $2^n$, have generating
  function $(1 - e^(-lambda))/(1 - z) = (1 + ell^2)/(ell (1 + ell))$, which gives the terms outside the sums.

  _The kernel._ For $1 < |y| < 1/z$ let $K(y) = (y + 1)/(2 y (y - 1))
  = y^(-1)\/2 + sum_(k >= 1) y^(-k-1)$. Then $1/(2 pi upright(i)) integral.cont y^k K(y) dif y$ is $1$,
  $1/2$ or $0$ according to whether $k > 0$, $k = 0$ or $k < 0$. In game A, Alice loses when $j > i$. So
  $Q_m^A = 1/(2 pi upright(i)) integral.cont K(y) F(y) G(1/y) dif y$, where $F$ and $G$ are the generating functions of
  the two pieces: each step carries the weight $z/2$, and in addition $F(y)$ has a weight $y$ for each $k$ counted by $j$ and
  $G(1/y)$ a weight $1/y$ for each $k$ counted by $i$. In game B the roles of $i$ and $j$ are exchanged.

  _The two pieces._ Both are solutions of a recursion
  $H(s) = h(s) [delta + (z\/2) (H(s - 1) + H(s + 1))]$ in the starting height $s$, with $delta in {0, 1}$ and a
  weight $h$ that is constant on each side of the axis. With $cosh rho = 1/(z y)$ and $tau = tanh(rho\/2)$,
  solving on both sides and matching at two neighbouring heights gives, for $m >= 1$,
  $ F(y) &= 1/y dot ((1 - tau) cosh lambda/2)/(cosh X_m + tau/ell sinh X_m), \
    G(x) &= (cosh omega)/(sinh omega/2) dot (Omega sinh omega m + cosh omega m + E)/(Omega cosh omega (m + 1/2) + sinh omega (m + 1/2)), $
  where $cosh omega = 1/(z x)$, $Omega = ell^(-1) tanh(omega\/2)$ and $E = (1 - x)/(x (1 - z))$. In game B
  the first passage has the transform
  $ (sinh omega/2 (1 + 1/ell))/(Omega cosh omega (m + 1/2) + sinh omega (m + 1/2)) . $
  With $b = 1/(1 - z)$ and
  $b + b' = y/(1 - z y)$ the second piece has the transform
  $ 2 sinh lambda/2 dot (b (ell sinh lambda (m + 1) + tau cosh lambda (m + 1)) + b' tau)/(ell cosh Y_m + tau sinh Y_m) . $

  _Collapsing the contour._ As a function of $y$, $tau^2 = (1 - z y)/(1 + z y)$, so $tau$ is analytic with
  $"Re" tau > 0$ off the cut ${y "real", |y| >= 1/z}$. There the denominators do not vanish, because
  $coth X > 0$ for real $X > 0$. The factor $G(1/y)$ is analytic for $|y| >= 1$, and so is the
  first-passage factor in game B. The integrand is $O(|y|^(-2))$ at infinity, so the circle can be moved out
  until it surrounds the cut. On the cut put $y = cosh lambda \/ cos v$, $0 < v < pi$, and
  $t = tan(v\/2) = ell V$. On the two sides $tau = minus.plus upright(i) t$, and the jumps of the two factors with a cut are
  $ (2 upright(i) V)/y dot (sinh lambda m)/(Delta(X_m)) quad "and" quad
    -2 upright(i) V dot 2 sinh lambda/2 dot (b cosh lambda/2 + b' cosh Y_m)/(Delta(Y_m)), quad quad b'/b = - (1 + V^2)/((1 - ell^2) V^2) . $
  Finally $(y + 1)/(y - 1) = (1 + ell^2 t^2)/(ell^2 + t^2)$, $tanh^2 (omega\/2) = w^2$ and $e^(-omega) = p$ at $x = 1/y$, and
  $E$ takes the form in @eq:notation. Collecting factors gives the two formulas. At $t = 1$ the factors $1/(1 - t^2)$ are
  compensated by $p^m$, see @eq:regular below.
]

*Second chart.* To reach the neighbourhood of $z = -1$ we use the same formulas in other
coordinates. They keep their form under $ell -> 1/ell$, $t -> 1/t$, which maps
$z$ to $-z$, $V$ to #box[$1/V$], $w$ to $1/w$ and $p$ to $-p$, and shifts $lambda$ by $plus.minus upright(i) pi$.
In the new variables, again called $ell$, $t$, $V$ and $w$, so that $z(ell) = (1 - ell^2)/(1 + ell^2)$,
$ Q^A (-z(ell)) &= (1 + ell^2)/(2 (1 + ell)) + sum_(m >= 1) (-1)^m tilde(Q)_m^A, \
  Q^B (-z(ell)) &= (1 + ell^2)/(1 + ell) - 1/2 + sum_(m >= 1) (-1)^m tilde(Q)_m^B, \
 tilde(Q)_m^A &= (2 z(ell))/pi integral V^2/(1 + V^2) dot (sinh lambda m)/(Delta(X_m)) dot (1 + ell^2 t^2)/(1 + t^2)^2 dot
    (1 + w^2)/(1 + w) dot N_m/D_m thin dif V, \
 tilde(Q)_m^B &= 4/pi dot ((1 + ell^2)(1 + ell) z(ell)^2)/sqrt(1 - ell^2) integral V^2/(1 + V^2) dot (1 + ell^2 t^2)/(1 + t^2)^2 dot
   ((1 + w^2) p^(m-1))/((1 + w)^3 D_m) dot M_m/(Delta(Y_m)) thin dif V, $
with
$ M_m &= ell/sqrt(1 - ell^2) - (-1)^m (ell^2 + t^2)/(1 - ell^2) sinh Y_m, \
  N_m &= 1 + p^(2m) + kappa (1 - p^(2m)) + 2 (-1)^m (ell^2 + t^2)/(1 + ell^2) dot (1 - ell^2)/(1 + t^2) dot (1 + w^2)/(1 + w)^2 p^(m-1) . $
Here we used the identity
$ p/(1 - t^2) = ((1 - ell^2)^2 (1 + w^2))/((1 + ell^2)^2 (1 + t^2) (1 + w)^2), $ <eq:regular>
which also shows that nothing is singular at $t = 1$. So far this is only a change of variables in the
formulas; after @lem:regular we show that it gives the values $Q(-z(ell))$ of the continued generating function.
We also checked the algebra of this section numerically, to $60$ digits.

== Continuation and the contour <sec:cont>

Let $theta = arg ell$. Let $cal(L)$ be the closed region of the $ell$-plane bounded by the segment $[0, 1]$, the arc
$|ell| = 1$, $0 <= theta <= 45 degree$, and the path $gamma$ that runs along the ray $theta = 55 degree$ from $0$ to
$0.8 e^(55 degree upright(i))$ and then straight to $e^(upright(i) pi \/ 4)$. The points $0$ and $e^(upright(i) pi\/4)$ are removed. The map
$ell |-> z(ell)$ sends the part of $cal(L)$ with $theta <= 45 degree$ to the quarter of the unit disc with
$"Re" z >= 0 >= "Im" z$. It sends $gamma$ to a curve from $1$ to $-upright(i)$ outside the disc, since
$|z|^2 = 1 - 4 "Re" ell^2 \/ |1 + ell^2|^2$. Let $Gamma$ consist of $z(gamma)$, $-z(gamma)$ and their complex conjugates.

#lemma[
  Let $ell in cal(L)$, $ell != 1$, and let $t = ell V$ run through the ray $arg t = 17.5 degree$. Then, for all $m >= 1$,
  $"Re" w > 0$, $|p| < 1$, $D_m != 0$, $Delta(X_m) != 0$, $Delta(Y_m) != 0$ and $1 + V^2 != 0$. For
  $theta = 0$ the same holds on every ray $0 <= arg t <= 17.5 degree$.
] <lem:regular>

#proof[
  _The factor $Delta$._ Along a ray from $0$ the derivative of $lambda = 2 "artanh" ell$ with respect to $|ell|$ has the argument of $e^(upright(i) theta)\/(1 - ell^2)$, whose
  tangent is $tan theta dot (1 + |ell|^2)\/(1 - |ell|^2)$. So the curve gets steeper, and $arg lambda$ increases from $theta$ to its value at $|ell| = 1$. There
  $lambda = "artanh"(cos theta) + upright(i) pi\/2$. Hence $0 <= arg lambda <= 67.5 degree$ on $cal(L)$. For $X = a + upright(i) b$ with $arg X = arg lambda$,
  $coth X = (sinh 2a - upright(i) sin 2b)/(cosh 2a - cos 2b)$. Since $|sin 2b| <= 2b$ and $sinh 2a >= 2a$, its argument is at least
  $-arg X$. The argument is positive only if $2b > pi$, and then it is at most
  $arctan(1\/sinh(pi\/tan 70 degree)) < 36 degree$. So $arg(ell coth X) in [-70 degree, 91 degree]$, while
  $Delta(X) = 0$ would require $ell coth X = plus.minus upright(i) t$, with argument $107.5 degree$ or $-72.5 degree$. Similarly $1 + V^2 = 0$
  would require $ell^2 = -t^2$, with argument $-145 degree$ or $215 degree$.

  _The number $w$._ With $C = (ell^2 + ell^(-2))\/2$ we have $w^2 = (1 + C t^2)\/(C + t^2)$. Let $R = |ell|$, $arg C = -chi$ and $sigma = arg t^2$, so
  $0 <= sigma <= 35 degree$. If $theta <= 45 degree$, then $"Re" C >= 0 >= "Im" C$ and $0 <= chi <= 90 degree$. If $theta >= 45 degree$, then $90 degree <= chi <= 136 degree$. Indeed,
  $ tan(chi - 90 degree) = (1 + R^4)/(1 - R^4) tan(2 theta - 90 degree) $
  gives $chi <= 113 degree$, $121 degree$, $131 degree$ for $R <= 0.5$, $0.7$, $0.8$. For $R >= 0.8$ let $u = e^(-upright(i) pi\/4) ell$. Then $0 <= arg u <= 10 degree$ and
  $-33.3 degree <= arg(1 - u) <= 0$, and in $C = -(upright(i)\/2) (1 - u) (1 + 1\/u) (u + 1\/u)$ the last two factors have arguments in $[-10 degree, 0]$ and $[-2.3 degree, 0]$.

  The argument of $C + t^2$ lies between $-chi$ and $sigma$, and that of $1 + C t^2$ between $0$ and $sigma - chi$. So $|arg w^2| <= max(chi, sigma)$. This gives
  $"Re" w > 0$ and $|p| < 1$, with $|arg w| <= 45 degree$ for $theta <= 45 degree$ and $|arg w| <= chi\/2 <= 68 degree$ for $theta >= 45 degree$.

  _The factor $D_m$._ We have $D_m = (1 + kappa) + p^(2m+1) (1 - kappa)$. If $"Re" kappa >= 0$, then $|1 - kappa| <= |1 + kappa|$ and $D_m != 0$. This is the case for
  $theta <= 45 degree$. Now let $theta >= 45 degree$ and $"Re" kappa < 0$. Then $arg w = -v$ with $35 degree <= v <= chi\/2$. Let $W = |w|$ and
  $ x = (2 "Re" w)/(1 + W^2), quad y = -(2 "Re"(w overline(ell)))/(R^2 + W^2), quad "so" quad |p|^2 = (1 - x)/(1 + x), quad abs((w - ell)/(w + ell))^2 = (1 + y)/(1 - y) $
  and $0 < y < 1$. Since $w D_m = (w + ell) + (w - ell) p^(2m+1)$ and $2m + 1 >= 3$, it is enough to show $|p|^3 |w - ell| < |w + ell|$. This is the same as
  $y < x (3 + x^2)\/(1 + 3 x^2)$. As $x <= cos v$ and $theta <= 55 degree$,
  $ y/x dot (1 + 3 x^2)/(3 + x^2) <= (R (1 + W^2))/(R^2 + W^2) F(v), quad F(v) = (sin 55 degree tan v - cos 55 degree) (4 + tan^2 v)/(4 + 3 tan^2 v) . $
  The function $F$ is increasing, with $F(57 degree) < 0.395$, $F(61 degree) < 0.477$ and $F(68 degree) < 0.658$, and the factor before it is at most $1\/R$. So the right-hand side is below
  $0.95$ for $R >= 0.7$ and below $0.96$ for $0.5 <= R <= 0.7$, where $v <= 61 degree$. For $R <= 0.5$ and $W >= 0.5$ we have $v <= 57 degree$, the factor before $F$ is at most $1.25$, and the
  right-hand side is below $0.5$.

  The case $R <= 0.5$, $W < 0.5$ does not occur. There $|C| >= 1.875$. The arguments of $1$ and $C t^2$ differ by less than $90 degree$, so $|1 + C t^2| >= max(1, |C t^2|)$, and
  $W^2 < 1\/4$ gives $|C| + |t|^2 > 4 |C| |t|^2$. Hence $|t|^2 <= 0.29$ and $|t^2\/C| <= 0.16$. In
  $w^2 = C^(-1) (1 + C t^2)\/(1 + t^2\/C)$ the first factor has argument $chi$, the second at least $sigma - chi$, and the division changes the argument by at most $10 degree$. So $arg w > 0$, a contradiction.

  For $theta = 0$ everything is real except $t$, and the arguments above apply.
]

The point $ell = 1$ is $z = 0$, where $Q$ is analytic anyway. The bounds in the proof also hold at $t = 0$ and $t = oo$, where $w^2 = 1\/C$ and $w^2 = C$. So on a compact subset of
$cal(L) without {1}$ the numbers $D_m$, $Delta(X_m)\/(1 + |V|^2)$, $Delta(Y_m)\/(1 + |V|^2)$ and $(1 + V^2)\/(1 + |V|^2)$ are bounded away from $0$, uniformly in $t$ and $m$, and the terms
decay like $e^(-m "Re" lambda)$. The integrals and sums therefore converge locally uniformly in $ell$. We rotate the $V$-contour at real $z$ from $arg t = 0$ to $17.5 degree$ and then
move $ell$ through $cal(L)$. By @lem:regular the formulas of @prop:gf continue $Q$ from $(0, 1)$ to $z(cal(L))$, and by conjugation to
$overline(z(cal(L)))$ with $arg t = -17.5 degree$.

The second chart continues $Q$ further. On the arc $|ell| = 1$, $-45 degree < arg ell < 0$, the point $ell' = 1\/ell = overline(ell)$ lies in $cal(L)$, the ray
$arg t = -17.5 degree$ becomes the ray $arg t' = 17.5 degree$ for $t' = 1\/t$, and the substitution turns the integrals of @prop:gf into those of the second chart. These are analytic in
$ell'$ on $cal(L)$ by @lem:regular, since they have the same denominators. So they give the continuation of $Q$ across the arc $z in (0, upright(i))$ to $z = -z(ell')$, $ell' in cal(L)$. Together with
conjugation, $Q$ is continued analytically to the region inside $Gamma$ and up to $Gamma$, except possibly at $plus.minus 1$ and $plus.minus upright(i)$. In the disc the continuation is the power series itself.

#lemma[
  For $n >= 0$ and both games,
  $ |Q_n - c| <= 1/pi integral_gamma &{ abs(Q(z(ell)) - c/(1 - z(ell))) + abs(Q(-z(ell)) - c/(1 + z(ell))) } \ & times (4 |ell| thin |dif ell|)/(|1 + ell^2|^2 |z(ell)|^(n+1)) . $ <eq:J>
] <lem:contour>

#proof[
  The function $Q(z) - c/(1 - z)$ is analytic inside $Gamma$. We have to show that small arcs around
  $plus.minus 1$ and $plus.minus upright(i)$ contribute nothing in the limit. Then Cauchy's theorem, the symmetry $Q(overline(z)) = overline(Q(z))$ and
  $dif z = -4 ell dif ell \/ (1 + ell^2)^2$ give the claim.

  Near $z = 1$ put $g(ell) = ell^2 (Q - c/(1 - z))$. For
  $theta <= 44 degree$ the approach to $1$ is non-tangential in the disc, so $g -> 0$ uniformly by Abel's theorem, as $Q_n -> c$. On
  $theta = 55 degree$ we have $|g| = O(|ell|^(1\/2))$ by the estimate at the end of @sec:one. In the sector between, $g = O(|ell|^(-2))$ by the last claim of
  @lem:tiny. By the Phragmén–Lindelöf principle $g$ is bounded in the sector, and by
  Lindelöf's theorem $g -> 0$ uniformly there @titchmarsh1939. An arc $|ell| = eta$ has length $O(eta^2)$ in $z$, so its contribution tends to $0$.

  The same argument works at $z = -1$, where $(1 + z) Q(z) -> 0$ non-tangentially, and $Q = O(1\/|ell|)$ in the sector by the second claim of @lem:tiny.

  Near $plus.minus upright(i)$ let $ell = e^(upright(i) pi\/4) (1 - delta e^(upright(i) phi))$. For $-35 degree <= phi <= 2 degree$ the function $Q$ is bounded as $delta -> 0$ by @lem:ii. For $2 degree <= phi <= 90 degree$ we have
  $1 - |z|^2 = 8 delta sin phi (1 - delta cos phi)\/|1 + ell^2|^2$, so $delta$ is at most a constant times $1 - |z|$. Since $Q - c\/(1 - z) = sum_n (Q_n - c) z^n$ and $Q_n -> c$, the product
  $(1 - |z|) |Q - c\/(1 - z)|$ tends to $0$ uniformly as $|z| -> 1$. An arc of radius $delta$ has length $O(delta)$ in $z$, so its contribution tends to $0$ as well.
]

Write $ell = rho e^(upright(i) theta)$. We split the path $gamma$ into $rho <= 0.18$, where the two terms of @eq:J need a comparison with the
limit or some cancellation, and the rest, where absolute values are enough.

== The part near $z = 1$ <sec:one>

Let $theta = 55 degree$, $rho <= 0.18$, and for $m >= 1$ let
$ nu = m + 1/2, quad epsilon = 1/nu, quad x = 2 rho nu, quad mu = lambda nu, quad F_m = lambda/2 Q_m . $
For $rho -> 0$ with $x$ fixed, $F_m$ tends to $f(mu)$, where $f = f_0$ for game A and $f = g_0$ for game B are given by the inner
integrals in @eq:I,
$ f_0(mu) = 2/pi integral_0^oo K_1(mu, v) R_1(mu, sqrt(2 + v^2)) dif v, quad
  g_0(mu) = 2/pi integral_0^oo K_2(mu, v) R_2 (mu, sqrt(2 + v^2)) dif v . $
By @thm:limit, $integral_0^oo f(mu) dif mu = c$. By
the same angle conditions as in @lem:regular this also holds along the ray through $lambda$, whose argument is between $55 degree$ and
$56.2 degree$. So $c = lambda integral_0^oo f(lambda y) dif y$, and
$ Q - c/(1 - z) = c (2/lambda^2 - 1/(1 - z)) &+ [Q_0 - 2/lambda integral_0^1 f(lambda y) dif y] \
   &+ 2/lambda sum_(m >= 1) [F_m - integral_m^(m+1) f(lambda y) dif y], $ <eq:split>
where $Q_0$ is the term outside the sum in @prop:gf. Put
$cal(T)_m = nu |F_m - integral_m^(m+1) f(lambda y) dif y|$. Since $|lambda| = 2 rho |"artanh"(ell)\/ell|$,
the last term, multiplied by $rho$, is at most $|ell\/"artanh" ell| sum_m cal(T)_m\/nu$ in modulus. The bounds for $cal(T)_m$ come from four sources.

- _The integrand._ With $s = x V$ and $u = log |s|$ write $F_m = integral I(x, epsilon, s) dif u$ and
  $f(mu) = integral I_0(x, epsilon, s) dif u$; the second integrand depends on $epsilon$ only through $mu$. The two agree at
  $epsilon = 0$, so $I - I_0 = integral_0^epsilon partial_epsilon (I - I_0)$. Between the values $1\/(m + 1/2)$ of $epsilon$ the exponents of $p$ are not
  integers, and we put $p^k = exp(-2 k "artanh" w)$. The principal branch is analytic there, because $"Im" w > 0$ at all nodes that
  we use. The derivative is analytic and bounded down to $epsilon = 0$. We
  enclosed it on a grid of $721$ cells in $x in [0.002, 30]$, $111$ cells in $epsilon in [0, 2\/3]$ and all nodes $u in 0.1 ZZ$ with
  $|s| >= x e^(-9)$ and $|t| <= 3$. The integrands vanish at $s = 0$, and Schwarz's lemma covers the nodes with smaller $|s|$. For
  $m <= 12$ we enclosed the difference $I - I_0$ directly at $epsilon = 1\/(m + 1/2)$, for $|t| <= 12$.
- _The trapezoid rule._ For a function that is analytic in $|"Im" u| <= a$, the trapezoid sum with step $h$ differs from the integral by at most the
  sum of the $L^1$ norms on the two edges, divided by $e^(2 pi a \/ h) - 1$ @trefethen2014. With $a = 12 degree$ and $h = 0.1$ the factor is $1.93 dot 10^(-6)$. The norms were bounded
  on the same grid.
- _The average of $f$._ We have $|f(lambda nu) - integral_m^(m+1) f(lambda y) dif y| <= 1/(24 (nu - 1\/2)^2) sup |mu^2 f''(mu)|$, with the
  supremum over the segment. We tabulated it for $0.0012 <= |mu| <= 45$, and it is at most $6$ for $|mu| <= 0.0031$.
- _The range $|t| >= 2.8$_ is covered by the following lemma.

#lemma(name: [Tail])[
  Let $theta = 55 degree$, $rho <= 0.2$, $|t| = r >= 2.8$, $5.5 degree <= arg t <= 29.5 degree$ and $m >= 1$. Put
  $q = 1\/w$, $s_k = 1.084 thin r k (sinh y_k)/y_k$ with $y_k = 0.542 x k$, $d(s) = 0.992 s^2 - epsilon^2$ and $a = "Re" Y_m$. Then
  $|q| <= 0.362$, $|arg q| <= 55.4 degree$, $|D_m| >= 1.41 |q|$, and the integrands with respect to $u$ satisfy
  $ abs(I^A)\/epsilon &<= 0.335 dot (s_(1-epsilon) (1 + rho) + r epsilon)/d(s_(1 - epsilon)) dot (1 + rho^2 r^2)/(1 + 1.03 r^2 + r^4) (6.7 rho + 5.55), \
    abs(I^A_0)\/epsilon &<= 0.6425 dot s_1/d(s_1) (1.02 rho/r + 2.25 P), quad quad P = e^(-1.65 r\/epsilon), \
    abs(I^B)\/epsilon &<= 1.73 dot rho/(r epsilon) dot (1 + rho^2 r^2)/(r^4 - 1) dot (3.24 thin s_(1+epsilon)^2/(1 + cosh a) + epsilon^2 (1 + r^2) cosh a)/d(s_(1+epsilon)), \
    abs(I^B_0)\/epsilon &<= 4.34 rho/(r epsilon) P . $
  The bounds for $q$ and $D_m$ also hold for $44 degree <= theta <= 55 degree$ and $arg t = 17.5 degree$.
] <lem:tail>

#proof[
  _The numbers $q$ and $D_m$._ We have $q^2 = (t^(-2) (1 + ell^4) + 2 ell^2)/(1 + ell^4 + 2 ell^2 t^(-2))$. The two terms in the numerator have
  moduli at most $0.1283$ and $0.08$. Their arguments, in $[-59.1 degree, -10.9 degree]$ and $110 degree$, differ by at least $120 degree$ and less than $170 degree$, so the
  modulus of the sum is at most $0.1283$. The argument of the sum lies between those of the terms, so its absolute value is at most $110 degree$. The denominator differs from $1$ by at most $0.012$. This gives the claims on $q$, and $"Re" q >= 0.565 |q|$. Let $hat(p) = -p = (1 - q)/(1 + q)$ and $omega = |q|$. Then
  $ 1 - |hat(p)|^2 &= (4 "Re" q)/(|1 + q|^2) >= (2.26 omega)/(1 + 1.13 omega + omega^2), \
     1 - |hat(p)|^3 &>= (1 - |hat(p)|^2) (1 + 1/2 |hat(p)|^2) >= 1.81 omega . $
  In the last step the middle expression divided by $omega$ is decreasing in $omega$, and we evaluated it at $omega = 0.362$. As
  $D_m = 1 - hat(p)^(2m+1) + ell q (1 + hat(p)^(2m+1))$, we get $|D_m| >= |1 - hat(p)^(2m+1)| - 0.4 omega >= 1.41 omega$.

  _The integrand $I^A$._ Let $N$ be the last numerator in $Q_m^A$. With $eta = |1 - hat(p)^(2m+1)| >= 1.81 omega$,
  $ frac(abs(1 - p^(2m)), abs(D_m)) <= (eta + 2 omega)/(eta - 0.4 omega) <= 2.71, quad quad frac(abs(kappa) abs(1 + p^(2m)), abs(D_m)) <= (2 rho)/1.41, \
    frac(2 abs(lambda kappa E), abs(D_m)) <= (2 dot 2.03 dot 1.16)/1.41 <= 3.4, $
  so $|lambda N\/D_m| <= 2.03 rho (2.71 + 0.29) + 3.4 <= 6.1 rho + 3.4$, which is less than the $6.7 rho + 5.55$ in the lemma. Next, $"Re" lambda >= 1.084 rho$, so
  $epsilon |V sinh X| >= s_k$ for $X = lambda k nu$, and $|Delta(X)| >= |1 + V^2| |sinh X|^2 - 1$, that is $epsilon^2 |Delta(X)| >= d(s_k)$ because $|V|^(-2) <= 0.0052$. Also
  $|sinh lambda m| <= |sinh X_m| (1 + rho) + rho$, since $|1 - ell^2| >= 1$. Finally $|1 + t^2|^2 >= 1 + 1.03 r^2 + r^4$,
  $abs(1 + w^2) \/ abs(w(1 + w)) = abs(1 + q^2)\/abs(1 + q) <= 1$, $|z| <= 1.0435$ and $|V^2\/(1 + V^2)| <= 1.009$. All bounds decrease in $|V sinh X|$, which may therefore be replaced by its lower bound.

  _The integrand $I^B$._ The factor $2 (1 + ell) p^m\/((1 + w) D_m)$ is at most $2 dot 1.13\/1.41 <= 1.61$ in modulus; the constant in the lemma leaves room for $2.6$. For $arg X = phi <= 56.2 degree$ we have
  $|sinh X| <= sec phi thin sinh "Re" X$, and integration along the ray from $lambda\/2$ to $Y_m$ gives
  $|cosh Y_m - cosh lambda\/2| <= sec^2 phi thin (cosh a - 1) <= 3.24 thin (sinh^2 a)/(1 + cosh a)$. The rest of the last bracket divided by $1 + V^2$ is at most
  $rho^2 cosh a + 1.009 rho^2\/r^2$.

  _The limit integrands._ Here $kappa$ is replaced by $kappa_0 = ell\/sqrt(2 ell^2 + t^2)$, $|kappa_0| <= 1.01 rho\/r$, and $p^m$ by a number of modulus at most $P$, because
  $"Re" (2 nu "artanh"(ell) sqrt(2 + V^2)) >= 1.65 r\/epsilon$. The estimates are the same.
]

For $x <= 0.002$ we replaced the table by a separate estimate that is uniform in $x$, with $V\/(1 + V^2)$ and $V^2\/(1 + V^2)$ as explicit factors.
It gives $cal(T)_m <= 0.92$ for game A and $cal(T)_m <= 0.024$ for game B, apart from the curvature term. For $x > 30$ see @sec:far. The bracket with
$Q_0$ in @eq:split was enclosed directly.

Let $C(rho)$ be the resulting bound for $rho |Q - c/(1 - z)|$ without the first term of @eq:split, which is bounded. As $rho -> 0$, the terms with $x <= 30$ contribute $O(log 1\/rho)$ to $C(rho)$, because
$cal(T)_m$ is bounded in the tables. By the first claim of @lem:tiny the terms with $x > 30$ contribute $O(rho^(-1\/2))$, a geometric series. So $rho^2 |Q - c/(1 - z)| = O(rho^(1\/2))$, as was used in @lem:contour. For example $C^A (0.05) <= 0.38$ and $C^B (0.05) <= 0.48$. Summation over $398$ cells in $rho in [10^(-12), 0.18]$ gives the first two
rows of @tab:sum.

== The part near $z = -1$ <sec:minus>

Now $theta = 55 degree$ and $rho <= 0.18$ in the second chart. Put
$ H_m = (2 z)/pi integral_0^oo V^2/(1 + V^2) dot (sinh lambda m)/(Delta(X_m)) dif V = z (sinh lambda m) (e^(-X_m))/(sinh X_m) . $
This is the main part of $tilde(Q)_m^A$ for small $rho$. The sum of its absolute values is too large, but the signs help:
$ sum_(m >= 1) (-1)^m H_m = z [ -(1 + ell)/2 + sinh lambda/2 sum_(m >= 1) (-1)^m psi(X_m) ], quad psi(X) = (2 e^(-3 X))/(1 - e^(-2 X)) . $
The last sum is at most the total variation of $psi$ along the ray from $X_1 = lambda\/2$, hence
at most $sup |X^2 psi'(X)| \/ |X_1|$, and the supremum is at most $1.06$. For the remainder $tilde(Q)_m^A - H_m$, whose integrand is that of $H_m$ times
$ (1 + ell^2 t^2)/(1 + t^2)^2 dot (1 + w^2)/(1 + w) dot N_m/D_m - 1, $
and for $tilde(Q)_m^B$ absolute values suffice. We bounded them over discs that cover the ray for
$|t| <= 3$, and for $|t| <= 12$ if $m <= 20$; the part $|s| < x e^(-9)$ is again covered by Schwarz's lemma. For $|t| = r >= 3$ and
$arg t = 17.5 degree$ the argument of @lem:tail gives for the two integrands $A_m$ and $B_m$ with respect to $u$, with $g = (1 + rho^2 r^2)/(1 + 1.638 r^2 + r^4)$,
$ |A_m| &<= 0.66 thin epsilon thin (s_(1-epsilon) (1 + rho) + r epsilon)/d(s_(1-epsilon)) (1 + 4.69 g |w|^2), \
  |B_m| &<= 1.81 thin g epsilon thin ((r^2 + 0.04) s_(1+epsilon) + r epsilon)/d(s_(1+epsilon)), $
since $|N_m| <= 4.2$, $|D_m| >= 1.41\/|w|$, $|(1 + w^2)/(1 + w)| <= |w|$ and $|(ell^2 + t^2)/(1 + t^2)| <= 1$. Here
$|w|^2 <= (r^2 (1 + rho^4) + 2 rho^2)\/|1 + ell^4 + 2 ell^2 t^2|$, and the denominator is at least $max(0.5735, 2 rho^2 r^2 - 1) - 1.1 rho^4$. The result for
$10^(-12) <= rho <= 0.18$ is in @tab:sum. The bound that we obtain for $|Q(-z)|$ in game A is about $0.1\/rho$ for small $rho$. The true size is
of order $log 1\/rho$, but this is enough, because the integrand in @eq:J has a factor $rho$.

== The middle part <sec:middle>

For $rho >= 0.18$ on $gamma$ we bound every term of both charts by the integral of its absolute value over discs in $ell$ and in $t$ or $1/t$. All $m$ beyond a cut-off $M$ are treated together: $p^m$, $e^(-X_m)$ and the other exponentials are replaced by discs around $0$ that contain them for every
$m > M$, and the terms are at most a common constant times $e^(-(m - 1) "Re" lambda)$. We followed the path up to distance $10^(-6)$ from $e^(upright(i) pi \/ 4)$. The weight $|z|^(-2501)$ makes everything negligible except near the two ends.

#lemma[
  Let $ell = e^(upright(i) pi\/4) (1 - delta e^(upright(i) phi))$ with $0 < delta <= 10^(-6)$ and $-35 degree <= phi <= 2 degree$. For each of the four families
  $Q_m^A$, $Q_m^B$, $tilde(Q)_m^A$, $tilde(Q)_m^B$ the integrals of the absolute values, summed over $m$, are at most $34$.
] <lem:ii>

#proof[
  Put $r = |t|$, $v = |V|$, $W = |w|$, $K = |kappa|$ and $H = 1\/(|1 + w| |D_m|)$.

  _The hyperbolic factors._ The number $lambda$ differs by at most $2 dot 10^(-6)$ from $2 "artanh" e^(upright(i) pi\/4)$, which has imaginary part $pi\/2$ and real part $0.8813...$ Let $X$ be $X_m$ or
  $Y_m$, that is $X = h lambda$ with $h = m - 1\/2$ or $h = m + 3\/2$. Then $|cos(2 "Im" X)| <= 4 dot 10^(-6) h$ and $"Re" X >= 0.88 h$, so $|cosh X|^2$ and $|sinh X|^2$, which are
  $(cosh(2 "Re" X) plus.minus cos(2 "Im" X))\/2$, are at least $0.249 thin e^(2 "Re" X)$. We have $coth X_1 = 1\/ell$, with argument close to
  $-45 degree$, and in all other cases $|arg coth X| <= arctan(1\/sinh 2.64) < 8.2 degree$. As $arg V$ is close to $-27.5 degree$, the arguments of $coth^2 X$ and $V^2$ differ by at most $72 degree$. Hence
  $ |Delta(X)| = |sinh X|^2 |coth^2 X + V^2| >= 0.2 (1 + v^2) e^(2 "Re" X) . $
  By @eq:regular, $|E p^m| <= 1.06$. Substitution shows that, with respect to $|V|$, the integrands of $Q_m^A$ and $tilde(Q)_m^A$ are in modulus at most $e^(-0.88 (m - 1))$ times
  $ (2.5 v^2)/(1 + v^2)^3 H (W + 1\/W) (2 + 4.2 K) quad "and" quad (2.5 v^2)/(1 + v^2)^3 H (1 + W^2) (4.2 + 2 K) , $
  and those of $Q_m^B$ and $tilde(Q)_m^B$ at most $e^(-0.88 (m - 1))$ times $12 H\/(1 + v^2)$.

  _The range $abs(log r) <= 3.5$._ With $C$ as in the proof of @lem:regular, $C = -2 upright(i) delta e^(upright(i) phi) (1 + O(delta))$, so $|C| <= 2.01 dot 10^(-6)$, and $w^2 t^2 = (1 + C t^2)\/(1 + C\/t^2)$ differs from $1$ by less than $0.0023$. So $|W v - 1| <= 0.003$, and
  $w$ and $kappa$ have arguments close to $-17.5 degree$ and $62.5 degree$. Therefore
  $|D_m| >= |1 + kappa| (1 - |p|^2) >= 0.85 (1 + K) dot 3.8 W\/(1 + W)^2$ and $|1 + w| >= 0.98 (1 + W)$, which gives $H <= 1\/3$. All four integrands are at most
  $6 thin e^(-0.88 (m - 1))\/(1 + v^2)$.

  _The range $abs(log r) >= 3.5$._ Put $s = min(r, 1\/r) <= 0.031$. For $r < 1$ let $q = 1\/w$, so $q^2 = (C + t^2)\/(1 + C t^2)$. The arguments of $C$ and $t^2$ differ by at most
  $161 degree$. Hence $|q|^2 >= 0.3 s^2$, $|q| <= 0.04$, $|arg q| <= 63 degree$ and $"Re" q >= 0.45 |q|$. As in @lem:tail,
  $1 - |p|^3 >= 2.5 |q|$ and $|D_m| >= (2.5 - 2.01) |q| >= 0.4 |q|$. For $r > 1$ the same holds with $w$ in place of $q$, except that now
  $|D_m| >= |kappa (1 - p^(2m+1))| - 2 >= 0.4$. In both cases $H <= 2.5$, $W + 1\/W <= 2 (v + 1\/v)$, $1 + W^2 <= 4 (1 + 1\/v^2)$ and $K <= 0.05 + 2 v$, and all four integrands are at most
  $160 thin e^(-0.88 (m - 1))\/(1 + v^2)$.

  The integral of $1\/(1 + v^2)$ is $pi\/2$ over $v > 0$ and at most $0.062$ over the second range. So the sums are at most $(3 pi + 160 dot 0.062)\/(1 - e^(-0.88)) < 34$.
]

With the terms outside the sums and $c\/(1 minus.plus z)$, which are below $3$, the two last pieces of $gamma$ contribute at most $2 dot 37\/pi dot 2.01 dot 10^(-6) <= 5 dot 10^(-5)$ to @eq:J.

== Large $m$ and very small $rho$ <sec:far>

_Terms with $x > 30$, $rho >= 10^(-12)$._ The method for $m > M$ of @sec:middle applies on $theta = 55 degree$ with $M approx 15\/rho$. It gives
$|Q_m| <= C'\/rho dot e^(-(m - 1) "Re" lambda)$ with $C' <= 1$ for all four families, uniformly on $599$ cells in $rho$. The sum over $m > M$ carries a factor $e^(-17)$, and
the contribution to @eq:J, together with that of $integral_30^oo |f|$, is at most $1.2 dot 10^(-5)$.

_The range $rho <= 10^(-12)$._ Near $z = 1$ the terms with $x <= 30$ are covered by the tables, which include $epsilon = 0$; as $cal(T)_m <= 2$, they contribute less than $10^(-9)$. For the rest we use crude estimates.

#lemma[
  Let $theta = 55 degree$ and $rho <= 10^(-12)$. Then $|F_m - f(mu)| <= 10^4 rho^(1\/2) e^(-x\/4)$ for both games if $x >= 30$. For $44 degree <= theta <= 55 degree$, $arg t = 17.5 degree$ and all $m >= 1$
  the integrals of the absolute values of the integrands of $tilde(Q)_m^A$ and $tilde(Q)_m^B$ are at most $10^6 e^(-x\/4)$. In this sector $Q(-z(ell)) = O(1\/rho)$ and
  $Q(z(ell)) = O(rho^(-4))$.
] <lem:tiny>

#proof[
  _The second claim._ Put $r = |t|$, $v = |V|$, $W = |w|$, $J = (1 + ell^2 t^2)\/(1 + t^2)^2$, and let $X$ be $X_m$ or $Y_m$. Since $lambda = 2 ell (1 + O(rho^2))$, we have $"Re" lambda >= 1.14 rho$ and
  $43.9 degree <= arg X <= 55.1 degree$. As in the proof of @lem:regular, $arg coth X$ lies between $-arg X$ and $13 degree$, while $arg V^2 = 35 degree - 2 theta$. So the arguments of $cosh^2 X$ and $V^2 sinh^2 X$ differ by at most $102 degree$, and
  $ |Delta(X)| >= 0.6 (|cosh X|^2 + v^2 |sinh X|^2) . $
  With $|cosh X| >= 0.4 thin e^("Re" X)$ and $|sinh lambda m| <= 3 |sinh X_m|$ we get
  $ integral abs((sinh lambda m)/Delta(X_m)) dif v <= 20 thin e^(-"Re" X_m) quad "and" quad integral abs((sinh Y_m)/Delta(Y_m)) dif v <= 7 thin e^(-"Re" Y_m) . $
  Let $r <= 2.8$. Up to a factor $1 + O(rho^2)$, $w^2$ is $2 ell^2 + t^2$. So $W >= 0.99 max(r, sqrt(2) rho)$, $W <= 2.81$, $17 degree <= arg w <= 55.1 degree$, $|kappa| <= 0.72$ and
  $|arg kappa| <= 38 degree$. If $W >= 0.1$, then $1 - |p|^2 = 4 "Re" w \/ |1 + w|^2 >= 2.28 W\/(1 + 1.14 W + W^2)$ gives $|p|^3 <= 0.72$, and $|D_m| >= 1 - |p|^3 >= 0.28$ because $"Re" kappa >= 0$. If $W < 0.1$, then
  $omega = 2 "artanh" w$ has argument at most $55.3 degree$. Either $"Re" p^(2m+1) >= 0$, or $(2m + 1) "Im" omega >= pi\/2$ and then $|p^(2m+1)| = e^(-(2m+1) "Re" omega) <= 0.34$. So
  $|1 + p^(2m+1)| >= 0.66$, and $|D_m| >= cos 38 degree dot |1 + p^(2m+1)| >= 0.5$. For $r >= 2.8$, @lem:tail gives $|D_m| >= 1.41\/W$. The two terms in the numerator of $1\/w^2$ there enclose an angle of at most $146 degree$, so $W <= 1.4 r$. As $|J| <= 1\/(1 + r^2)$, we have in all cases
  $ |J| (1 + W)/abs(D_m) <= 5, quad 1/(|1 + w| |D_m|) <= 4, quad |N_m| <= 6, quad |J M_m| <= 1.5 |sinh Y_m| . $
  Also $|V^2\/(1 + V^2)| <= 1$ and $|1 + w^2| <= (1 + W) |1 + w|$. So the integrals for $tilde(Q)_m^A$ and $tilde(Q)_m^B$ are at most $400 thin e^(-"Re" X_m)$ and $60 thin e^(-"Re" Y_m)$, and
  $"Re" X_m >= 0.57 x - 1.14 rho$. Summation over $m$ gives $Q(-z(ell)) = O(1\/rho)$.

  _The third claim._ By @eq:regular, $|p\/(1 - t^2)| <= 1.1\/(1 + r^2)$, so $|E p^m| <= 1.2 (1 + v^2)\/(1 + r^2) <= 1.2 rho^(-2)$. Also $1\/W <= 1\/rho$. With these two factors the estimates above, and
  $integral (|cosh Y_m| + 1) \/ |Delta(Y_m)| dif v = O(1\/|sinh Y_m|)$ in game B, show that the integrals for $Q_m^A$ and $Q_m^B$ are $O(rho^(-3) e^(-"Re" X_m))$. Summation gives the claim.

  _The first claim._ Let first $v <= rho^(-1\/2)$. We compare $I$ with $I_0$ by Schwarz's lemma in the variable $ell$. Fix $V$ and $mu = lambda nu$, put
  $U = "Re" mu >= 0.57 x$, and replace $ell$ by a complex variable $k$ with $|k| <= 0.01\/(1 + v)$. So $t = k V$, $lambda$ becomes $lambda_k = 2 "artanh" k$, and $w = k Omega$, $kappa = 1\/Omega$ with
  $Omega^2 = (2 + V^2 (1 + k^4))\/(1 + k^4 + 2 k^4 V^2)$. The height enters through $lambda m = mu - lambda_k\/2$, $X_m = mu - lambda_k$, $Y_m = mu + lambda_k$, $p^(2m+1) = beta^2$ and $p^m = beta e^("artanh" w)$, where
  $ beta = exp(-mu thin Omega thin ("artanh"(w)\/w)/("artanh"(k)\/k)) . $
  The factor $lambda\/2$ of $F_m$ cancels the pole of $1\/w$ or $1\/ell$. This gives a function $I(k)$ that is $I$ at $k = ell$ and $I_0$ at $k = 0$, and we claim that it is analytic with
  $ |I(k)| <= 10 thin e^(-U) min(v, 1\/v) . $ <eq:tiny>
  Since $arg V^2 = -75 degree$, we have $|2 + V^2| >= 0.79 (2 + v^2)$ and $|1 + V^2| >= 0.79 (1 + v^2)$. The relative difference between $Omega^2$ and $2 + V^2$ is below $10^(-7)$, $|w| <= 0.015$ and $|kappa| <= 0.8$, and
  the two quotients in $beta$ differ from $1$ by less than $10^(-4)$. Up to a factor $1 + O(rho^2)$, $mu sqrt(2 + V^2)$ is $x sqrt(Z)$ with
  $Z = 2 e^(110 degree upright(i)) + v^2 e^(35 degree upright(i))$, and
  $ ("Re" sqrt(Z))^2 = (|Z| + "Re" Z)/2 >= ("Im" Z + "Re" Z)/2 >= 0.597 + 0.696 v^2 >= (0.566 (1 + v))^2 . $
  So $|beta| <= e^(-0.56 x (1 + v))$, which makes all terms with $beta$ negligible for $x >= 30$: $|D_m| >= 0.99$, and the last numerator in $Q_m^A$ is at most $2$ in modulus. Since $|lambda_k| <= 0.021$ and
  $Delta(X) = 1 + (1 + V^2) sinh^2 X$, we have $|Delta(mu plus.minus lambda_k)| >= 0.18 (1 + v^2) e^(2U)$, while $|sinh(mu - lambda_k\/2)| <= 0.51 e^U$ and the last bracket in $Q_m^B$ is at most $0.53 (1 + v^2) e^U$. Substitution gives
  @eq:tiny. By Schwarz's lemma for $I(k) - I(0)$,
  $ |I - I_0| &<= 20 thin e^(-U) min(v, 1\/v) dot (rho (1 + v))/0.01 \ &<= 4000 rho^(1\/2) e^(-0.57 x) min(v, 1\/v) <= 4 rho^(1\/2) e^(-x\/3) min(v, 1\/v) . $

  For $v >= rho^(-1\/2)$ we bound $I$ and $I_0$ separately by $10^3 e^(-x\/3)\/v$. For $I_0$ this is @eq:tiny at $k = 0$. For $I$ and $|t| >= 2.8$ it follows from @lem:tail. For $|t| <= 2.8$ the bound for
  $1 - |p|^2$ gives $|p| <= e^(-0.09 W)$. Since $m - 1 >= 14\/rho$ and $W >= 0.99 rho v$, we get $|p|^(m-1) <= e^(-v)$, so $|E p^m| <= 2 v^2 e^(-v)$ is negligible. Moreover $|Delta(X)| >= 0.18 (1 + v^2) e^(2 "Re" X)$ as above, and
  the other factors were bounded in the proof of the second claim. Integration over $u$ gives the first claim.
]

For $rho <= 10^(-12)$ the first claim contributes to @eq:J at most
$ 4/pi integral_0^(10^(-12)) sum_(m > 15\/rho - 1\/2) 10^4 rho^(1\/2) e^(-rho nu\/2) dif rho <= 3 dot 10^(-5), $
and the second at most $(4\/pi) dot 10^(-12) dot 2.1 dot 10^6 <= 3 dot 10^(-6)$. The difference between $f(mu)$ and the average of $f$ in @eq:split is at most $1/(24 (nu - 1\/2)^2) sup |mu^2 f''|$. For
$|mu| >= 28$ and $53 degree <= arg mu <= 58.3 degree$ the estimates that led to @eq:tiny still hold at $k = 0$, and integration over $u$ gives
$|f(mu)| <= 20 e^(-"Re" mu)$. By Cauchy's estimate on discs of radius $1$, $|mu^2 f''(mu)| <= 110 |mu|^2 e^(-"Re" mu) <= 0.01$ on our ray for
$|mu| >= 29$. Summed over these $m$ the difference is below $rho$, and its contribution is far below $10^(-10)$. The first two terms of @eq:split and, near
$z = -1$, the terms outside the sum contribute a small multiple of $10^(-12)$. We allow $10^(-4)$ for everything in the range $rho <= 10^(-12)$.

== The total, and what the proof rests on <sec:trust>

#figure(
  placement: auto,
  table(
    columns: 4, align: (left, center, center, left),
    table.hline(stroke: 0.7pt),
    table.header([part of @eq:J at $n = 2500$], [game A], [game B], [see]),
    table.hline(stroke: 0.4pt),
    [near $z = 1$, last two terms of @eq:split], [0.01190], [0.01281], [@sec:one],
    [near $z = 1$, first term of @eq:split], [0.00015], [0.00016], [@sec:one],
    [near $z = -1$], [0.00531], [0.00039], [@sec:minus],
    [middle, up to distance $10^(-6)$ from $e^(upright(i) pi\/4)$], [0.00043], [0.00008], [@sec:middle],
    [terms with $x > 30$], [0.00002], [0.00001], [@sec:far],
    [estimates by hand], [0.00015], [0.00015], [Appendices @sec:middle[], @sec:far[]],
    table.hline(stroke: 0.4pt),
    [total], [*0.01794*], [*0.01356*], [],
    [allowed: $15/32 - c$], [0.02614], [0.01520], [@app:bounds],
    table.hline(stroke: 0.7pt),
  ),
  caption: [Upper bounds for the parts of @eq:J. The bounds are rounded up and the allowed values
    rounded down; the totals were rounded after the addition.],
) <tab:sum>

@tab:sum shows the bounds for the parts of @eq:J at $n = 2500$. The totals prove @prop:rate, and with it @thm:all. #h(1fr) $square$

Besides the arguments in the text, a reader has to trust four things.

The first is the arithmetic. We compute with discs in the complex plane whose centres and radii are
double-precision numbers, and every operation adds a bound for its own rounding error; see @rump2010
for this kind of computation. For the four basic operations and the square root we use only the IEEE
standard. For the exponential, logarithmic, trigonometric and hyperbolic functions of a real argument
we assume a relative error below $2^(-49)$, about eight units in the last place. The library that we
used, that of Julia, aims at about one unit, but we have not proved this.

The second is the code, which is tested but not verified. We compared the disc operations, the
integrands, their $epsilon$-derivatives, the tables of $cal(T)_m$ and the estimates by hand with
$60$-digit arithmetic at random points. We also evaluated the contour integral itself in floating
point. For $n = 3, 10, 40, 100, 300, 500$ this recovers the exact $Q_n$ to within
$1.5 dot 10^(-4)$, the size of the part $rho < 5 dot 10^(-4)$ that we left out in this test.

The third is the computation of the bounds for $c_A$ and $c_B$ in @app:bounds, which makes the same assumption
about the library. The fourth is the computation of @prop:exact for $n <= 2500$, which uses only integers and
the IEEE standard.

The computation for this appendix takes about $15$ minutes on $11$ processor threads, and the one for
$500 < n <= 2500$ in @prop:exact about $45$ minutes on $8$ threads.

We used version 1.13.4 of Julia. @sec:lean lists the parts of the paper that are proved in Lean; @thm:all
itself is not among them.

= A proof by hand that $p_1, p_2 > 1/2$ <app:hand>

The bounds of @app:bounds need a computer. Here we prove weaker bounds by hand. They still give
the cycle in the Brownian limit, and with @cor:walk they give the cycle @eq:cycle for all sufficiently
large $n$. The bounds are also proved in Lean (@sec:lean).

#proposition[
  We have $I_1 <= 0.774$ and $I_2 <= 0.7827$. Both bounds are less than $pi\/4 = 0.78539 dots$, and
  therefore $p_1 > 0.507$ and $p_2 > 0.501$.
] <prop:hand>

The true values are $I_1 approx 0.6939$ and $I_2 approx 0.7113$. For $v > 0$ we write
$ r = sqrt(1 + v^2), quad omega = sqrt(2 + v^2), quad q = 1/r, quad s = v/r, $
so that $s^2 + q^2 = 1$ and $dif s = q^3 dif v$. As $v$ runs through $(0, oo)$, $s$ runs through
$(0, 1)$. Since $cosh^2 x + v^2 sinh^2 x = 1 + r^2 sinh^2 x$, the two kernels are
$ K_1 = s^2 (sinh x)/(1 + r^2 sinh^2 x), quad quad
  K_2 = q^2 (r^2 (cosh x - 1) + 1)/(1 + r^2 sinh^2 x) . $ <eq:Khand>
All integrands are positive, so we may integrate over $x$ first.

== Alice against Bob <sec:handA>

*A bound for $R_1$.* With $C = cosh omega x$ and $S = sinh omega x$ we have
$ 1/omega + (1 - 1/omega) 1/C - R_1 = ((omega - 1)(C - S)(C - 1))/(omega C (omega C + S)) >= 0 . $
Hence $I_1 <= L + J$, where
$ L = integral_0^oo 1/omega integral_0^oo K_1 dif x dif v, quad quad
  J = integral_0^oo (1 - 1/omega) integral_0^oo K_1/(cosh omega x) dif x dif v . $

*The integral $L$.* As a function of $x$, $v/(2 r^3) log ((r cosh x - v)/(r cosh x + v))$ is an
antiderivative of $K_1$. It vanishes at infinity, and at $x = 0$ it equals $-r^(-3) v "arsinh" v$. So
$ L = integral_0^oo (v "arsinh" v)/(r^3 omega) dif v
    = [arctan v/omega + "arsinh" v/sqrt(2) - omega/r "arsinh" v]_0^oo = pi/4 - (log 2)/2 . $
The antiderivative is checked by differentiation. At infinity we used
$"arsinh" (v\/sqrt(2)) - "arsinh" v -> -log sqrt(2)$ and $(omega\/r - 1) "arsinh" v -> 0$.

*The inner integral of $J$.* We claim that
$ integral_0^oo K_1/(cosh omega x) dif x <= s^2 q^2 (pi/4 thin r/omega - 0.109) . $ <eq:innerJ>
Since $t cosh t - sinh t$ increases from $0$, we have $sinh x <= x cosh x <= x cosh omega x$, and so
$K_1 \/ cosh omega x <= s^2 x$. Also $K_1 <= s^2\/(2 r)$, because
$2 r sinh x <= 1 + r^2 sinh^2 x$. We use the first bound for $x <= x_1 := 2\/(5 r)$ and the second
for $x >= x_1$. With $z = omega x_1$ this gives
$ integral_0^oo K_1/(cosh omega x) dif x <= (s^2 x_1^2)/2 + s^2/(2 r omega) (pi/2 - arctan sinh z) . $
Here $arctan sinh z >= z - z^3\/6$. To see this, compare derivatives: $cosh z <= e^(z^2\/2)$ gives
$1\/cosh z >= 1 - z^2\/2$. The right-hand side is therefore at most
$ s^2 q^2 (2/25 + pi/4 thin r/omega - 1/5 + (2 omega^2)/(375 r^2)) . $
As $omega^2 <= 2 r^2$ and $1/5 - 2/25 - 4/375 > 0.109$, this proves @eq:innerJ.

*The outer integral of $J$.* Put $h = r\/omega = (2 - s^2)^(-1\/2)$, so that $1\/omega = q h$.
For $0 <= s <= 1$,
$ h <= 5/7 + (2 s^2)/7 quad "and" quad h^2 >= 1/2 + s^2/4 + s^4/8 . $
The first inequality follows from
$(5 + 2 t)^2 (2 - t) - 49 = (1 - t)(1 + 16 t + 4 t^2) >= 0$ with $t = s^2$, and the second by
truncating a geometric series. We insert both in
$ (1 - q h) (pi/4 h - 0.109) = pi/4 h - 0.109 - q (pi/4 h^2 - 0.109 h) $
and use
$ integral_0^oo s^2 q^2 dif v = pi/4, quad integral_0^oo s^4 q^2 dif v = (3 pi)/16, quad
  integral_0^oo s^k q^3 dif v = 1/(k + 1) . $
The result is
$ J &<= pi/4 (5/7 dot pi/4 + 2/7 dot (3 pi)/16) - 0.109 pi/4
     - pi/4 (1/6 + 1/20 + 1/56) + 0.109 (5/21 + 2/35) \
    &= (13 pi^2)/224 - 0.109 pi/4 - (197 pi)/3360 + 0.109 dot 31/105 < 0.33517 . $
Since $L < 0.43883$, this proves $I_1 <= 0.774$, and $p_1 >= 1 - (2\/pi) dot 0.774 > 0.507$.

== Bob against Carol <sec:handB>

In this game there is less room. We substitute $u = r x$ and write $C = cosh u$, $S = sinh u$ and
$a = omega\/r = sqrt(1 + q^2)$. Then $R_2 = 1\/D$ with
$ D = cosh a u + q/a sinh a u, $
and @eq:Khand becomes
$ K_2 = q^2/2 (1 + e), quad quad e = (1 - r^2 (cosh x - 1)^2)/(1 + r^2 sinh^2 x) . $

#lemma[
  Let $Y = (u^2\/4) e^u$. For $u > 0$,
  $ e/D <= 1/((1 + u^2)(C + q S + q^2 Y)) . $
] <lem:lower>

#proof[
  We may assume $e > 0$. As $r^2 (cosh x - 1)^2 >= r^2 x^4\/4 = q^2 u^4\/4$ and $r sinh x >= u$,
  $ e <= (1 - q^2 u^4\/4)/(1 + u^2) <= 1/((1 + u^2)(1 + q^2 u^4\/4)) . $
  Expand $D$ in powers of $u$, and use $a^(2 j) = (1 + q^2)^j >= 1 + j q^2$ in the even terms and
  $a^(2 j) >= 1$ in the odd ones. This gives
  $ D >= C + q^2 sum_(j >= 1) (j u^(2 j))/((2 j)!) + q S = C + q S + q^2 u/2 S, $
  and hence $D (1 + q^2 u^4\/4) >= C + q S + q^2 ((u\/2) S + (u^4\/4) C)$. It remains to show that
  $(u\/2) S + (u^4\/4) C >= Y = (u^2\/4) (C + S)$, that is, $(2 - u) S + (u^3 - u) C >= 0$.
  For $u >= 2$ the left-hand side is at least $(u^3 - 2 u + 2) C > 0$, because $S <= C$. For $u < 2$
  we use $(3 + u^2) S >= 3 u C$, which holds because the coefficient of $u^(2 j + 1)$ in the difference is
  $4 j (j - 1)\/(2 j + 1)! >= 0$. It is then enough that
  $3 (2 - u) + (u^2 - 1)(u^2 + 3) = u^4 + 2 u^2 - 3 u + 3 > 0$, and $2 u^2 - 3 u + 3$ has negative
  discriminant.
]

#lemma[
  For $0 <= q <= 1$ and $u >= 0$,
  $ 1/(C + q S + q^2 Y) <= (1 - q)/C + q/(e^u + Y) . $
] <lem:chord>

#proof[
  Let $delta = S + Y$, so that $e^u + Y = C + delta$ and $C + q S + q^2 Y = C + q delta - q (1 - q) Y$.
  After multiplication by the denominators, the claim is that
  $ (C + q delta - q (1 - q) Y)(C + (1 - q) delta) - C (C + delta) = q (1 - q) [delta^2 - Y (C + (1 - q) delta)] $
  is non-negative. The bracket is at least
  $delta^2 - Y delta - Y C = S^2 - Y (C - S) = S^2 - u^2\/4 >= 0$.
]

The two lemmas and $C >= 1 + u^2\/2$ give
$ K_2 R_2 <= q^2/2 [1/D + (1 - q)/((1 + u^2)(1 + u^2\/2)) + (q e^(-u))/((1 + u^2)(1 + u^2\/4))] . $ <eq:KR>

*The inner integrals.* We integrate the three terms over $x$, with $dif x = q dif u$.
The function $q arctan(q (omega sinh omega x + cosh omega x))$ is an antiderivative of
$R_2 = 1\/D$, so the first term gives $q (pi\/2 - arctan q)$. For the second, partial fractions give
$ integral_0^oo (dif u)/((1 + u^2)(1 + u^2\/2)) = [2 arctan u - sqrt(2) arctan u/sqrt(2)]_0^oo
  = pi - pi/sqrt(2) =: beta . $
For the third let $P(u) = 10 + 8 u + 9 u^2 + 6 u^3$. We claim that
$ (e^(-u))/((1 + u^2)(1 + u^2\/4)) <= - dif/(dif u) (5.7 e^(-u))/P(u), quad "so that" quad
  integral_0^oo (e^(-u) dif u)/((1 + u^2)(1 + u^2\/4)) <= 0.57 . $ <eq:rho>
The claim says that $5.7 (P + P')(1 + u^2)(4 + u^2) - 4 P^2 >= 0$. Ten times the left-hand side is
$ 104 - 472 u + 1526 u^2 - 1782 u^3 + 1641 u^4 - 1128 u^5 + 99 u^6 + 342 u^7 . $
With $macron(u) = 1 - u$ this polynomial equals
$ 104 macron(u)^7 + 256 u macron(u)^6 + 878 u^2 macron(u)^5 + 2408 u^3 macron(u)^4 + 3973 u^4 macron(u)^3 + 3467 u^5 macron(u)^2 + 1164 u^6 macron(u) + 330 u^7, $
which is positive for $0 <= u <= 1$. In powers of $t = u - 1$ it is
$ 330 + 1146 t + 3413 t^2 + 7452 t^3 + 9456 t^4 + 6648 t^5 + 2493 t^6 + 342 t^7, $
which is positive for $u >= 1$.

*The outer integral.* By @eq:KR and the three inner integrals,
$ I_2 <= 1/2 integral_0^oo [(pi/2 - arctan q) q^3 + beta (q^3 - q^4) + 0.57 q^4] dif v . $
We have $integral_0^oo q^3 dif v = 1$ and $integral_0^oo q^4 dif v = pi\/4$. Integration by
parts, with $q^3 dif v = dif s$, gives
$ integral_0^oo (pi/2 - arctan q) q^3 dif v = pi/2 - integral_0^oo v^2/((1 + v^2)(2 + v^2)) dif v
  = pi/2 - (pi/sqrt(2) - pi/2) = beta . $
Therefore
$ I_2 <= 1/2 (beta + beta (1 - pi/4) + 0.57 pi/4) = beta - pi/8 (beta - 0.57) < 0.7827, $
and $p_2 >= 1 - (2\/pi) dot 0.7827 > 0.501$. This completes the proof of @prop:hand. #h(1fr) $square$

#bibliography("refs.bib", style: "springer-mathphys", title: [References])
