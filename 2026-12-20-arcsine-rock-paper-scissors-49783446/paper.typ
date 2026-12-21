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
  are exactly fair. The cycle already shows up with three tosses, and exact computation
  confirms it for every $3 <= n <= 300$. In the Brownian limit the two winning probabilities
  are explicit double integrals, and we prove #box[$0.5573 < p_1 < 0.5591$] and
  #box[$0.5464 < p_2 < 0.5479$]. The last zero of the walk, a fifth statistic with the arcsine law,
  beats the time spent positive with probability $1 - 1/pi$ and the time of the maximum with
  probability $2 - 2 log 2$. We conjecture that the cycle holds for all $n >= 3$, and we ask
  whether $p_1$ and $p_2$ have closed forms and which other random walks show the same cycle.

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

It is a classical and still surprising fact that these four numbers have exactly the same
distribution, for every $n$. Sparre Andersen @sparre1953 proved that $Pp$ and $Tp$ are equal in
law for every random walk, and Carol and Dave are the mirror images of Alice and Bob. Divided
by $n$, the common law converges to the arcsine distribution with density
$1 / (pi sqrt(x(1-x)))$ on $(0,1)$. These are the discrete forms of Lévy's arcsine laws for the
time spent positive by a Brownian motion and for the time at which it attains its maximum
@levy1939 @feller1 @morters2010.

Suppose now that two of the players compare their numbers, and that the larger number wins.
Since the two numbers have the same distribution, it is tempting to call this a fair game. It
is not. For random variables $X$ and $Y$ defined on the same probability space, write
$ X beats Y quad "if" quad PP(X > Y) > PP(Y > X), $
and say that $X$ _beats_ $Y$. The purpose of this note is to show that
$ Pp beats Tp beats Pm beats Tm beats Pp, $ <eq:cycle>
while the two diagonal games, Alice against Carol and Bob against Dave, are exactly fair. Four
classical statistics that the arcsine laws declare equal in distribution are thus arranged in a
rock–paper–scissors cycle (@fig:cycle).

The cycle is not an asymptotic subtlety. With three tosses there are eight sequences, and one
can check by hand (@tab:three) that Alice beats Bob on two of them and loses on one, while Bob
beats Carol on four and loses on three. Our results are as follows.

+ _Finite $n$._ For the simple random walk, @eq:cycle holds for every $3 <= n <= 300$, with a margin $PP(X > Y) - PP(Y > X) >= 1/16$ on each edge (@prop:exact). We conjecture that it holds for all $n >= 3$.
+ _Brownian limit._ Let $Ap$ and $Am$ be the times spent positive and negative by a Brownian motion on $[0,1]$, and $tp$, $tm$ the times of its maximum and minimum. Then $PP(Ap > tp) = p_1$ and $PP(tp > Am) = p_2$, where $p_1$ and $p_2$ are explicit double integrals with $0.5573 < p_1 < 0.5591$ and $0.5464 < p_2 < 0.5479$ (@thm:limit). Consequently @eq:cycle holds for all large $n$ (@cor:walk).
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
@steinhaus1959 and were popularised by Efron's dice @gardner1970; see @vuksanovic2020 for a
recent account of which cyclic tuples of probabilities can be realised by independent random
variables. Two features set the present example apart from the dice. First, the four variables
are not designed: they are the statistics singled out by fluctuation theory. Second, they are
identically distributed, so that no player has an advantage that could be read off from a
histogram of scores. The four are of course dependent, being functions of the same tosses, and
for dependent variables a cycle is not hard to manufacture: a uniformly random cyclic rotation
of $(1,2,3)$ gives three identically distributed variables with
$PP(X_1 < X_2) = PP(X_2 < X_3) = PP(X_3 < X_1) = 2/3$. What is perhaps unexpected is to find
such a cycle already present among the arcsine laws.

The joint behaviour of the arcsine-distributed times of Brownian motion has been studied
recently by Hartmann and Majumdar @hartmann2025, who obtained the joint densities of the last
zero with the occupation time and with the time of the maximum, and a Laplace transform for the
pair formed by the occupation time and the time of the maximum; see also @chen2026 for the
Brownian bridge. Those works are concerned with correlations. We are not aware of any previous
study of the order comparisons considered here.

*Organisation.* @sec:discrete treats the coin-tossing game, @sec:brownian the Brownian limit,
and @sec:zero the last zero. @sec:open collects remarks and open problems. The appendices
describe the numerical bounds.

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
non-negative before the peak than negative after it. In both games time on the high side,
adjacent to the peak, competes against time on the low side, on the far side of the peak. The
peak sits in positive territory, the walk needs time to come down from it and needed time to
climb to it, and this is the advantage of the first player in each of the two games. The mirror
image of the same argument, applied at the trough, gives $Pm beats Tm$ and $Tm beats Pp$.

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
programme with $O(n^4)$ operations.

#proposition(breakable: false)[
  For the simple random walk and every $3 <= n <= 300$,
  $ PP(Pp > Tp) - PP(Pp < Tp) >= 1/16 quad "and" quad PP(Tp > Pm) - PP(Tp < Pm) >= 1/16, $
  with equality in both cases for $n = 4$. Hence @eq:cycle holds for all these $n$. For $n = 1$
  and $n = 2$ both differences vanish.
] <prop:exact>

#proof[
  For $n <= 24$ we enumerated all $2^n$ paths in exact integer arithmetic. For $n <= 120$ we
  ran the dynamic programme in exact integer arithmetic, counting paths instead of adding
  probabilities, so for these $n$ there is no rounding. For $121 <= n <= 300$ we ran it in
  double precision. All quantities in it are sums of products of non-negative numbers, so the
  relative rounding error is many orders of magnitude below the margins, the smallest of which
  is $1/16$. The double-precision computation, run for all $n <= 300$, agrees with the exact
  one for $n <= 120$ to eleven decimal places, and the exact dynamic programme agrees with
  the enumeration for $n <= 24$.
]

#let dp = csv("data/exact_dp.csv", row-type: dictionary)
#let f4(x) = { let s = str(calc.round(float(x), digits: 4)); let parts = s.split("."); parts.at(0) + "." + (parts.at(1, default: "") + "0000").slice(0, 4) }
#figure(
  placement: auto,
  table(
    columns: 5,
    align: (right, center, center, center, center),
    table.hline(stroke: 0.7pt),
    table.header([$n$], [$PP(Pp > Tp)$], [$PP(Pp < Tp)$], [$PP(Tp > Pm)$], [$PP(Tp < Pm)$]),
    table.hline(stroke: 0.4pt),
    [3], [$2/8$], [$1/8$], [$4/8$], [$3/8$],
    [4], [$4/16$], [$3/16$], [$8/16$], [$7/16$],
    [5], [$9/32$], [$7/32$], [$17/32$], [$13/32$],
    [6], [$18/64$], [$14/64$], [$33/64$], [$27/64$],
    [8], [$82/256$], [$64/256$], [$136/256$], [$111/256$],
    [10], [$352/1024$], [$278/1024$], [$547/1024$], [$447/1024$],
    ..(20, 50, 100, 200, 300).map(n => {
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
  let (lo, hi) = (calc.ln(3), calc.ln(300))
  let xx(n) = w * (calc.ln(n) - lo) / (hi - lo)
  let yy(p) = h * (p - 0.1) / 0.5
  for p in (0.1, 0.2, 0.3, 0.4, 0.5, 0.6) {
    line((0, yy(p)), (w, yy(p)), stroke: 0.3pt + gray.lighten(50%))
    content((-0.12, yy(p)), text(size: 7.5pt)[#p], anchor: "east")
  }
  for n in (3, 10, 30, 100, 300) {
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
  let rows = dp.filter(r => int(r.n) >= 3)
  line(..rows.map(r => (xx(int(r.n)), yy(float(r.at(wincol))))), stroke: 0.9pt + col)
  line(..rows.map(r => (xx(int(r.n)), yy(float(r.at(losecol))))), stroke: (paint: col, thickness: 0.9pt, dash: "dashed"))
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
    $3 <= n <= 300$, on a logarithmic scale in $n$. Dotted lines mark the Brownian limits.],
) <fig:exact>

@tab:exact and @fig:exact show the probabilities. The gap between winning and losing never
closes, and the computation together with @cor:walk below strongly suggests the following.

#conjecture[
  For the simple random walk, $Pp beats Tp beats Pm beats Tm beats Pp$ for every $n >= 3$.
] <conj:all>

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

#corollary[
  For the simple random walk, as $n -> oo$,
  $ PP(Pp > Tp) &-> p_1, & quad PP(Pp < Tp) &-> 1 - p_1, \
    PP(Tp > Pm) &-> p_2, & quad PP(Tp < Pm) &-> 1 - p_2 . $
  Consequently the cycle @eq:cycle holds for all sufficiently large $n$. The same is true for
  every random walk whose steps are independent, identically distributed and symmetric with
  finite non-zero variance.
] <cor:walk>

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
  $ EE[F; k epsilon <= M < (k+1) epsilon] = EE[F e^(-T_(k epsilon) / 2)] thin PP(T_epsilon > theta)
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
      e^x e^((sigma - 1) z) / D & "if" z <= 0,
      e^(x - z) (cosh omega z + (sigma / omega) sinh omega z) / D quad & "if" 0 <= z <= x. ) $
] <lem:fk>

#proof[
  Call the right-hand side $u(z)$. It is bounded on $(-oo, x]$, continuously differentiable,
  equal to $1$ at $z = x$, and it solves $1/2 u'' + u' = a u$ on $(0, x)$ and
  $1/2 u'' + u' = b u$ on $(-oo, 0)$. By Itô's formula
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

#lemma[
  Conditionally on $xi = x$, for every $t >= 0$,
  $ PP(N_1 > t) &= 2/pi e^x integral_0^oo K_1(x, v) thin e^(-(1 + v^2) t / 2) dif v, \
    PP(N_2 > t) &= 2/pi integral_0^oo K_2(x, v) thin e^(-(1 + v^2) t / 2) dif v . $
  In particular the conditional law of $N_1$ has no atoms, and that of $N_2$ has no atoms other
  than at $0$.
] <lem:mix>

#proof[
  Let $G(t)$ be the right-hand side of the first formula. It is continuous and decreases to
  $0$, so $-dif G$ is a positive measure on $(0, oo)$. For $b >= 0$ and $sigma = sqrt(1 + 2b)$,
  since $(1 + v^2)/2 + b = (v^2 + sigma^2)/2$,
  $ integral_0^oo e^(-b t) (-dif G(t))
    = 2/pi e^x integral_0^oo (v^2 sinh x) / ((cosh^2 x + v^2 sinh^2 x)(v^2 + sigma^2)) dif v
    = e^x / (cosh x + sigma sinh x), $
  by the elementary integral
  $integral_0^oo v^2 dif v / ((v^2 + alpha^2)(v^2 + beta^2)) = pi / (2 (alpha + beta))$ with
  $alpha = coth x$ and $beta = sigma$. By @cor:transforms this is the Laplace transform of
  $N_1$, so $-dif G$ is the law of $N_1$ and $G(t) = PP(N_1 > t)$. For $N_2$ the same
  computation, using also
  $integral_0^oo dif v / ((v^2 + alpha^2)(v^2 + beta^2)) = pi / (2 alpha beta (alpha + beta))$,
  gives the transform
  $ ((cosh x - 1) / sinh x + 1/sigma) / (cosh x + sigma sinh x)
    = EE[e^(-b N_2)] - tanh(x/2), $
  and $tanh(x/2) = lim_(b -> oo) EE[e^(-b N_2)] = PP(N_2 = 0)$.
]

== Proof of @thm:limit

By @eq:exptime and @eq:peakcont, $1 - p_1 = PP(N_1 >= P_2)$. Condition on $xi = x$. Then $N_1$
and $P_2$ are independent and $N_1$ has no atoms, so by @lem:mix, Fubini's theorem and
@cor:transforms with $a = (1 + v^2)/2$, that is $omega = sqrt(2 + v^2)$,
$ PP(N_1 >= P_2 | xi = x) &= 2/pi e^x integral_0^oo K_1(x, v) thin EE[e^(-(1 + v^2) P_2 / 2) | xi = x] dif v \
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
bounds @eq:enclosure are proved in @app:bounds. #h(1fr) $square$

== Proof of @cor:walk

Let $B^((n))_t = S_(floor(n t)) / sqrt(n)$ for $0 <= t <= 1$. By Donsker's theorem
$B^((n))$ converges in distribution to $B$ in the Skorokhod space $D[0,1]$ @billingsley1999.
The maps $f |-> "Leb"{t : f(t) > 0}$, $f |-> "Leb"{t : f(t) < 0}$ and
$f |-> inf{t : f(t) = sup f}$ are continuous at every continuous $f$ whose zero set has
Lebesgue measure zero and whose maximum is attained at a unique time, and almost every Brownian
path has these properties; this is the standard route from Brownian motion to the arcsine laws
for random walks (see Chapter 5 of @morters2010). For the step function $B^((n))$ these three
functionals equal $(Pp - ind{S_n > 0})/n$, $(Pm - ind{S_n < 0})/n$ and $Tp / n$. Hence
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
  $ PP(Ap > g | B_1 > 0) = 1/2 + 1/pi integral_(1/2)^1 (1 - s)^(1/2) s^(-3/2) dif s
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

*All $n$.* @conj:all is open. @cor:walk gives the cycle for all large $n$ and @prop:exact for
$3 <= n <= 300$, but without an effective rate of convergence the two do not meet. A
combinatorial proof would be more satisfying. Sparre Andersen's theorem has bijective proofs,
in which a rearrangement of the steps turns $Pp$ into $Tp$, and @lem:peak reduces each game to
a comparison of one count on each side of the peak. We do not know how to turn either
observation into an injection from the losing paths into the winning ones. The classical
rearrangement, which takes the steps $X_k$ with $S_k > 0$ in decreasing order of $k$ and then
the other steps in increasing order of $k$, turns $Pp$ into $Tp$ but is not such an injection.
For $n = 5$ Alice loses on the path with the steps $-+++-$, where $P_5^+ = 3 < T_5^+ = 4$, and
its image $-++-+$ has $P_5^+ = 2 < T_5^+ = 3$, so she loses there too.

Since $Pp$ and $Tp$ have the same law, they have the same mean. So wherever Alice beats Bob,
her average margin when she wins is smaller than her average margin when she loses: she wins
often and by little, and loses rarely and by a lot. The computations suggest that this is
true at every level. Counting paths of length $n$, we found
$ \#{Tp = v < Pp} & >= \#{Pp = v < Tp}, \
  \#{Pm = v < Tp} & >= \#{Tp = v < Pm} $ <eq:refined>
for every $v$ and every $n <= 120$, in exact integer arithmetic: among the games in which the
smaller score is $v$, the first-named player wins at least as often as they lose. Summing
over $v$ gives @conj:all with weak inequalities. The first inequality in @eq:refined holds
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
and every symmetric step distribution?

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
A proof that Bob beats Carol must therefore use the independence of the steps, and not only
their symmetry.

For steps in the domain of attraction of a symmetric
stable law of index $alpha < 2$ the limits of the two winning probabilities differ from $p_1$
and $p_2$; for Cauchy steps the simulation gives shares of approximately $0.527$ and $0.568$ at
$n = 10^4$. It would be interesting to compute these limits as functions of $alpha$.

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
$PP(L_1 > |B_1|) = PP(B_1 > 0) = 1/2$, while numerically $PP(L_1 > M_1) approx 0.572$. So
$L_1$ beats $M_1$, which beats $|B_1|$ two to one, and yet $|B_1|$ holds its own against $L_1$.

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
  R_1(x, sqrt(2 + w^2 / tanh^2 x)) dif w dif x . $
The factor $w^2 / (tanh^2 x + w^2)$ is increasing in $w$ and decreasing in $x$, and
$1/(1 + w^2)$ and $1/cosh x$ are decreasing. By @cor:transforms, $R_1(x, omega)$ is a Laplace
transform evaluated at $a = (omega^2 - 1)/2$, so it is decreasing in $omega$ and at most $1$.
It is also decreasing in $x$: writing $X = omega x$ and $R_1 = cal(N) / cal(D)$ with
$cal(N) = omega sinh X + cosh X - 1 + omega^2$ and $cal(D) = omega(omega cosh X + sinh X)$, one
finds
$ cal(N)' cal(D) - cal(N) cal(D)' = omega (omega^2 - 1)(1 - omega sinh X - cosh X) <= 0 . $
Since $omega = sqrt(2 + w^2 / tanh^2 x)$ is increasing in $w$ and decreasing in $x$, on a cell
$[x_0, x_1] times [w_0, w_1]$ the integrand is at most
$ w_1^2 / (tanh^2 x_0 + w_1^2) dot 1 / (1 + w_0^2) dot 1 / (cosh x_0) dot
  R_1(x_0, sqrt(2 + w_0^2 / tanh^2 x_1)), $
and at least the expression obtained by exchanging the indices $0$ and $1$.

*Tails.* The lower bounds simply discard the part of the domain outside the grid. For the
upper bounds we use $R_1 <= 1$, so that the integrand of $I_1$ is at most
$1/((1 + w^2) cosh x)$, and $K_2 <= 1/(1 + v^2)$ together with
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
function $e^(-X) - 1$ computed accurately for small $X$), and the sums were inflated,
respectively deflated, by a relative amount $10^(-9)$ to absorb rounding. We have not used
formal interval arithmetic; the bounds are separated from $1/2$ by more than $0.04$.

#bibliography("refs.bib", style: "springer-mathphys", title: [References])
