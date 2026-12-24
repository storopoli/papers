// Two random balls meet at least two thirds of the time
// Compile with:  typst compile paper.typ
#import "@preview/cetz:0.4.2": canvas, draw

// ---------------------------------------------------------------- layout
#let title = [Two random balls meet at least two thirds of the time]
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
#show figure.where(kind: image): set block(below: 1.3em)
#show figure.where(kind: table): set block(above: 1.4em, below: 1.4em)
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
  #set par(first-line-indent: 0em, spacing: 0.95em)
  _Proof#if of != none [ of #of]._ #body #h(1fr) $square$
]

// ---------------------------------------------------------------- notation
#let norm(x) = $lr(bar.v.double #x bar.v.double)$
#let blue = rgb("#1f5fa8")
#let orange = rgb("#c4501b")

// ---------------------------------------------------------------- title
#align(center)[
  #text(size: 16pt, weight: "bold")[#title]
  #v(0.9em)
  #text(size: 12pt)[Jose Storopoli]\
  #link("mailto:jose@storopoli.com")[`jose@storopoli.com`]
  #v(0.3em)
  January 2027
]
#v(1.2em)

#block(inset: (x: 2.2em))[
  #set par(first-line-indent: 0em)
  #set text(size: 10pt)
  *Abstract.* Draw four independent points $A, B, C, D$ from any probability law you like, in any
  dimension. We show that the ball with diameter $A B$ misses the ball with diameter $C D$ with
  probability at most $1\/3$. One of the balls lies strictly inside the other with probability at
  most $1\/3$ as well, so in dimension two or more the boundary spheres meet with probability at
  least $1\/3$. The balls can be those of any norm. Every law without atoms on a line gives exactly
  $1\/3$ for each of disjoint, nested and crossing, and in a Euclidean space no other law attains
  any of the three bounds. The proof takes a few lines: of the three ways to pair up four points, at most one gives
  disjoint balls and at most one gives nested balls. In the Euclidean plane this geometric fact is
  known. For standard Gaussian points in the plane the two circles meet with probability exactly
  $pi\/(4 sqrt(2))$. If $n >= 2$ random intervals have independent endpoints with a common law
  without atoms, then some interval meets all the others with probability $2\/3$. We show that this
  does not extend to discs, already for $n = 3$. The bounds and the case of equality are formalised
  in Lean 4, and the code is in the appendix.

  #v(0.4em)
  *Keywords:* random balls, random intervals, distribution-free inequality, matching. \
  *MSC 2020:* 60D05, 60C05, 52A21.
]
#v(0.6em)

// ================================================================ 1
= Introduction

Try to keep two random balls apart. You choose a probability law on $RR^d$, in any dimension
$d$. Four independent points $A, B, C, D$ are drawn from it, and you win if the ball with
diameter $A B$ and the ball with diameter $C D$ have no point in common. You could put the
mass on a few small clusters far apart, or use the room that a high dimension seems to offer.

Neither helps. Whatever the law, you win with probability at most $1\/3$. The line is as good as it
gets: there, every law without atoms wins with probability exactly $1\/3$.

On the line the balls are intervals, and only the order of the four endpoints matters. In the
plane there is no such order, and the probability depends on the law. The bound does not.

The balls need not be Euclidean. Let $E != {0}$ be a separable real normed space with norm
$norm(dot)$, for instance $RR^d$ with any norm. The _ball on $a b$_ is the closed ball with
centre #box[$(a+b)/2$] and radius #box[$norm(a-b)/2$]. Two balls are _disjoint_ if they have no common point
and _nested_ if one of them lies in the interior of the other. Otherwise we say that they
_cross_. Balls that touch from outside or from inside count as crossing. Random points are
_exchangeable_ if permuting them does not change their joint law. Independent points with a
common law are exchangeable. Random points are Borel measurable, and we take $E$ separable so that
sums and norms of several random points are measurable too.

#theorem(breakable: false)[
  Let $A, B, C, D$ be exchangeable random points in $E$, for example independent points with a
  common law.
  #set enum(numbering: "(a)")
  + The balls on $A B$ and $C D$ are disjoint with probability at most $1\/3$.
  + They are nested with probability at most $1\/3$. Hence they cross with probability at least
    $1\/3$. If $dim E >= 2$, this says that their boundary spheres meet with probability at least
    $1\/3$.
  + If $E = RR$ and the four points are almost surely distinct, for example independent with a
    common law without atoms, then the balls are disjoint, nested and crossing with probability
    exactly $1\/3$ each.
] <thm:main>

The proof is in @sec:four. It compares the three ways to pair up four fixed points, and it uses
little more than the triangle inequality.

The bounds are sharp in every space $E$. If the points lie on a line ${p + tau v : tau in RR}$ and are almost surely distinct, then
all lengths in the problem are those of the parameters $tau$ times $norm(v)$, and part (c) applies.
For independent points with a common law in a
Euclidean space there are no other examples. By @thm:equality they attain the bound in (a), or the one in (b),
only if the law has no atoms and is carried by a line. Exchangeable points can attain the bounds off a line: put
the four points of @fig:pairings in a uniformly random order.
The common law matters. If $A, B$ are always close to one point and $C, D$ to another one, the balls
are always disjoint.

Boxes behave in the opposite way. Let all $4d$ coordinates of four points in $RR^d$ be independent with one
law that has no atoms and does not depend on $d$. Then the axis-parallel boxes with opposite corners $A, B$ and $C, D$ meet with
probability $(2\/3)^d$, which tends to $0$ as $d$ grows. The Euclidean balls on $A B$ and $C D$ meet with
probability tending to $1$, if the law has finite variance (@sec:dim).

In @sec:many we look at $n$ balls. @thm:main bounds the expected number of disjoint pairs, but a
well-known theorem about $n$ random intervals fails for discs in the plane.

*Related work.* In the Euclidean plane, the geometric fact behind @thm:main is known. Two threads on
Mathematics Stack Exchange from November 2023, both started by the user Dan, show that two of
the three pairings cannot both give disjoint discs @mse4814564, that they cannot both give nested discs, and that
therefore some pairing gives circles that meet @mse4814723. A second proof of the last statement, by the user
fedja, uses only inner products. These threads do not mention random points or other norms.

The balls on the edges of a matching have been studied as a relative of Tverberg's theorem. Huemer,
Pérez-Lantero, Seara and Silveira @huemer2019 showed that $n$ red and $n$ blue points in the plane have a perfect
red-blue matching whose discs share a point. Pirahmad, Polyanskii and Vasilevskii @pirahmad2021 proved
this in $RR^d$. Bereg et al. @bereg2019 showed that for uncoloured points in the plane the matching of largest
total length has this property, and Soberón and Tang @soberon2020 studied Hamiltonian cycles in place of matchings.
After @lem:four we explain which part of the lemma follows from these results.

Dong, Li and Li @dong2014 proved distribution-free inequalities for two independent points in a Banach
space with a common law, which compare the laws of $X + Y$ and $X - Y$. We searched for @thm:main online, in papers and in
contest problems, and did not find it. Given the geometric fact it takes one line, so we would not
be surprised to learn that it is known.

// ================================================================ 2
= Four points, three pairings <sec:four>

Four points $a, b, c, d in E$ can be paired in three ways, which we write $a b|c d$, $a c|b d$ and
$a d|b c$. To a pairing we attach the three numbers
$ g(a b|c d) = norm(a + b - c - d), quad s(a b|c d) = norm(a-b) + norm(c-d), quad
  t(a b|c d) = lr(|norm(a-b) - norm(c-d)|). $
Here $g$ is twice the distance between the centres of the two balls, $s$ is twice the sum of
their radii, and $t$ is twice the difference of the radii. We call $g$ the _gap_ of the pairing.

#lemma[
  The balls on $a b$ and $c d$ are disjoint if and only if $g > s$, and nested if and only if
  $g < t$. They cross if and only if $t <= g <= s$. If $dim E >= 2$, they cross if and only if
  their boundary spheres have a common point.
] <lem:criteria>

#proof[
  Let the balls have centres $x, y$ and radii $r, r'$. If $norm(x - y) <= r + r'$, the segment from
  $x$ to $y$ contains a common point. If $norm(x-y) > r + r'$, the triangle inequality excludes one.
  On the ball with centre $x$ and radius $r$, the largest distance from $y$ is $norm(x-y) + r$,
  attained on the line through $x$ and $y$ (on any line through $x$ if $x = y$). The interior of a ball is
  the open ball with the same centre and radius, since $E != {0}$. So the first ball lies
  in the interior of the other one if and only if $norm(x-y) + r < r'$. This proves the first two
  claims, and the third follows because $t <= s$.

  Now let $dim E >= 2$. Then $E without {0}$ is path-connected, and so is its image under
  $z |-> x + r z\/norm(z)$, which is the sphere with centre $x$ and radius $r$. On this sphere the
  distance from $y$ takes the values $|norm(x-y) - r|$ and $norm(x-y) + r$, both on the line through
  $x$ and $y$ (on any line through $x$ if $x = y$), and by the triangle inequality no value outside the interval between them. So it
  takes the value $r'$ if and only if $|norm(x-y) - r| <= r' <= norm(x-y) + r$, which is the same as
  $|r - r'| <= norm(x-y) <= r + r'$.
]

#lemma(name: [four points])[
  Let $a, b, c, d in E$. A disjoint pairing has a strictly larger gap than the other two pairings,
  and a nested pairing has a strictly smaller gap than the other two. Hence at most one of the three
  pairings is disjoint, at most one is nested, and at least one is crossing.
] <lem:four>

#proof[
  We have
  $ a + c - b - d = (a - b) + (c - d) quad "and" quad a + d - b - c = (a - b) - (c - d). $
  By the triangle inequality the norms of both vectors lie between
  $t(a b|c d)$ and $s(a b|c d)$, so
  $ t(a b|c d) <= g(a c|b d) <= s(a b|c d) quad "and" quad t(a b|c d) <= g(a d|b c) <= s(a b|c d). $ <eq:sandwich>
  If $a b|c d$ is disjoint, then $g(a b|c d) > s(a b|c d)$ is larger than the other two gaps. If it
  is nested, then $g(a b|c d) < t(a b|c d)$ is smaller than the other two gaps. The same holds for the
  other pairings, by renaming the points.
]

#let P4 = ((0, 0), (1.2, 0.5), (2.6, -0.2), (3.8, 0.6))
#let pairing-panel(i, j, k, l, label, gap) = canvas(length: 0.9cm, {
  import draw: *
  let ball(p, q, col) = {
    let (x, y) = ((p.at(0) + q.at(0)) / 2, (p.at(1) + q.at(1)) / 2)
    let r = calc.sqrt(calc.pow(p.at(0) - q.at(0), 2) + calc.pow(p.at(1) - q.at(1), 2)) / 2
    circle((x, y), radius: r, stroke: 0.8pt + col, fill: col.transparentize(88%))
    line(p, q, stroke: (paint: col, thickness: 0.6pt, dash: "dashed"))
  }
  // common frame, so that the three panels have the same size
  rect((-0.35, -1.75), (4.15, 2.35), stroke: none)
  ball(P4.at(i), P4.at(j), blue)
  ball(P4.at(k), P4.at(l), orange)
  for (n, p, a) in (($a$, P4.at(0), "east"), ($b$, P4.at(1), "south"), ($c$, P4.at(2), "north"), ($d$, P4.at(3), "west")) {
    circle(p, radius: 0.055, fill: black, stroke: none)
    content(p, text(size: 9pt, n), anchor: a, padding: 0.1)
  }
  content((1.9, -2.15), text(size: 9.5pt)[#label])
  content((1.9, -2.65), text(size: 9.5pt)[gap #gap])
})
#figure(
  grid(columns: 3, column-gutter: 1.1em,
    pairing-panel(0, 1, 2, 3, [$a b|c d$, disjoint], $5.20$),
    pairing-panel(0, 2, 1, 3, [$a c|b d$, crossing], $2.73$),
    pairing-panel(0, 3, 1, 2, [$a d|b c$, nested], $0.30$)),
  caption: [Four points in the plane and their three pairings. A disjoint pairing always has the
    largest gap of the three, a nested one always the smallest.],
) <fig:pairings>

In @fig:pairings all three types occur. For the vertices of an equilateral triangle and its centre
all three pairings cross.

#proof(of: [@thm:main])[
  Consider the three events that $A B|C D$, $A C|B D$ and $A D|B C$ are disjoint. By exchangeability
  they have the same probability $p$, and by @lem:four no two of them happen together. So
  $3p <= 1$. The same argument applies to nested pairings. The probability of crossing is therefore
  at least $1 - 1/3 - 1/3$, and @lem:criteria translates this into a statement about spheres.

  Let $E = RR$. Almost surely the four points are distinct. Let $x_1 < x_2 < x_3 < x_4$ be the points in increasing order. Then
  $x_1 x_2|x_3 x_4$ is disjoint, $x_1 x_4|x_2 x_3$ is nested and $x_1 x_3|x_2 x_4$ is crossing. So
  almost surely exactly one of the three pairings is disjoint, and by exchangeability $3p = 1$. The same
  argument applies to nested and to crossing pairings.
]

*What was known.* That at most one pairing is disjoint and at most one is nested was proved for the
Euclidean plane in the discussions @mse4814564 @mse4814723.
The disjoint half also follows from results on matchings. Call $s(a b|c d)$ the length of the pairing, and suppose
that $a b|c d$ is disjoint. By @lem:criteria, @eq:sandwich and the same inequalities with the letters
exchanged, $s(a b|c d) < g(a b|c d) <= min{s(a c|b d), s(a d|b c)}$. In words, a disjoint pairing is
strictly shorter than the other two. This is the computation in the proof of Proposition 1 in the arXiv version of
@bereg2019, which says that in a longest red-blue matching of points in the plane any two discs
meet. The proposition gives the disjoint half as follows. Up to exchanging the two colours, there are two ways to colour $a, b, c, d$ such that
$a$ and $b$ have different colours and so do $c$ and $d$. Each of them allows two red-blue matchings, $a b|c d$ and one of the
other two pairings. As the discs on $a b$ and $c d$ do not meet, the other pairing is the longest one, and its
discs meet. In the plane, Lemma 2 of @huemer2019 can be used in the same way, and Theorem 4 in the arXiv version of
@pirahmad2021 covers the Euclidean spaces $RR^d$. The argument of @bereg2019 works for every norm. It also
settles the case of four points in Problem 21 of the arXiv version of @pirahmad2021. The problem asks whether in every norm there is a perfect
matching whose balls share a point, and whether the longest matching is one. For four points, at least two of the
three matchings have this property, and the longest one is among them. For more than four points we have nothing to add. We have
not found the nested half for norms other than the Euclidean one.

*When is the bound attained?* By the proof of @thm:main, equality in (a) means that almost surely one of the three
pairings is disjoint, and equality in (b) means that almost surely one of them is nested. For independent
points with a common law in a Euclidean space this leaves only the laws without atoms on a line.

#theorem[
  Let $A, B, C, D$ be independent points in the Euclidean space $RR^d$, $d >= 1$, with a common law $mu$. The
  following are equivalent.
  #set enum(numbering: "(a)")
  + The balls on $A B$ and $C D$ are disjoint with probability exactly $1\/3$.
  + They are nested with probability exactly $1\/3$.
  + The law $mu$ has no atoms and is carried by a line.
] <thm:equality>

#proof[
  We have seen after @thm:main that (c) implies (a) and (b). If $mu$ has an atom, then with positive
  probability the four points coincide and all three pairings cross, so neither (a) nor (b) holds.

  Now suppose that $mu$ has no atoms and is not carried by a line. Let $S$ be its support. Every
  neighbourhood of a point of $S$ has positive probability, and $S$ is not contained in a line. Let $a, c, d in S$ be the
  vertices of a triangle, and consider the four points $a, a, c, d$. Two of their pairings are $a c|a d$.
  Its gap is $norm(c - d)$, and the strict triangle inequality gives $t < g < s$. The third pairing
  $a a|c d$ consists of the point $a$ and the ball on $c d$. If the angle at $a$ is acute, then $a$ lies outside this ball, so
  $g > s >= t$. If the angle is obtuse, then $a$ lies in the interior of the ball, so $g < t <= s$. Hence
  $g > t$ holds for all three pairings in the acute case, and $g < s$ in the obtuse case. These strict inequalities remain true for
  any four points close enough to $a, a, c, d$, so they hold for $A, B, C, D$ with positive probability. Therefore a triangle in
  $S$ with an acute angle excludes (b), and one with an obtuse angle excludes (a).

  Every triangle has an acute angle, so (b) fails. For (a) we look for an obtuse angle. As $mu$ has no atoms, $S$ has no isolated
  points. Fix $p in S$. The unit sphere is compact, so there is a unit vector $u$ such that arbitrarily close to $p$
  there are points of $S without {p}$ whose direction from $p$ is at distance less than $1\/4$ from $u$. Choose three such points
  $x, y, z$ with $norm(y - p) < norm(x - p)\/2$ and $norm(z - p) < norm(y - p)\/2$. The directions of $x$ and $y$ have
  distance less than $1\/2$, so their inner product is larger than $1\/2$, and
  $ chevron.l y - p, y - x chevron.r = norm(y - p)^2 - chevron.l y - p, x - p chevron.r
    < norm(y - p) (norm(y - p) - norm(x - p)\/2) < 0. $
  So either the triangle $p y x$ has an obtuse angle at $y$, or $y$ lies on the segment from $p$ to $x$. In the same way, either
  $p z y$ has an obtuse angle at $z$, or $z$ lies on the segment from $p$ to $y$. In the remaining case $p, z, y, x$ lie in
  this order on a line. Take a point $q in S$ outside this line and let $f$ be its foot on the line. If $f$ lies beyond $z$, seen from
  $p$, then the triangle $p z q$ has an obtuse angle at $z$. Otherwise $f$ comes before $y$, and the triangle $x y q$ has an obtuse
  angle at $y$.
]

The balls cross with probability exactly $1\/3$ only if both (a) and (b) hold, so (c) also describes equality in the
third bound of @thm:main.

The theorem can fail for other norms. Take the maximum norm on $RR^2$ and an atomless law on the graph of a
function $f: RR -> RR$ with $|f(x) - f(y)| <= L |x - y|$ for some $L < 1$. Let $p_i = (x_i, f(x_i))$ with
$x_1 < x_2 < x_3 < x_4$. The distance between $p_i$ and $p_j$ is $|x_i - x_j|$. The pairing
$p_1 p_2|p_3 p_4$ is disjoint, because its gap is at least $x_3 + x_4 - x_1 - x_2 > (x_2 - x_1) + (x_4 - x_3)$. The pairing
$p_1 p_4|p_2 p_3$ is nested. Its $t$ is $(x_2 - x_1) + (x_4 - x_3)$, and both coordinates of $p_1 + p_4 - p_2 - p_3$ are smaller
than this in absolute value. So such laws attain both bounds. If $f$ is not affine, for instance
$f(x) = |x|\/2$ with $x$ uniform on $[-1, 1]$, they are not carried by a line.

// ================================================================ 3
= Balls and boxes in many dimensions <sec:dim>

#proposition[
  Let the $4d$ coordinates of $A, B, C, D in RR^d$ be independent with a common law that has no atoms.
  #set enum(numbering: "(a)")
  + The axis-parallel boxes with opposite corners $A, B$ and $C, D$ meet with probability $(2\/3)^d$.
  + If the law has finite variance and stays fixed as $d -> infinity$, the Euclidean balls on $A B$
    and $C D$ cross with probability tending to $1$.
] <prop:dim>

#proof[
  (a) Two boxes meet if and only if their projections to every coordinate axis meet. These are $d$
  independent events, and each has probability $2\/3$ by @thm:main (c).

  (b) Let $sigma^2$ be the variance. It is positive, since a law without atoms is not constant. The coordinates of $A - B$ and $C - D$ have mean $0$ and
  variance $2 sigma^2$, and those of $A + B - C - D$ have mean $0$ and variance $4 sigma^2$. By the
  weak law of large numbers for the squares of the coordinates, $norm(A-B)\/sqrt(d)$ and $norm(C-D)\/sqrt(d)$ tend to $sqrt(2) sigma$ in
  probability, and $norm(A+B-C-D)\/sqrt(d)$ tends to $2 sigma$. So $t\/sqrt(d) -> 0$,
  $g\/sqrt(d) -> 2 sigma$ and $s\/sqrt(d) -> 2 sqrt(2) sigma$, and $t < g < s$ holds with probability
  tending to $1$.
]

Part (a) holds more generally. It is enough that $A, B, C, D$ are independent with a common law whose $d$
coordinates are independent and have no atoms. The coordinates may then have different laws. Uniform points in the cube $[0,1]^d$ satisfy both
parts. For large $d$ the boxes almost never meet and the balls almost always do.

For standard Gaussian points in the plane the three probabilities have closed forms.

#proposition(breakable: false)[
  Let $A, B, C, D$ be independent standard Gaussian points in the Euclidean plane. The discs on $A B$ and
  $C D$ are
  $ "disjoint with probability" quad & 1/2 - (arccos(1\/3))/(4 sqrt(2)) = 0.28239 dots, \
    "nested with probability" quad & 1/2 - (arccos(-1\/3))/(4 sqrt(2)) = 0.16224 dots, \
    "crossing with probability" quad & pi/(4 sqrt(2)) = 0.55536 dots. $
] <prop:gauss>

#proof[
  The vectors $U = (A-B)/sqrt(2)$, $V = (C-D)/sqrt(2)$ and $W = (A+B-C-D)/2$ are independent standard
  Gaussian vectors. By @lem:criteria the discs are disjoint if and only if
  $sqrt(2) norm(W) > norm(U) + norm(V)$, and nested if and only if
  $sqrt(2) norm(W) < |norm(U) - norm(V)|$. In the plane $PP(norm(W) > w) = e^(-w^2\/2)$. For
  $epsilon = plus.minus 1$ put
  $ I_epsilon = EE exp(-(norm(U) + epsilon norm(V))^2 / 4)
    = integral_0^infinity integral_0^infinity u v thin e^(-(u^2 + v^2)\/2 - (u + epsilon v)^2\/4) dif u dif v. $
  Then the discs are disjoint with probability $I_1$ and nested with probability $1 - I_(-1)$. In polar
  coordinates $u = rho cos(phi\/2)$, $v = rho sin(phi\/2)$ with $0 < phi < pi$ the exponent is
  $-rho^2 (3 + epsilon sin phi)\/4$ and $u v dif u dif v = (rho^3 sin phi\/4) dif rho dif phi$. Integration
  over $rho$ gives
  $ I_epsilon = 2 integral_0^pi (sin phi)/(3 + epsilon sin phi)^2 dif phi. $
  For $|e| < 3$ we have the classical integral
  $ J(e) = integral_0^pi (dif phi)/(3 + e sin phi) = (2 arccos(e\/3))/sqrt(9 - e^2), $
  and differentiation under the integral sign gives
  $ I_epsilon = -2 J'(epsilon) = 4/(9 - epsilon^2) - (4 epsilon arccos(epsilon\/3))/(9 - epsilon^2)^(3\/2)
    = 1/2 - (epsilon arccos(epsilon\/3))/(4 sqrt(2)). $
  This gives the first two formulas, and $arccos(1\/3) + arccos(-1\/3) = pi$ gives the third.
]

#figure(
  table(
    columns: 5, align: center,
    table.hline(stroke: 0.7pt),
    table.header([$d$], [disjoint], [nested], [crossing], [boxes meet, $(2\/3)^d$]),
    table.hline(stroke: 0.4pt),
    [1], [0.3333], [0.3333], [0.3333], [0.6667],
    [2], [0.2824], [0.1622], [0.5554], [0.4444],
    table.hline(stroke: 0.3pt),
    [3], [0.2414], [0.0823], [0.6763], [0.2963],
    [5], [0.1819], [0.0227], [0.7954], [0.1317],
    [10], [0.0982], [0.0011], [0.9007], [0.0173],
    table.hline(stroke: 0.7pt),
  ),
  caption: [Standard Gaussian points in $RR^d$ with the Euclidean norm. The rows $d = 1, 2$ and the last
    column are exact values, rounded. The other entries were computed by numerical integration.],
) <tab:gauss>

@tab:gauss gives some values in higher dimensions.

// ================================================================ 4
= More than two balls <sec:many>

Let $X_1, ..., X_(2n)$ be exchangeable points in $E$ and consider the $n$ balls on
$X_1 X_2$, $X_3 X_4$, …, $X_(2n-1) X_(2n)$. By linearity of expectation @thm:main gives the following.

#corollary[
  The expected number of disjoint pairs among the $n$ balls is at most $n(n-1)\/6$, with equality on
  the line if the points are almost surely distinct.
] <cor:pairs>

For intervals much more is true. If the $2n$ endpoints are independent with a common law without
atoms, the probability that some interval meets all the others is exactly $2\/3$, for every $n >= 2$. This is a theorem
of Justicz, Scheinerman and Winkler @justicz1990. Section 4.3 of @iliopoulos2015 has a proof for uniform endpoints, and only the order of
the endpoints matters. For $n = 2$, @thm:main says that $2\/3$ is a lower bound for balls in any normed space. For $n = 3$ this
fails, even for discs in the Euclidean plane.

#proposition(breakable: false)[
  #set enum(numbering: "(a)")
  + Put the six points $(2,4), (2,3), (0,1), (4,0), (0,0), (3,0)$ in a uniformly random order
    $X_1, ..., X_6$. These points are exchangeable, and some disc among those on $X_1 X_2$, $X_3 X_4$ and $X_5 X_6$
    meets the two others with probability $8\/15 < 2\/3$.
  + There is a law on $64$ points of $ZZ^2$ such that for six independent points with this law the
    same probability is
    $ 1426400831/2147483648 = 0.66421 dots < 2/3. $
] <prop:six>

#proof[
  Both parts are finite computations. Two discs on integer points $a b$ and $c d$ are disjoint if and
  only if $sqrt(p) + sqrt(q) < sqrt(m)$, where $p = norm(a-b)^2$, $q = norm(c-d)^2$ and
  $m = norm(a+b-c-d)^2$ are integers. This holds if and only if $m - p - q > 0$ and
  $4 p q < (m - p - q)^2$, which can be decided in integer arithmetic. One of three discs meets the two
  others if and only if at most one of the three pairs of discs is disjoint.

  (a) Of the $15$ perfect matchings of the six points, $8$ have such a disc.

  (b) Take the uniform law on the points $z + (2i - m - 1) v$ with $1 <= i <= m$, for the four choices
  #align(center, table(
    columns: 5, align: center, inset: (x: 8pt, y: 3pt),
    [$z$], [$(251000, -176000)$], [$(-188000, 15000)$], [$(166000, 253000)$], [$(-68000, 155000)$],
    [$v$], [$(-6, 8)$], [$(10, 0)$], [$(5, 9)$], [$(10, 0)$],
    [$m$], [$20$], [$20$], [$20$], [$4$],
  ))
  which form four short rows. The $64^2$ ordered pairs of points give $64^2$ discs. Let $d(u)$ be the number of discs disjoint from
  the disc $u$, put $S = sum_u d(u)^2$, and let $T$ be the number of ordered triples of pairwise disjoint discs. In $3S$ we
  count the triples with exactly two disjoint pairs once and those with three disjoint pairs three times. So $3S - 2T$ of the
  $64^6$ outcomes have at least two disjoint pairs. The program in @app:julia computes
  $ S = 10432454624, quad T = 4111356864, quad 3S - 2T = 23074650144 $
  in exact integer arithmetic, and $1 - 23074650144\/64^6$ is the fraction in the proposition.
]

The theorem on intervals excludes atoms and the law in (b) has them, but this is not the reason for the failure.
Replace each of the $64$ points by the uniform law on a small disc around it. If these discs are small enough, balls that were
disjoint stay disjoint, so the probability in (b) does not increase. Hence it is below $2\/3$ for some laws with a density as well.

We found the law in (b) by computer experiments and do not claim that it is close to optimal. We do not know the
smallest possible probability for $n = 3$, or what happens for large $n$.

*Question.* Is there a constant $c > 0$ such that for every $n$ and every law in the plane, some disc among
the $n$ discs on $2n$ independent points meets all the others with probability at least $c$?

// ================================================================ 5
= What has been checked by computer <sec:check>

We formalised @lem:criteria, @lem:four, @thm:main, @thm:equality, @prop:dim (a), @cor:pairs and @prop:six (a) in Lean 4 with
the library Mathlib. The proofs use only the standard axioms of Lean. @app:lean contains the complete code.

The following is proved on paper only: the sharpness of the bounds for exchangeable points on a line in a
general normed space (for independent points with a common law it is `line_eq` in the code), the example of
exchangeable points off a line, the examples for the maximum norm, @prop:dim (b),
@prop:gauss, and the remark on laws with a density after @prop:six. The formulas of @prop:gauss agree with a simulation of
$10^7$ samples up to sampling error. @prop:six (b) rests on the Julia program in @app:julia and is not formally verified. For three laws on five or six points
the program agrees with direct enumeration, and for the law on $64$ points with a simulation.

// the appendix comes after the references; see the end of the file
// the bibliography style drops URLs, so link the arXiv numbers
#show regex("arXiv:\d{4}\.\d{5}"): it => link("https://arxiv.org/abs/" + it.text.slice(6), it)
#show regex("arXiv:\d{4}\.\d{4}\b"): it => link("https://arxiv.org/abs/" + it.text.slice(6), it)
#show regex("question \d{7}"): it => link("https://math.stackexchange.com/questions/" + it.text.slice(9), it)
#show regex("doi:10\.1080/[\d.]+\d"): it => link("https://doi.org/" + it.text.slice(4), it)
#bibliography("refs.bib", style: "springer-mathphys", title: [References])

// ================================================================ A
#counter(heading).update(0)
#set heading(numbering: "A.1", supplement: [Appendix])

= The Lean code <app:lean>

#show table: set par(justify: false)

This is the complete code. It was checked with Lean 4.37.1 and the Mathlib release v4.37.1. There are five
files. @tab:lean says where to find the results of the paper. In the code, four points are a function `x`
on $0, 1, 2, 3$. `Apart x`, `Nested x` and `Crossing x` are the three relations between the balls on
`x 0, x 1` and `x 2, x 3`, and `gap x` is the number $g$. The three pairings of four points `y` are
`y ∘ pairing i` for $i = 0, 1, 2$. Some statements are for `NullSingletonClass`, which means that single points have probability
zero.

#v(0.6em)
#figure(
  table(
    columns: (auto, 1fr, auto), align: left,
    table.hline(stroke: 0.7pt),
    table.header([result], [name in Lean], [file]),
    table.hline(stroke: 0.4pt),
    [@lem:criteria], [`apart_iff`, `nested_iff`, `crossing_iff`, `crossing_iff_spheres`], [`Geometry`],
    [@lem:four], [`gap_lt_of_apart`, `lt_gap_of_nested`, `at_most_one_apart`, `at_most_one_nested`, `exists_crossing`], [`Geometry`],
    [@thm:main (a)], [`prob_apart_le`, `iid_le`], [`Probability`],
    [@thm:main (b)], [`prob_nested_le`, `prob_crossing_ge`, `prob_spheres_ge`, `iid_le`], [`Probability`],
    [@thm:main (c)], [`prob_line`, `iid_line`], [`Probability`],
    [equality in (a), (b)], [`prob_apart_eq_iff`, `prob_nested_eq_iff`], [`Probability`],
    [@thm:equality], [`prob_apart_eq_iff_line`, `prob_nested_eq_iff_line`, `line_eq`], [`Equality`],
    [@prop:dim (a)], [`prob_boxes_meet`], [`Boxes`],
    [@cor:pairs], [`expected_numApart_le`, `expected_numApart_line`], [`Probability`],
    [@prop:six (a)], [`six_points_prob`, `six_points_exchangeable`], [`SixPoints`],
    table.hline(stroke: 0.7pt),
  ),
  caption: [The results of the paper and their names in the code.],
) <tab:lean>

// The listings are read from the Lean project, so they cannot differ from what was compiled.
#let listing(file) = {
  heading(level: 2, raw(file + ".lean"))
  set par(justify: false, leading: 0.4em, first-line-indent: 0em)
  show raw: set text(font: "DejaVu Sans Mono", size: 6.6pt)
  raw(read("RandomBalls/RandomBalls/" + file + ".lean").trim(), lang: "lean", block: true)
}
#listing("Geometry")
#listing("Probability")
#listing("Equality")
#listing("Boxes")
#listing("SixPoints")

= The Julia program for @prop:six (b) <app:julia>

This program computes the numbers in the proof of @prop:six (b) and runs the checks of it mentioned in @sec:check.
It also counts the matchings of the six points in part (a). An unordered pair of different points stands for two of the $64^2$ ordered
pairs, so it has weight $2$. The program for @tab:gauss and for the simulation of @prop:gauss is not printed here.

#{
  set par(justify: false, leading: 0.4em, first-line-indent: 0em)
  show raw: set text(font: "DejaVu Sans Mono", size: 6.6pt)
  raw(read("code/one_meets_all.jl").trim(), lang: "julia", block: true)
}
