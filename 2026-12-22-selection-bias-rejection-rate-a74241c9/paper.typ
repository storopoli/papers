// Selection explains no more than it rejects
// Compile with:  typst compile paper.typ
#import "@preview/cetz:0.4.2": canvas, draw

// ---------------------------------------------------------------- layout
#let title = [Selection explains no more than it rejects]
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
  _Proof#if of != none [ of #of]._ #body #h(1fr) $square$
]

// ---------------------------------------------------------------- notation
#let Es = $upright(E)_*$
#let Vs = $op("Var")_*$
#let Cs = $op("Cov")_*$
#let Rs = $op("Corr")_*$
#let Vo = $op("Var")_circle.small$
#let Co = $op("Cov")_circle.small$
#let ind = $bb(1)$
#let qed = [#h(1fr) $square$]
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
  *Abstract.* Two traits that are independent in a population can be correlated among the people
  who were selected from it. This is Berkson's paradox. We show that the size of the effect is
  limited by the share of the population that was turned away. If a fraction $1 - alpha$ is
  rejected, and a higher value of one trait never lowers anybody's chance of admission, then
  among the admitted neither trait explains more than a fraction #box[$1 - alpha$] of the variance of
  the other, whatever the distributions and however the traits are coded. Rejecting one person
  in a hundred can therefore create a correlation of $0.1$, and no more. The proof is a few lines
  long. The bound is attained only by the rule "admit whoever has at least one of two
  qualities". If nobody is admitted at a rate above $beta$, the bound improves to
  $1 - alpha\/beta$. For a rule with no monotonicity at all, the partial correlation of the two
  traits given admission is at most $sqrt(max(alpha, 1 - alpha))$, and this is sharp too. All
  the theorems are checked in Lean 4.

  #v(0.4em)
  *Keywords:* selection bias, Berkson's paradox, collider bias, maximal correlation, association
  inequalities. \
  *MSC 2020:* 62H20, 60E15, 62D05.
]
#v(0.6em)

// ================================================================ 1
= Introduction

A school turns away one applicant in a hundred. In the whole pool of applicants two qualities
are independent. How strongly can they be correlated among the ninety-nine who get in?

Some correlation is to be expected. Berkson pointed out in 1946 that two diseases which are
independent in the population can be associated among hospital patients, and the effect now
carries his name; Snoep et al. @snoep2014 tell the history. But the school admits almost
everybody, so one might guess that the effect is negligible. Here is an example where it is
not. Each quality is missing in $10%$ of the applicants, independently, and the school rejects
only those who lack both. That is $1%$ of them, and among the admitted the correlation of the two
qualities is exactly $-0.1$. In a class of a thousand this is three standard errors away from
zero.

The surprise in the other direction is that $0.1$ is the worst that can happen. It does not
matter how the traits are distributed, how the school uses the first one, or how they are turned
into numbers afterwards. As long as a higher value of the second trait never hurts an
applicant, a school that rejects $1%$ creates a correlation of at most $0.1$. In terms of
variance, a share of $1%$ rejected can explain a share of at most $1%$.

Here is the setting. Let $X$ and $Y$ be independent. $X$ takes values in any measurable space, so it may be
a number, a vector, a genome or a complete record. $Y$ is real for now. A person with $X = x$ and
$Y = y$ is admitted with probability $w(x, y) in [0, 1]$, where $w$ is measurable. The averages
$
  a(x) = upright(E) thin w(x, Y), quad b(y) = upright(E) thin w(X, y), quad
  alpha = upright(E) thin w(X, Y) = upright(E) thin a(X) = upright(E) thin b(Y)
$
are the admission rates of the people with $X = x$, of the people with $Y = y$, and of
everybody. We assume $alpha > 0$. A star marks quantities computed among the admitted, whose law
has density $w(x, y)\/alpha$ with respect to the law of $(X, Y)$. Let $beta$ be any number with
$b(Y) <= beta$ almost surely. We can always take $beta = 1$, and always $beta >= alpha$.

#theorem[
  Suppose that $w(x, y)$ is nondecreasing in $y$ for every $x$. Let $f$ and $g$ be measurable
  functions such that $f(X)$ and $g(Y)$ have finite variance among the admitted. Then
  $
    Vs (Es [f(X) | Y]) &<= (1 - alpha / beta) thin Vs f(X), \
    Vs (Es [g(Y) | X]) &<= (1 - alpha / beta) thin Vs g(Y), \
    Rs (f(X), g(Y))^2 &<= 1 - alpha / beta,
  $
  the last one when neither variance is zero. In particular all three hold with the
  rejected share $1 - alpha$ on the right.
] <thm:main>

The left side of the first line is the variance explained by the best possible prediction of
$f(X)$ from $Y$, linear or not. So the theorem bounds an $R^2$, and the title is its short form.

It can also be read backwards. If two traits are independent in the population and have
correlation $r$ in a sample selected by a monotone rule, then the rule rejected at least a
share $r^2$ of the population. Anybody who wants to explain away a correlation of $0.5$ in this way
has to argue that at least a quarter of the population was turned away.

@thm:equality below says that the example of the school is the only kind of example where
the bound $1 - alpha$ is attained, and @thm:partial treats rules that are not monotone. Part of
@thm:main was known: for monotone $g$ the last line follows from an inequality of Fei and
Ferreira Pinto @fei2025. @sec:related says exactly what is theirs and what is new here.

// ================================================================ 2
= Proof of the bound

Let $V = Vs f(X)$ and let $R = Es [Vs (f(X) | Y)]$ be the part of it that $Y$ does not explain.
Let $X'$ be an independent copy of $X$, independent of $Y$, and write $D = (f(X) - f(X'))^2$. The
variance of a random variable is half the mean squared difference of two independent copies. We
use this twice.

Among the admitted, $X$ has density $a(x)\/alpha$ with respect to its original law, so
$ 2 alpha^2 V = upright(E) [D thin a(X) a(X')]. $ <eq:total>
Among the admitted with $Y = y$, it has density $w(x, y)\/b(y)$, and $Y$ itself has density
$b(y)\/alpha$. So
$
  2 alpha R = upright(E) [D thin (w(X, Y) w(X', Y)) / b(Y)]
    >= 1 / beta upright(E) [D thin w(X, Y) w(X', Y)].
$ <eq:within>
For fixed $x$ and $x'$ the functions $w(x, dot)$ and $w(x', dot)$ are both nondecreasing. By
Chebyshev's association inequality they are nonnegatively correlated:
$ upright(E) [w(x, Y) w(x', Y)] >= a(x) a(x'). $ <eq:assoc>
To see this, let $Y'$ be an independent copy of $Y$ and take the mean of
$(w(x, Y) - w(x, Y'))(w(x', Y) - w(x', Y')) >= 0$. Putting the three displays together,
$ 2 alpha R >= 1 / beta upright(E) [D thin a(X) a(X')] = (2 alpha^2) / beta V, $
that is, $R >= (alpha\/beta) V$. Since $Vs (Es [f(X) | Y]) = V - R$, this is the first line of
@thm:main.

For the other two lines, put $h(Y) = Es [f(X) | Y]$. Then
$Cs (f(X), g(Y)) = Cs (h(Y), g(Y))$, and by the Cauchy--Schwarz inequality
$ Cs (f(X), g(Y))^2 <= Vs h(Y) dot Vs g(Y) <= (1 - alpha / beta) thin Vs f(X) dot Vs g(Y). $ <eq:cs>
This is the third line. Now choose $f(X) = Es [g(Y) | X]$. The covariance on the left becomes
$Vs f(X)$, and dividing by it gives the second line. #qed

The monotonicity of $w$ was used only for @eq:assoc. So the theorem holds whenever any two of the
functions $w(x, dot)$ are nonnegatively correlated, and in particular in the following cases.

- $Y$ is a vector of independent real traits and $w$ is nondecreasing in each of them. Then
  @eq:assoc is Harris's inequality, which follows from the case of one trait by induction.
- $Y$ is recorded with an error that is independent of everything else. Treat the error as one
  more coordinate of $Y$ on which $w$ does not depend. Errors in $X$ need no comment, since $X$ can
  be anything.
- $w$ is nonincreasing in $y$ for every $x$. Replace $Y$ by $-Y$.

If $X$ is real too and $w$ is monotone in both arguments, the roles can be exchanged, and
$beta$ can be the smaller of the upper bounds for $a(X)$ and $b(Y)$.

// ================================================================ 3
= The only way to attain it

Fix a set $G$ of values of $X$ and a set $H$ of values of $Y$, and admit everybody with $X in G$ or
$Y in H$. We call this an _or-rule_. Let $s$ and $t$ be the probabilities that the first and the
second quality are missing. The rejected share is $1 - alpha = s t$. Among the admitted, nobody
lacks both, the first is missing with probability $s(1 - t)\/(1 - s t)$ and the second with
probability $t(1 - s)\/(1 - s t)$. The covariance of the two indicators is
$ - (s t (1 - s)(1 - t)) / (1 - s t)^2, $
and their variances are $s(1 - s)(1 - t)\/(1 - s t)^2$ and $t(1 - s)(1 - t)\/(1 - s t)^2$. Hence
$ Rs (ind_G (X), ind_H (Y)) = - sqrt(s t) = - sqrt(1 - alpha). $ <eq:or>
Only the product $s t$ matters. A quality missing in $2%$ of the people and one missing in $50%$
give $-0.1$ just as well.

#theorem[
  Let $0 < alpha < 1$, let $w(x, y)$ be nondecreasing in $y$ for every $x$, and suppose that $f(X)$ and
  $g(Y)$ have finite and positive variance among the admitted. Then
  $Rs (f(X), g(Y))^2 = 1 - alpha$ if and only if the following holds up to null sets: $w$ is an
  or-rule, $w(x, y) = ind{x in G "or" y in H}$, where $H$ is an upper set; $f$ is constant on $G$ and
  constant on its complement; and $g$ is constant on $H$ and constant on its complement.
] <thm:equality>

#proof[
  One direction is @eq:or, because correlations do not change under affine maps, up to the sign.
  For the other, take $beta = 1$ and suppose that every inequality of the last section is an
  equality. We leave out "almost every" where no confusion can arise.

  Equality in @eq:within means that $f$ is constant among the admitted with $Y = y$ whenever
  $b(y) < 1$. Equality in @eq:assoc is needed whenever $f(x) != f(x')$. Two nondecreasing functions
  of $Y$ are uncorrelated only if one of them is constant: otherwise each of them has a cut that
  separates low from high values of $Y$, and with positive probability $Y$ lies above both cuts
  and $Y'$ below both, so that the product before @eq:assoc is not zero. So let $Z$ be the set of
  all $x$ for which $w(x, dot)$ is constant. Outside $Z$, $f$ takes a single value $c_2$.

  Since $alpha < 1$, there are $y$ with $b(y) < 1$. For such $y$, everybody in $Z$ who has any chance
  at all is admitted with positive probability, so $f$ takes a single value $c_1$ on this group, the
  same one for all these $y$. As $f(X)$ is not constant among the admitted, $c_1 != c_2$ and both
  groups have positive probability. Because $f$ is constant among the admitted with $Y = y$, and
  members of $Z$ are among them, nobody outside $Z$ is admitted at a $y$ with $b(y) < 1$.

  Let $H = {y : b(y) = 1}$. It is an upper set, since $b$ is nondecreasing, and everybody with
  $Y in H$ is admitted. If $H$ had probability zero, then $w(x, dot)$ would vanish for all $x$ outside
  $Z$ and would be constant, a contradiction. So $H$ has positive probability, and for $x in Z$ the
  constant $w(x, dot)$ is $1$. We have shown that $w(x, y) = ind{x in Z "or" y in H}$, and that $f$ is
  $c_1$ on $Z$ and $c_2$ elsewhere. Finally, equality in @eq:cs makes $g(Y)$ an affine function of
  $Es [f(X) | Y]$, and this takes one value on $H$ and another one off $H$.
]

The bound $1 - alpha\/beta$ is attained as well. Take an or-rule and keep each person that it
admits with probability $beta$, independently. The law of the admitted does not change, the
largest admission rate is $beta$, and $1 - alpha\/beta$ is again $s t$.

// ================================================================ 4
= Any rule: controlling for admission <sec:any>

Without monotonicity @thm:main fails badly. Let $X$ and $Y$ be independent with values $0$ and $1$,
each equal to $1$ with probability $1%$, and admit whoever has $X = Y$. This rejects less than $2%$ of the
people, and among the admitted the correlation is $1$.

Something survives if the rejected are observed too, and one controls for admission instead of
dropping them. Let $S$ be the indicator of admission. The partial correlation $rho$ of $f(X)$ and
$g(Y)$ given $S$ is the correlation of what is left of them after subtracting the mean of the
group, admitted or rejected, that a person belongs to. If a circle marks quantities computed
among the rejected, this is
$
  rho = W(f, g) / sqrt(W(f, f) W(g, g)), quad
  W(f, g) = alpha Cs (f(X), g(Y)) + (1 - alpha) Co (f(X), g(Y)),
$
with $W(f, f)$ and $W(g, g)$ defined in the same way from the variances. This is the setting of
collider bias: adjusting for a common effect of $X$ and $Y$ creates a correlation between them
@munafo2018.

#theorem[
  Let $0 < alpha < 1$ and let $w$ be any measurable rule. If $f(X)$ and $g(Y)$ have finite
  variance in the population, then
  $ W(f, g)^2 <= max(alpha, 1 - alpha) thin W(f, f) thin W(g, g), $
  so that $|rho| <= sqrt(max(alpha, 1 - alpha))$ when $rho$ is defined. For every $alpha$ there is a
  rule and a pair $f, g$ with equality.
] <thm:partial>

#proof[
  Subtract constants so that $f(X)$ and $g(Y)$ have mean zero in the population, and let
  $p = upright(E) [f(X) w(X, Y)]$ and $q = upright(E) [g(Y) w(X, Y)]$. The group means of $f(X)$ are $p\/alpha$ and
  $-p\/(1 - alpha)$, and similarly for $g(Y)$. Since the covariance in the population is zero, a short
  computation gives
  $
    W(f, g) = - (p q) / (alpha (1 - alpha)), quad
    W(g, g) = op("Var") g(Y) - q^2 / (alpha (1 - alpha)).
  $ <eq:pq>
  We may assume $q >= 0$, otherwise replace $g$ by $-g$.

  Now we make the rule monotone. Write $g(Y) = Q(U)$ in law, where $U$ is uniform on $(0, 1)$ and
  independent of $X$, and $Q$ is the quantile function of $g(Y)$. Let the new rule admit $(x, u)$ if
  $u > 1 - a(x)$. For every $x$ it admits the same share $a(x)$ as before, but now it takes those with
  the largest value of $Q(u)$. So $alpha$, $p$ and $W(f, f)$ stay the same, while $q$ can only
  increase. By @eq:pq this makes $|W(f, g)|$ larger and $W(g, g)$ smaller. It is therefore enough to
  prove the inequality for the new rule.

  The new rule is nondecreasing in $u$ and admits a share $alpha$. Its opposite, which admits the
  rejected, is nonincreasing in $u$ and admits a share $1 - alpha$. @thm:main applies to both, and with
  $M = max(alpha, 1 - alpha)$ it gives
  $
    |W(f, g)| <= sqrt(M) thin (alpha sqrt(Vs f dot Vs g) + (1 - alpha) sqrt(Vo f dot Vo g))
      <= sqrt(M thin W(f, f) thin W(g, g)),
  $
  where the last step is the Cauchy--Schwarz inequality.

  For equality with $alpha <= 1\/2$ take an or-rule and the two indicators. Among the rejected both are
  zero, so $rho = Rs (ind_G (X), ind_H (Y)) = -sqrt(1 - alpha)$. For $alpha >= 1\/2$ exchange the names of the
  admitted and the rejected, which does not change $W$.
]

At best, when half of the people are admitted, the bound is $sqrt(1\/2) approx 0.71$. If almost
everybody or almost nobody is admitted it says very little, and rightly so: with an or-rule that
admits $1%$, the partial correlation is $-0.995$.

// ================================================================ 5
= What the bound says in practice

The bound is a worst case, and typical rules do less. Suppose that $X$ and $Y$ are independent standard
normal and that people are admitted when $X + Y > c$. With $z = c\/sqrt(2)$,
$lambda = phi(z)\/(1 - Phi(z))$ and $delta = lambda (lambda - z)$, the usual formulas for the truncated
normal distribution give $Rs (X, Y) = -delta\/(2 - delta)$. @fig:curves compares the two. When
$1%$, $10%$ and $50%$ are rejected, the normal traits have correlation $-0.03$, $-0.17$ and
$-0.47$, against bounds of $0.10$, $0.32$ and $0.71$.

#figure(
  canvas(length: 1cm, {
    import draw: *
    let (W, H) = (9.2, 5.0)
    let rows = csv("data/gaussian.csv", row-type: dictionary)
    let pt(x, y) = (float(x) * W, float(y) * H)
    set-style(stroke: 0.5pt)
    for k in range(0, 6) {
      let v = k / 5
      line((0, v * H), (W, v * H), stroke: 0.3pt + luma(85%))
      content((-0.15, v * H), anchor: "east", text(size: 9pt)[#calc.round(v, digits: 1)])
      line((v * W, 0), (v * W, -0.08))
      content((v * W, -0.18), anchor: "north", text(size: 9pt)[#calc.round(v * 100)%])
    }
    line((0, 0), (W, 0))
    line((0, 0), pt(0.0001, 0.01), ..rows.map(r => pt(r.rejected, r.worst_case)), (W, H), stroke: 1.3pt + blue)
    line((0, 0), ..rows.map(r => pt(r.rejected, r.gaussian)), stroke: 1.3pt + orange)
    content((0.36 * W, 0.72 * H), anchor: "east", text(size: 9.5pt, fill: blue)[worst case, $sqrt(1 - alpha)$])
    content((0.56 * W, 0.38 * H), anchor: "west", text(size: 9.5pt, fill: orange)[normal traits, $X + Y > c$])
    content((W / 2, -0.85), text(size: 9.5pt)[share of the population rejected])
    content((-1.05, H / 2), angle: 90deg, text(size: 9.5pt)[size of the correlation])
  }),
  caption: [Absolute correlation among the admitted. Blue: the bound of @thm:main with
    $beta = 1$, attained by or-rules. Orange: independent standard normal traits, admitted
    when their sum exceeds a threshold.],
  placement: auto,
) <fig:curves>

Many samples contain only a small part of the population, and then
$1 - alpha$ is close to $1$ and useless. The ratio $alpha\/beta$ can still help, because it does not
change if all admission probabilities are multiplied by the same constant. If no value of $Y$ is
admitted at more than twice the average rate, then $R^2 <= 1\/2$, no matter how small $alpha$ is.

UK Biobank is an example. It invited about $9.2$ million people and $5.45%$ of them took part. By
area deprivation in three groups, the rate was $8.3%$ in the least deprived group and $3.1%$ in the most
deprived one @fry2017. Let $Y$ be the deprivation group, and let $X$ be any trait that is independent of
it among those invited. Suppose also that, for every value of $X$, participation does not increase
with deprivation. Then $1 - alpha\/beta = 1 - 5.45\/8.3 approx 0.34$. Among the participants, the
deprivation group explains at most $34%$ of the variance of any function of $X$, and the
correlation is at most $0.59$. That is still a weak statement. But it uses nothing except two
published rates and the monotonicity assumption, and it covers every such $X$ at once.

Independence in the population and monotonicity in one trait are both needed.
The second can fail in practice, for instance when both very healthy and very ill people are
likely to volunteer. We do not know the right form of @thm:main when the two traits are already
correlated in the population, and we think that this is the question to answer next.

// ================================================================ 6
= Related work <sec:related>

The closest result comes from a different field. Fei and Ferreira Pinto @fei2025 study random walks
on monotone subsets of the hypercube, and for this they prove an "approximate FKG inequality": on
such a set of density $alpha$, two increasing functions have correlation at least $-sqrt(1 - alpha)$
(their Theorem 1.12). It follows from an inequality for two real random variables (their
Theorem 2.2). If
$ P(xi >= s, eta >= t) >= c thin P(xi >= s) thin P(eta >= t) quad "for all" s, t, $ <eq:fei>
then $op("Cov")(xi, eta) >= - sqrt((1 - c) op("Var") xi op("Var") eta)$. This contains a part of
@thm:main. Let $g$ be nondecreasing. Among the admitted, by @eq:assoc applied to $w(x, dot)$ and
$ind{g >= t}$,
$
  P_* (f(X) >= s, g(Y) >= t) >= P_* (f(X) >= s) thin P(g(Y) >= t)
    >= alpha / beta thin P_* (f(X) >= s) thin P_* (g(Y) >= t),
$
so @eq:fei holds with $c = alpha\/beta$. Their theorem, applied to $f$ and to $-f$, gives the third
line of @thm:main for arbitrary $f$ and nondecreasing $g$. As far as we know the other parts are
new: arbitrary $g$, and with it the statements about explained variance, since the best predictor
of $f(X)$ need not be monotone in $Y$; the case of equality; and @thm:partial. The proof above is
also much shorter than theirs, but it proves less. Their inequality does not ask for
independence before selection, and it is attained by laws that do not come from or-rules
(their Example 4). Chang, Sun and Yu @chang2025 give a short proof of another inequality from the
same paper.

The largest correlation of $f(X)$ and $g(Y)$ over all $f$ and $g$ is known as the maximal
correlation, see Peyre @peyre2010. In this language @thm:main says that the maximal correlation of
the two traits among the admitted is at most $sqrt(1 - alpha\/beta)$.

In epidemiology, the size of selection bias has been studied by formulas, simulations and
sensitivity analysis. Nguyen, Dafoe and Ogburn @nguyen2019 derive the bias for binary variables in a
class of models. Munafò et al. @munafo2018 simulate selection into a cohort like UK Biobank and find
that modest influences on participation can give misleading associations. Banack et al. @banack2025
review what drives the magnitude of the bias. Zetterstrom, Sjölander and Waernbaum @zetterstrom2025 study
sharp bounds for causal effects under selection, in terms of sensitivity parameters that the
analyst has to specify. We did not find a bound by the selection rate alone in this literature.

// ================================================================ 7
= Formal proofs and checks

All three theorems are proved in Lean 4 with Mathlib. That includes the version with $beta$, the
explained variances as variances of conditional expectations, the "if and only if" in
@thm:equality, the equality in @thm:partial for every or-rule, and Harris's inequality for any
finite number of independent real traits. The proofs use only the three standard axioms of Lean.
Some smaller things are not formalized: that the bound with $beta$ is attained, the example
with $X = Y$, the numbers for UK Biobank, and the argument in @sec:related that part of @thm:main
follows from the theorem of Fei and Ferreira Pinto. The formula for normal traits behind
@fig:curves is not formalized either; we compared it with a simulation.

We also tested the inequalities on random small populations in exact rational arithmetic. There
was no violation of @thm:main in more than $100000$ cases or of @thm:partial in more than
$32000$, and each of the $2347$ cases with equality in the first test came from an or-rule. The Lean
project, the scripts and their output accompany the paper.

#bibliography("refs.bib", style: "springer-mathphys", title: [References])
