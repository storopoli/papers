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
#show enum: set block(above: 0.9em, below: 0.9em)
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
  January 2027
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
  long. The bound on the correlation of two real traits also follows from an inequality of Fei and
  Ferreira Pinto. New, as far as we know, are the bounds for arbitrary codings of both traits, the case of
  equality, and a bound for arbitrary rules. Equality holds only for the rule "admit whoever has at least one
  of two qualities". For a rule with no monotonicity at all, the partial correlation of the two
  traits given admission is at most $sqrt(max(alpha, 1 - alpha))$, and this is sharp too. If nobody
  is admitted at a rate above $beta$, the first bound improves to $1 - alpha\/beta$. We also treat
  traits that are associated in the population. If both help with admission, selection cannot push
  their correlation below $-sqrt(1 - alpha)$, but it can raise it from almost $0$ to $1$. The
  theorems are checked in Lean 4.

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

Some correlation is to be expected. In 1946 Berkson gave examples of two diseases that are
independent in the population and correlated among hospital patients, see @jiang2017, and the
effect now carries his name. But the school admits almost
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
correlation $r$ among the people admitted by a monotone rule, then the rule rejected at least a
share $r^2$ of the population. Anybody who wants to explain away a correlation of $0.5$ in this way
has to argue that at least a quarter of the population was turned away. (In a finite sample there
is sampling error on top of this.)

A part of @thm:main is known. Fei and Ferreira Pinto @fei2025 study random walks on the hypercube,
and an inequality of theirs implies the third line when $g$ is nondecreasing. So the
bound of $0.1$ for the correlation of two real traits is a consequence of their work, although they do not
speak of selection. For nondecreasing $g$ the second line follows as well. As far as we know, the
following is new.

- The second and third lines of @thm:main for functions $g$ that are not monotone, and the first line.
  The best prediction of $f(X)$ need not be monotone in $Y$, even if $f$ is, so the first line
  does not follow from the known case directly. (If $w$ is monotone in both traits, one can exchange
  them. Then the first line with $1 - alpha$ on the right is known for monotone $f$.)
- @thm:equality, which says that the example of the school is the only kind of example where the
  bound $1 - alpha$ is attained.
- @thm:partial, a sharp bound for rules that need not be monotone. It is about the partial
  correlation given admission, and it rests on an inequality for the two admission rates,
  @lem:cube.

@sec:related says in more detail what is theirs and what is ours.

In practice two traits are rarely independent. @thm:assoc is about traits that are _associated_ in
the population. This is more than being positively correlated; @sec:assoc has the definition, and
an example that shows the difference. If both traits help with admission, the correlation among the
admitted is still at least $-sqrt(1 - alpha)$, however strong it was before. This is again a
consequence of the inequality of Fei and Ferreira Pinto. The correlation can fall a long way. In one of our examples it is
$0.999$ in the population, and $-0.1$ after $1%$ was rejected. This example depends on outliers: the
rejected people have extreme values of both traits, and they alone carry the positive correlation.
Upwards there is no limit at all. A rule that rejects very few people can turn a correlation close
to $0$ into $1$, and our example of this uses outliers as well.

// ================================================================ 2
= Proof of the bound <sec:proof>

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
$Vs f(X)$, and dividing by it gives the second line. (If it is zero, there is nothing to prove.) #qed

There is another way to read this proof. Start from an admitted person with $X = x$. Draw $Y$ from
its law among the admitted with this $x$, and then draw $X''$ from the law of $X$ among the admitted
with this $Y$. By @eq:assoc, the density of $X''$ at $x'$, with respect to the original law of $X$, is
$
  upright(E) [(w(x, Y) w(x', Y)) / (a(x) b(Y))] >= a(x') / beta = alpha / beta dot a(x') / alpha.
$
The last fraction is the density of $X$ among the admitted. So whatever $x$ was, with probability at least
$alpha\/beta$ the new value is a fresh draw from the admitted. This is Doeblin's minorization
condition for Markov chains, see @makur2024. It implies
$Cs (f(X), f(X'')) <= (1 - alpha\/beta) thin Vs f(X)$, and the left side is $Vs (Es [f(X) | Y])$. What is
special to selection is only that monotone rules satisfy the condition, by @eq:assoc.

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
= The only way to attain it <sec:equality>

Fix a set $G$ of values of $X$ and a set $H$ of values of $Y$, and admit everybody with $X in G$ or
$Y in H$. We call this an _or-rule_. Let $s$ and $t$ be the probabilities that the first and the
second quality are missing, and suppose that $0 < s, t < 1$. The rejected share is
$1 - alpha = s t$. Among the admitted, nobody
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
  equality. Let $H = {y : b(y) = 1}$, which is an upper set because $b$ is nondecreasing. We leave out
  "almost every" where no confusion can arise. The equalities say three things.

  + By @eq:within, if $y in.not H$ then $f$ takes a single value on the people $x$ with $w(x, y) > 0$.
  + By @eq:assoc, if $f(x) != f(x')$ then $upright(E)[w(x, Y) w(x', Y)] = a(x) a(x')$.
  + By @eq:cs, $g(Y)$ is an affine function of $Es [f(X) | Y]$.

  Take $x$ and $x'$ with $f(x) != f(x')$. By the first point, $w(x, y) w(x', y) = 0$ for $y in.not H$. The
  sets where $w(x, dot)$ and $w(x', dot)$ are positive are upper sets of the line, so one of them
  contains the other. Therefore one of the two functions, say $w(x, dot)$, vanishes off $H$. On $H$
  both are $1$. So $w(x, dot) = ind_H$ and $w(x, dot) w(x', dot) = w(x, dot)$, and the second point becomes
  $a(x) = a(x) a(x')$ with $a(x) = P(Y in H)$. In words: of two people with different $f$, one is
  admitted exactly on $H$, and the other always, unless $P(Y in H) = 0$.

  If $P(Y in H)$ were zero, then of any two people with different $f$ one would have no chance
  of admission, and $f(X)$ would be constant among the admitted. So $P(Y in H) > 0$. It is also less
  than $1$, since $alpha < 1$. Let $G = {x : a(x) = 1}$. Two members of $G$ have the same $f$, because
  otherwise one of them would be admitted only on $H$. Two people outside $G$ have the same $f$ too,
  because otherwise one of them would be in $G$. So $f$ equals some $c_1$ on $G$ and some $c_2$ off $G$. Both
  groups have positive probability and $c_1 != c_2$, because $f(X)$ is not constant among the
  admitted. Comparing somebody outside $G$ with a member of $G$, we see that everybody outside $G$ is
  admitted exactly on $H$, which means that $w(x, y) = ind{x in G "or" y in H}$. Finally, $Es [f(X) | Y]$ is $upright(E) f(X)$ on $H$ and $c_1$ off $H$, and by
  the third point $g$ has one value on $H$ and one off $H$.
]

With $g(Y) = Es [f(X) | Y]$ or $f(X) = Es [g(Y) | X]$, the theorem also describes the cases of
equality in the first two lines of @thm:main when $beta = 1$.

The bound $1 - alpha\/beta$ is attained as well. Take an or-rule and keep each person that it
admits with probability $beta$, independently. The law of the admitted does not change, the
largest admission rate is $beta$, and $1 - alpha\/beta$ is again $s t$. For $beta < 1$ there are other
cases of equality, which we do not describe. In one of them $X$ and $Y$ are fair coins with values
$0$ and $1$, and $w(0, 0) = 0$, $w(0, 1) = 1\/2$, $w(1, 0) = w(1, 1) = 1$. Then $alpha = 5\/8$ and
$beta = 3\/4$, and the squared correlation among the admitted is $1\/6 = 1 - alpha\/beta$.

// ================================================================ 4
= Any rule: controlling for admission <sec:any>

Without monotonicity @thm:main fails badly. Let $X$ and $Y$ be independent with values $0$ and $1$,
each equal to $1$ with probability $1%$, and admit whoever has $X = Y$. This rejects less than $2%$ of the
people, and among the admitted the correlation is $1$.

What does stay small is the mutual information. The law of the admitted has a density
$w\/alpha <= 1\/alpha$ with respect to the law of $(X, Y)$, which is a product law. So its relative
entropy with respect to a product law is at most $log(1\/alpha)$, and the mutual information of $X$ and
$Y$ among the admitted, which is the smallest such relative entropy, is at most $log(1\/alpha)$ too.
(The logarithm is the natural one.)
This argument is standard; Holenstein uses it for repeated games, in the proof of Lemma 5 of
@holenstein2006. In the
example it gives a mutual information of at most $0.02$, and still the correlation is $1$. Little
information does not mean little correlation.

Something else survives if the rejected are observed too, and one controls for admission instead of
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
  so that $|rho| <= sqrt(max(alpha, 1 - alpha))$ when $rho$ is defined. The bound is sharp: for every
  $alpha$ in $(0, 1)$ there are independent traits, a rule that admits the share $alpha$, and functions $f$
  and $g$ such that $W(f, f)$ and $W(g, g)$ are positive and equality holds.
] <thm:partial>

The proof does not use @thm:main. It rests on the following inequality for the two admission
rates.

#lemma[
  If $alpha >= 1\/2$, then $upright(E) [a(X)^2] dot upright(E) [b(Y)^2] <= alpha^3$.
] <lem:cube>

#proof[
  Let $a$, $a'$, $a''$ be three independent copies of $a(X)$ and let $m = min(a, a')$. Since $w <= 1$, we
  have $w(x, y) w(x', y) <= w(x, y)$, and the same with $x'$. Averaging over $y$ gives
  $upright(E) [w(x, Y) w(x', Y)] <= min(a(x), a(x'))$, and therefore $upright(E) [b(Y)^2] <= upright(E) thin m$. It
  remains to show that $upright(E) [a^2] thin upright(E) thin m <= alpha^3$. Put
  $ T = a a' a'' - m thin a''^2 - (a'' - 1/2) (a a' - m^2), $
  so that
  $ upright(E) thin T = alpha^3 - upright(E) [a^2] thin upright(E) thin m - (alpha - 1/2) (alpha^2 - upright(E) [m^2]). $
  The last product is not negative, because $alpha >= 1\/2$ and $m^2 <= a a'$. So it is enough that
  $upright(E) thin T >= 0$. Rotate the three copies and add up the three versions of $T$. If the values of the
  copies are $x <= y <= z$ in some order, the sum is
  $ 1/2 (y - x) (z - y) + x (z - x) (1 - z) >= 0. $
]

#proof(of: [@thm:partial])[
  Put $s = alpha (1 - alpha)$, $p = op("Cov")(f(X), a(X))$ and $q = op("Cov")(g(Y), b(Y))$. If
  $mu$ is the mean of $f(X)$ in the population, then the means in the two groups are $mu + p\/alpha$
  and $mu - p\/(1 - alpha)$, and similarly for $g(Y)$. Since $f(X)$ and $g(Y)$ are uncorrelated in
  the population, a short computation gives
  $
    W(f, g) = - (p q) / s, quad
    W(f, f) = op("Var") f(X) - p^2 / s, quad
    W(g, g) = op("Var") g(Y) - q^2 / s.
  $ <eq:pq>
  If the admitted and the rejected change places, then $alpha$, $a$ and $b$ become $1 - alpha$, $1 - a$ and
  $1 - b$, while $W$ stays the same. So we may assume $alpha >= 1\/2$. Let $A = op("Var") a(X)$ and
  $B = op("Var") b(Y)$. The lemma says that $(A + alpha^2) (B + alpha^2) <= alpha^3$. Multiplying by
  $1 - alpha$ and rearranging, we get
  $ A B <= alpha (s - A) (s - B), $
  where $s - A = alpha - upright(E) [a(X)^2] >= 0$ and also $s - B >= 0$. By the Cauchy--Schwarz inequality
  $p^2 <= A op("Var") f(X)$ and $q^2 <= B op("Var") g(Y)$. Together with @eq:pq this gives
  $
    s^2 W(f, g)^2 = p^2 q^2 &<= A B op("Var") f(X) op("Var") g(Y) \
      &<= alpha thin (s - A) op("Var") f(X) dot (s - B) op("Var") g(Y)
      <= alpha thin s^2 thin W(f, f) thin W(g, g).
  $

  For equality with $alpha <= 1\/2$ let $X$ and $Y$ be uniform on $[0, 1]$, and take an or-rule in which
  each quality is missing with probability $sqrt(1 - alpha)$, and the two indicators. Among the rejected both are
  zero, so $rho = Rs (ind_G (X), ind_H (Y)) = -sqrt(1 - alpha)$. For $alpha >= 1\/2$ exchange the names of the
  admitted and the rejected.
]

At best, when half of the people are admitted, the bound is $sqrt(1\/2) approx 0.71$. If almost
everybody or almost nobody is admitted it says very little, and rightly so: with an or-rule that
admits $1%$, the partial correlation is $-0.995$.

// ================================================================ 5
= Traits that go together in the population <sec:assoc>

So far $X$ and $Y$ were independent before the selection. Often they are not. Talent and diligence
may go together in the pool of applicants, and one may ask how far selection can move their
correlation. Suppose that both traits help with admission. Then the answer depends on the
direction. A selection that rejects very few people can raise the correlation from almost $0$ to $1$.
But if the traits are associated, in the sense that we define now, it cannot push the correlation below
$-sqrt(1 - alpha)$, which is the same limit as for independent traits.

Let $X$ and $Y$ be real. They are called _associated_ if $phi(X, Y)$ and $psi(X, Y)$ are
nonnegatively correlated for all bounded measurable functions $phi$ and $psi$ that are nondecreasing
in both arguments. Independent traits are associated, which one sees by using Chebyshev's inequality first
for $y$ and then for $x$. Jointly normal traits are associated if and only if their correlation is not
negative. This is a theorem of Pitt, see @koldobsky1995.

#theorem[
  Let $X$ and $Y$ be associated, let $w(x, y)$ be nondecreasing in $x$ and in $y$, and suppose that
  $w <= beta <= 1$. Let $f$ and $g$ be nondecreasing functions such that $f(X)$ and $g(Y)$ have finite and
  positive variance among the admitted. Then
  $ Rs (f(X), g(Y)) >= - sqrt(1 - alpha / beta). $
  In particular the correlation among the admitted is at least $-sqrt(1 - alpha)$.
] <thm:assoc>

Here $beta$ bounds every single chance of admission, and not only the averages $b(y)$ as in
@thm:main. So a correlation of $-0.5$ among the admitted still means that at least a quarter of the
population was turned away, even if we only know that the traits are associated in the
population and that both of them help.

Both assumptions are needed. For the first, a positive correlation is not enough. Let $(X, Y)$ be $(0, 1)$ or
$(1, 0)$ with probability $0.495$ each, and $(-100, -100)$ with probability $0.01$. The correlation is
$0.995$. Turn away only the people with $X = Y = -100$. This rule is nondecreasing in both traits and rejects
$1%$, and among the admitted the correlation is $-1$. For the second, let $X$ and $Y$ be independent
with values $0$ and $1$, let $P(X = 0) = P(Y = 1) = 1%$, and admit whoever has $X != Y$. This rejects
less than $2%$, and the correlation is again $-1$.

The strength of the correlation in the population does not appear in the bound, and it cannot.
Take an or-rule for two independent qualities, missing with probabilities $s$ and $t$. Give a
person the trait $X = 1$ if the first quality is there, $X = 0$ if only the second one is there, and
$X = -M$ if both are missing. Define $Y$ in the same way with the qualities exchanged. Then $X$ and $Y$ are
nondecreasing functions of independent variables, so they are associated. Turn away the people with
$X = Y = -M$. Among the admitted $X$ and $Y$ are the indicators of the two qualities, and by
@eq:or their correlation is $-sqrt(1 - alpha)$. In the population it is $0$ for $M = 0$ and tends to $1$ as
$M$ grows, and it takes every value in between. For $s = t = 1\/10$ and $M = 100$ the correlation is
$0.999$ in the population and $-0.1$ after $1%$ was rejected. That one percent carried all of the
positive correlation.

In the other direction there is no bound. Let $Z$ be a fair coin with values $0$ and $1$, let $D$ and
$D'$ be equal to $1$ with probability $epsilon$ and to $0$ otherwise, all three independent, and put
$X = Z - M D$ and $Y = Z - M D'$ with $M > 1$. These traits are associated too. Admit the people with
$X >= 0$ and $Y >= 0$. This rejects less than $2 epsilon$ of the population. Among the admitted $X = Y$, so the
correlation is $1$. In the population it is $1\/(1 + 4 M^2 epsilon (1 - epsilon))$, which is as small as we like if
$M$ is large.

@thm:assoc follows from an inequality for two random variables.

#lemma(name: [Theorem 2.2 of Fei and Ferreira Pinto @fei2025])[
  Let $xi$ and $eta$ be real random variables with finite variance and let $0 < c <= 1$. If
  $ P(xi >= s, eta >= t) >= c thin P(xi >= s) thin P(eta >= t) quad "for all" s, t, $ <eq:fei>
  then $op("Cov")(xi, eta) >= - sqrt((1 - c) op("Var") xi op("Var") eta)$.
] <lem:fei>

They state it for $0 <= c < 1$. For $c = 0$ it is the Cauchy--Schwarz inequality, and the case $c = 1$ follows by
letting $c$ increase to $1$.

#proof(of: [@thm:assoc])[
  Fix $s$ and $t$. Since $w$ is nonnegative and nondecreasing, so are $phi = w ind{f >= s}$ and
  $psi = w ind{g >= t}$. We have $w >= w^2\/beta$, and $X$ and $Y$ are associated. Therefore
  $
    alpha P_* (f(X) >= s, g(Y) >= t) &= upright(E) [w ind{f >= s} ind{g >= t}]
      >= 1 / beta upright(E) [phi psi] \
    &>= 1 / beta upright(E) phi thin upright(E) psi
      = alpha^2 / beta P_* (f(X) >= s) thin P_* (g(Y) >= t).
  $
  This is @eq:fei for the law of the admitted with $c = alpha\/beta$, and the lemma applies.
]

Fei and Ferreira Pinto prove the lemma by an integral transformation. Here is a second proof. It
shares some steps with theirs: Hoeffding's formula, the two lower bounds for the joint
probabilities, and the function $q$ below. New, as far as we know, are the explicit worst
pair and the coin that describes it.

#proof(of: [@lem:fei])[
  We compare $xi$ and $eta$ with the worst pair that has the same two distributions. For $0 <= u <= 1$
  let $q(u) = (1 - u)\/(1 - c u)$, with $q(1) = 0$. This function is nonincreasing, and
  $q(u) <= v$ means the same as $q(v) <= u$. Let $U$ be uniform on $[0, 1]$, let $W$ be uniform on
  $[0, 1\/c]$ and independent of $U$, and put
  $ V = min(W, q(U)). $
  Given $U = u$, we have $V <= v$ with probability $c v$ if $u < q(v)$, and with probability $1$ if
  $u >= q(v)$. We shall use twice that $q(v) (1 - c v) = 1 - v$. First,
  $
    P(U <= u, V <= v) = c v u + (1 - c v) max(u - q(v), 0) = max(c u v, thin u + v - 1).
  $ <eq:worst>
  For $u = 1$ this is $v$, so $V$ is uniform too. Second, draw $V'$ like $V$, with the same $U$ but a new
  $W$. For $v <= v'$,
  $
    P(V <= v, V' <= v') &= c^2 v v' q(v') + c v (q(v) - q(v')) + 1 - q(v) \
      &= 1 - (1 - c v) q(v) - c v (1 - c v') q(v') = c v v' + (1 - c) v.
  $ <eq:draws>
  So $V$ and $V'$ behave as if a coin had been tossed: with probability $c$ they are independent, and
  with probability $1 - c$ they are equal.

  For $0 < u < 1$ let $x(u)$ be the largest $s$ with $P(xi >= s) >= u$. Then $x(U) >= s$ means that $U <= P(xi >= s)$, so
  $x(U)$ has the distribution of $xi$. Define $y$ in the same way from $eta$. By @eq:worst,
  $ P(x(U) >= s, y(V) >= t) = max(c thin P(xi >= s) P(eta >= t), thin P(xi >= s) + P(eta >= t) - 1), $
  and this is at most $P(xi >= s, eta >= t)$, by @eq:fei and because two events with probabilities $p$
  and $p'$ happen together with probability at least $p + p' - 1$. By Hoeffding's formula
  (see Section 5.1 of @tjostheim2018)
  $
    op("Cov")(xi, eta) = integral integral (P(xi >= s, eta >= t) - P(xi >= s) P(eta >= t)) dif s dif t,
  $
  the pair with the smaller joint probabilities has the smaller covariance, so
  $op("Cov")(xi, eta) >= op("Cov")(x(U), y(V))$. Finally, given $U$, the variables $y(V)$ and $y(V')$ are
  independent and alike. Hence, by @eq:draws,
  $ op("Var") upright(E) [y(V) | U] = op("Cov")(y(V), y(V')) = (1 - c) op("Var") eta, $
  and the Cauchy--Schwarz inequality gives
  $
    op("Cov")(x(U), y(V)) = op("Cov")(x(U), upright(E) [y(V) | U])
      >= - sqrt(op("Var") xi dot (1 - c) op("Var") eta).
  $
]

The proof of @thm:assoc uses only that products of nondecreasing functions behave well. So it also
holds for two nondecreasing functions of any number of associated traits. If $X$ and $-Y$ are
associated and $w$ is nondecreasing in $x$ and nonincreasing in $y$, replace $Y$ by $-Y$: then the
correlation among the admitted is at most $sqrt(1 - alpha\/beta)$.

// ================================================================ 6
= What the bound says in practice <sec:practice>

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
  placement: bottom,
) <fig:curves>

Many samples contain only a small part of the population, and then
$1 - alpha$ is close to $1$ and useless. The ratio $alpha\/beta$ can still help, because it does not
change if all admission probabilities are multiplied by the same constant. If no value of $Y$ is
admitted at more than twice the average rate, then $R^2 <= 1\/2$, no matter how small $alpha$ is.

UK Biobank is an example. It invited about $9.2$ million people. Fry et al. @fry2017 (Web Table 2)
give the numbers by area deprivation, in three groups, for the $8.75$ million of them whose area is
known. Of these, $5.73%$ took part: $8.29%$ in the least deprived group, $5.37%$ in the middle one
and $3.11%$ in the most deprived one. Take these $8.75$ million people as the population. Let $Y$ be the
deprivation group, and let $X$ be any trait that is independent of it in this population. Suppose also
that, for every value of $X$, participation does not increase with deprivation. Then
$1 - alpha\/beta = 1 - 5.73\/8.29 approx 0.31$. Among the participants, the deprivation group explains at
most $31%$ of the variance of any function of $X$, and the correlation is at most $0.56$. That is still a
weak statement. But it uses nothing except published counts, independence and the monotonicity
assumption, and it covers every such $X$ at once.

@thm:main needs independence in the population and monotonicity in one trait.
The second can fail in practice, for instance when both very healthy and very ill people are
likely to volunteer. Without independence, @thm:assoc still limits how negative the correlation can
become, if the traits are associated and both help with admission. An upper limit needs a stronger
assumption than association, as the example with the coin shows, and we do not know a natural one.

// ================================================================ 6
= Related work <sec:related>

The closest results come from a different field. Fei and Ferreira Pinto @fei2025 study random walks
on monotone subsets of the hypercube. We use the numbering of #link("https://arxiv.org/abs/2505.02685")[arXiv:2505.02685]. For a
monotone set of density $alpha$ they prove an "approximate FKG inequality": on
such a set, two increasing functions have correlation at least $-sqrt(1 - alpha)$
(their Theorem 1.12). It follows from @lem:fei, which is their Theorem 2.2. @thm:assoc is the
same statement for associated traits and admission probabilities, with the same proof, and we claim no more for it than
the examples and the second proof of the lemma.

Their inequality also contains a part of @thm:main. Let $g$ be nondecreasing. Among the admitted, by @eq:assoc applied to $w(x, dot)$ and
$ind{g >= t}$, and because $b(Y) <= beta$,
$
  P_* (f(X) >= s, g(Y) >= t) >= P_* (f(X) >= s) thin P(g(Y) >= t)
    >= alpha / beta thin P_* (f(X) >= s) thin P_* (g(Y) >= t),
$
so @eq:fei holds with $c = alpha\/beta$. Their theorem, applied to $f$ and to $-f$, gives the third
line of @thm:main for arbitrary $f$ and nondecreasing $g$. With $f(X) = Es [g(Y) | X]$ it gives the
second line for nondecreasing $g$. It does not give the first line, because the best
prediction of $f(X)$ need not be monotone in $Y$. For instance, let $X$ and $Y$ be uniform on ${0, 1, 2}$.
Admit everybody with $X = 0$, those with $X = 1$ if $Y = 2$, and those with $X = 2$ if $Y >= 1$. Let $f$ be the
indicator of $X = 2$. Then the prediction is $0$, $1\/2$ and
$1\/3$ for $Y = 0, 1, 2$. Only if $X$ is real, $w$ is monotone in both arguments and $f$ is monotone can we
exchange the roles of $X$ and $Y$. Then the first line follows as well, but with a bound for $a(X)$ in
place of $beta$. As far as we know the rest of @thm:main is new, and so are the case of equality and @thm:partial. Equality in
@lem:fei is a different matter, since it is attained by laws that do not come from or-rules
(their Example 4).

They also have a result for functions that need not be monotone, a Poincaré
inequality on monotone sets (their Theorem 1.6). It bounds the variance of a function by the effect of changing one
coordinate at a time. For the square ${0, 1}^2$, that is, for two fair coins, it says the same as
@thm:main with $beta = 1$ and $w$ the indicator of the set: the maximal correlation, which we define below, is at most
$sqrt(1 - alpha)$. For more coordinates we do not know an implication in either direction. Chang, Sun and Yu
@chang2025 give a short proof of this Poincaré inequality with a constant that is worse by a factor of $2$.

The largest correlation of $f(X)$ and $g(Y)$ over all $f$ and $g$ is known as the maximal
correlation, see Peyre @peyre2010. In this language @thm:main says that the maximal correlation of
the two traits among the admitted is at most $sqrt(1 - alpha\/beta)$.

In epidemiology, selection bias has been studied by formulas, simulations and
sensitivity analysis. Jiang and Ding @jiang2017 determine its direction for a binary exposure and a
binary outcome: if both change the chance of selection in the same direction and do not interact
positively, then the odds ratio among the selected is a lower bound for the true one. They do not
bound the size. Nguyen, Dafoe and Ogburn @nguyen2019 derive the bias for binary variables in a
class of models. Munafò et al. @munafo2018 simulate selection into a cohort like UK Biobank and find
that modest influences on participation can give misleading associations. Banack et al. @banack2025
review what drives the magnitude of the bias. Smith and VanderWeele @smith2019 bound the bias of a
causal effect by simple expressions in parameters that the analyst has to specify, and Zetterstrom,
Sjölander and Waernbaum @zetterstrom2025 study sharp bounds of this kind. Zetterstrom and Waernbaum
@zetterstrom2026 describe an "assumption-free" bound that needs only the observed data and the share selected.
We did not find a bound by the selection rate alone in this literature.

// ================================================================ 7
= Formal proofs and checks

All four theorems are proved in Lean 4 with Mathlib. So are @lem:cube, the identities @eq:pq, and
@lem:fei with essentially the proof given here. The program uses only the three standard axioms of Lean. It is
available at #link("https://github.com/storopoli/papers")[`github.com/storopoli/papers`], together with the
scripts and the output that we mention below.

The Lean statements differ from ours in form. Correlations are written without division: the
third line of @thm:main, for instance, bounds $Cs (f(X), g(Y))^2$ by $1 - alpha\/beta$ times the product of the variances. @thm:main is proved under the hypothesis
@eq:assoc, and a separate lemma derives this hypothesis for monotone rules when $Y$ is real or takes values in
any other linear order. @thm:assoc is stated for two nondecreasing functions of any number of
associated traits. Association is defined there with functions that have values in $[0, 1]$, which is the
same after rescaling, and it is also proved that independent traits are associated.

The following is not formalized.

- In @sec:proof and @sec:equality: the reading with Doeblin's condition, the list of extensions of @thm:main, the exchange of the
  two traits, the minus sign in @eq:or (Lean has the square), and the claims about equality after the proof of @thm:equality.
- In @sec:any: the example with $X = Y$, the bound on the mutual information, and the closed formula at the end of
  the proof of @lem:cube. Lean shows directly that the sum there is not negative.
- In @sec:assoc: the examples, Pitt's theorem, and the upper bound for $X$ and $-Y$.
- In @sec:practice and @sec:related: the formula for normal traits, the numbers for UK Biobank, and the comparison with
  the theorems of Fei and Ferreira Pinto.

We compared the formula for normal traits with a simulation. We also tested the inequalities on
random small populations in exact rational arithmetic, and found no violation. There were more than $100000$ comparisons for
@thm:main, on about $50000$ populations, and more than $32000$ for @thm:partial. Each of the $2347$ cases with
equality in the test with one trait $Y$ came from an or-rule. A lower bound for a correlation can fail only if the
correlation is negative; there were $9118$ such cases for @lem:fei and $765$ for @thm:assoc. @lem:cube held for all of $40000$ random
rules, and the identities @eq:pq for the $39327$ of them with $0 < alpha < 1$. The numerical examples were
computed by script as well.

#heading(numbering: none)[Use of AI]

This paper was made with Claude Opus 5.6, a generative AI model by Anthropic, used through Claude
Code. The model searched the literature, found and wrote the proofs, wrote the Lean program and
the scripts, and drafted the text. The author chose the topic, directed the work, and takes
responsibility for the content.

#set text(size: 10pt)
#bibliography("refs.bib", style: "springer-mathphys", title: [References])
