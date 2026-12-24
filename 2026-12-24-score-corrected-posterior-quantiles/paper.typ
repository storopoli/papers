// SQUIRREL: posterior quantiles from recorded gradients
// Compile with:  typst compile paper.typ
// Every benchmark number in the text is read from data/*.toml and data/*.tsv, which
// code/summary.jl writes.
#import "@preview/cetz:0.4.2": canvas, draw

// ---------------------------------------------------------------- layout
#let title = [SQUIRREL: posterior quantiles and credible intervals from the gradients that HMC already computes]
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
#show table: set par(justify: false)
#show table: set text(hyphenate: false)
#show figure.where(kind: table): set text(size: 10pt)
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
#let remark = thm-env([Remark], italic: false)
#let proof(body, of: none) = block(width: 100%, above: 0.8em, below: 0.9em)[
  #set par(first-line-indent: 0em)
  _Proof#if of != none [ of #of]._ #body #h(1fr) $square$
]

// ---------------------------------------------------------------- notation and numbers
#let ind = $bb(1)$
#let EE = $bb(E)$
#let PP = $bb(P)$
#let RR = $bb(R)$
#let Var = math.op("Var")
#let blue = rgb("#1f5fa8")
#let orange = rgb("#c4501b")
#let S = toml("data/stan_numbers.toml")
#let T = toml("data/turing_numbers.toml")
#let O = toml("data/own_numbers.toml")
#let C = toml("data/compare_numbers.toml")
#let I = toml("data/interval_time.toml")
#let X = toml("data/extra_numbers.toml")
#let E = toml("data/stan_exact_numbers.toml")
#let TE = toml("data/turing_exact_numbers.toml")
// fixed number of decimals, zeros kept
#let dec(x, n) = {
  let s = str(calc.round(float(x), digits: n))
  if n == 0 { return s }
  if not s.contains(".") { s += "." }
  s + "0" * (n - s.split(".").at(1).len())
}
// 12345.6 -> 12,000 (two significant digits, thousands separated); small numbers keep decimals
#let big(x) = {
  if x < 0.1 { return dec(x, if x < 0.01 { 4 } else { 3 }) }
  if x < 1 { return dec(x, 2) }
  if x < 9.95 { return dec(x, 1) }
  if x < 99.5 { return str(calc.round(x)) }
  let e = calc.floor(calc.log(x)) - 1
  let r = str(int(calc.round(x / calc.pow(10, e)) * calc.pow(10, e)))
  let out = ""
  for (i, c) in r.clusters().enumerate() {
    if i > 0 and calc.rem(r.len() - i, 3) == 0 { out += "," }
    out += c
  }
  out
}
#let tens(x) = str(int(calc.round(x / 10)) * 10)
#let sep(n) = if n < 1000 { str(n) } else { str(calc.quo(n, 1000)) + "," + str(calc.rem(n, 1000) + 1000).slice(1) }
#let sci(x) = { let v = float(x); let e = calc.floor(calc.log(v)); [$#dec(v / calc.pow(10.0, e), 1) dot 10^#e$] }
#let fam-count(f) = str(csv("data/families.tsv", delimiter: "\t").slice(1).filter(r => r.at(1).replace(" regression", "") == f).len())
// time to correct every coordinate over the time to run the chain, one value per posterior
#let cost = {
  let t = csv("data/stan_check.tsv", delimiter: "\t")
  let k(h) = t.at(0).position(x => x == h)
  let d = (:)
  for r in t.slice(1) {
    let n = r.at(k("posterior"))
    d.insert(n, d.at(n, default: ()) + (float(r.at(k("d"))) * float(r.at(k("correction_s_per_coord"))) / (float(r.at(k("warmup_s"))) + float(r.at(k("sampling_s")))),))
  }
  d.values().map(v => v.sum() / v.len())
}

// ---------------------------------------------------------------- title
#align(center)[
  #text(size: 17pt, weight: "bold", hyphenate: false)[
    SQUIRREL: \
    posterior quantiles and credible intervals \
    from the gradients that HMC already computes
  ]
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
  *Abstract.* Credible intervals computed with Markov chain Monte Carlo are noisy: fit the same model twice and their end points differ.
  SQUIRREL (score-corrected quantiles and intervals by reusing recorded log-density gradients) makes them more precise without drawing more samples.
  Hamiltonian Monte Carlo and its No-U-Turn sampler (NUTS) compute the gradient of the log posterior density at every draw and then discard it.
  We keep these gradients and use them after the run to correct the estimated quantiles. The sampler does not change, and no further gradients are needed.
  We tested this on #S.posteriors posteriors from the posteriordb collection, each a Bayesian model with its data. On each we ran $40$ chains of $1000$ draws with Stan's NUTS at its default settings,
  and measured how much the end points of $90%$ credible intervals for one or two parameters change from chain to chain. On the #S.good_posteriors posteriors where NUTS mixed well (an effective sample size of at least $100$ per $1000$ draws),
  the median standard error of an end point was #dec(S.inv_plain_sd, 3) posterior standard deviations with the usual estimate and #dec(S.inv_corr_sd, 4) with ours.
  NUTS alone would need about #big(S.ends_median) times as many draws to match this. More than half of the #S.good_posteriors are linear regressions, where the gain is largest. On the other #S.not_linear_posteriors the factor is about #big(S.not_linear_ends_median),
  and on the #S.hierarchical_posteriors hierarchical models among them about #tens(S.hierarchical_ends_median). Correcting an interval takes about #tens(I.interval_ms) ms. The results with Turing.jl are similar. When NUTS mixes poorly the correction can do harm, and there we recommend the usual estimate.
  The correction rests on an identity known in molecular simulation. For a simple version of it, which compares the posterior with a normal distribution, we prove that the variance per independent draw of the corrected probability $PP(x <= q)$ is at most $pi\/8$ times the whitened Fisher divergence between the two,
  for every $q$ and every linear combination $x$ of the parameters. The proofs are checked in Lean.

  #v(0.4em)
  *Keywords:* Markov chain Monte Carlo, Hamiltonian Monte Carlo, credible intervals, control variates, Stein's method. \
  *MSC 2020:* 62F15, 65C05, 62-08.
]
#v(0.6em)

// ================================================================ 1
= Introduction

Bayesian analyses mostly report posterior medians and credible intervals, and these are
quantiles. When the posterior is sampled with Markov chain Monte Carlo (MCMC), a quantile is
estimated by sorting the draws @chen1999, and its error falls like $1\/sqrt(n)$. With $1000$ independent draws the
standard error of the $97.5%$ quantile of a normal posterior is about $8%$ of a posterior standard
deviation. An error of this size rarely changes a conclusion, but it does change the digits in a table, and
two runs of the same model print two different intervals.

Hamiltonian Monte Carlo (HMC), including the No-U-Turn sampler (NUTS) of @hoffman2014 that Stan
@carpenter2017 and Turing @ge2018 use by default, computes the gradient of the log posterior density
at every draw, uses it to move, and throws it away. It is worth keeping. From the draws and their gradients one can
compute, after the run, corrected quantiles and credible intervals with a much smaller variance. No
further gradients are needed, and since the sampler is not touched, the full set of posterior draws is still there for everything else.
We call the method SQUIRREL, for _score-corrected quantiles and intervals by reusing recorded
log-density gradients_, because it hoards gradients.

The identity behind the method is not new. In molecular simulation the
gradient of the log density is the force on the particles, and forces have been used to estimate
densities for two decades @adib2005 @rotenberg2020. We start from the density estimator of Purohit,
Schultz and Kofke @purohit2019, which already contains an arbitrary reference density; our quantile
version is its integral. The general direction field that we use is in Zhang and
Ma @zhangma2012.

Gradients have been used on MCMC output in statistics too. Fan, Brooks and Gelman @fan2006 integrate the gradients recorded at the draws to
estimate the marginal densities and distribution functions of a posterior, in order to judge convergence. Chopin, Lelièvre and Stoltz @chopin2012 bring the
formula for the gradient of a marginal log density from molecular simulation to Bayesian mixtures, to help the sampler move between modes. For posterior means, gradients serve
as control variates @assaraf1999 @mira2013 @oates2017 @south2023, and Papamarkou, Mira and Girolami @papamarkou2014 point out that HMC has already computed them. For probabilities, and hence for quantiles, such control variates
have not looked promising: when the interest is in an indicator function, South and Sutton write in their survey @south2024, gradient-based
control variates "are unlikely to be helpful". For the polynomial control
variates that are used in practice we find the same: quadratic ones are worth about two and a half times as many draws, and linear ones less. The construction from physics turns out to behave very differently.

As far as we know, the following is new.
+ The identity is used to reduce the variance of posterior quantiles and credible intervals.
+ The reference density and the direction field are learned from the same run by one regression, with a safeguard for the
  cases where this goes wrong (@sec:method).
+ For a simple version with a normal reference, the variance of the corrected probability $PP(x_j <= q)$ has a bound that holds for every $q$ at once, in terms of the Fisher
  divergence between the posterior and that normal distribution (@sec:bound).
+ The method is benchmarked on #S.posteriors posteriors with Stan at its default settings, and on #T.posteriors
  of them with Turing.jl (@sec:results).

Every numbered statement in the paper has been proved in the Lean theorem prover @moura2021 with its library
Mathlib @mathlib2020. @sec:lean says what the formal proofs leave out.

// ================================================================ 2
= The identity <sec:identity>

Let $p$ be the posterior density on $RR^d$ and $s = nabla log p$ its score. Models with constrained parameters
are sampled on an unconstrained scale, for example $log sigma$ instead of $sigma$, and $p$ is
the density on that scale. Quantiles pass through monotone transformations, so a quantile of $log sigma$
gives the one of $sigma$.

Fix a coordinate $j$ and a point $q in RR$. We want $P = PP_p (x_j <= q)$. Choose any
_reference_: a positive differentiable probability density $rho$ on the line, with distribution function $F$
and score $r = (log rho)'$. Put
$ f_q (x) = (F(min(x, q)) - F(x) F(q)) / rho(x). $ <eq:stein>
This solves the Stein equation
$ f'_q (x) + r(x) f_q (x) = ind(x <= q) - F(q), quad x != q, $ <eq:steineq>
as one checks by differentiating; see @chenshao2005 for the normal case and @anastasiou2023 for the
many uses of such equations in statistics. It is the only continuous solution for which $f_q rho$ vanishes at $plus.minus infinity$, and for a normal reference it is bounded
(@lem:stein). It is positive, because $F$ lies strictly between $0$ and $1$.

#theorem(breakable: false, name: [after @purohit2019 and @zhangma2012])[
  Let $p$ be positive and differentiable on $RR^d$, and let $u$ be a differentiable vector field with $u_j = 1$. If $f_q (x_j) r(x_j)$ and, for every $k$, each of
  $f_q (x_j) u_k$, $f_q (x_j) u_k s_k$ and $f_q (x_j) partial_k u_k$ is integrable under $p$, then
  $ PP_p (x_j <= q) = F(q) - EE_p [f_q (x_j) (u dot s + "div" u - r(x_j))]. $ <eq:identity>
  The same holds for a linear combination $a dot x$ in place of $x_j$, with a constant $u$ such that $a dot u = 1$.
] <thm:identity>

#proof[
  The divergence of $f_q (x_j) thin p thin u$ is $(f'_q (x_j) + f_q (x_j) (u dot s + "div" u)) p$, because $u_j = 1$. It integrates to
  zero, since the field and its divergence are integrable, and the field is continuous with its only kink at $x_j = q$. So
  $EE_p [f'_q (x_j) + f_q (x_j) (u dot s + "div" u)] = 0$. Replace $f'_q$ by means of @eq:steineq. For $a dot x$, change variables linearly so that it becomes a coordinate.
]

It is not enough that the expectation in @eq:identity exists. If $p$ and $rho$ are standard normal and $u = (1, F(x_2)\/rho(x_2))$, the bracket is $1$ everywhere, and
the right-hand side is too small. The method uses polynomial directions, for which this does not happen when the tails of $p$ are light. Differentiability matters as well. If $p$ has a jump, the
identity fails, and the gradients do not show it (@sec:limits).

The reference does not have to resemble the posterior. A poor $rho$ or a poor $u$ makes the variance of the average in @eq:identity
large, even larger than that of the plain estimate, but the identity stays exact. When both are good the bracket is small at every draw, and so is the error of its average.

To see how this relates to @purohit2019, take $u$ to be the $j$-th unit vector and differentiate
@eq:identity in $q$. Since $partial f_q (x)\/partial q = rho(q) (ind(q <= x) - F(x)) \/ rho(x)$, the marginal density $p_j$ satisfies
$ p_j (q) = rho(q) - EE_p [rho(q) / rho(x_j) (ind(q <= x_j) - F(x_j)) (s_j - r(x_j))], $
which is their Equations (16)–(18) with a different integration constant: they work in a periodic box, whereas here the
density vanishes at infinity.

== How to choose the reference and the direction

Write $T = u dot s + "div" u$. The same integration by parts with a smooth function $phi$ in
place of $f_q$ gives, under similar conditions,
$ EE_p [phi(x_j) T] = -EE_p [phi' (x_j)], $ <eq:score>
so the average of $T$ given $x_j$ is the score of the marginal density $p_j$, whichever $u$ was chosen. This too is known: see Lemma 1 of @fan2006 for a unit vector, Equation (5) of @zhangma2012 for general directions, and Equations (10)–(11) of @chopin2012 for functions of $x$ other than a coordinate.
The natural reference is therefore the
marginal itself. With it, what remains in the bracket of @eq:identity is the part of $T$ that
$x_j$ does not explain, and a good direction $u$ makes this part small. Both can be found by one least-squares fit.

#proposition(name: [the fit is score matching])[
  Let $r$ be differentiable. If @eq:score holds for $phi = r$ and the terms are integrable, then
  $ EE_p [(T - r(x_j))^2] = EE_p [T^2] + EE_p [r(x_j)^2 + 2 r' (x_j)]. $
] <prop:fit>

#proof[
  Expand the square and use @eq:score for the cross term.
]

The last term is twice the objective of Hyvärinen's score matching @hyvarinen2005. For a fixed direction, regressing $T$ on
functions of $x_j$ thus fits the reference to the marginal density without knowing that density or its
normalising constant. For a fixed reference it minimises the mean square of the bracket in @eq:identity.

// ================================================================ 3
= A bound on the variance <sec:bound>

Let $rho$ be the normal density with mean $m_j$ and variance $Sigma_(j j)$ for some
$m in RR^d$ and positive definite $Sigma$, and let $u = Sigma e_j \/ Sigma_(j j)$, where $e_j$ is the $j$-th unit vector. We call this the _basic form_. It is the best choice
when $p$ is normal with mean $m$ and covariance $Sigma$. Let
$ g(x) = s(x) + Sigma^(-1) (x - m), quad D = EE_p [g dot Sigma g]. $ <eq:D>
The vector $g$ is the difference between the score of $p$ and that of the normal distribution, and $D$ is their Fisher
divergence after whitening. A sampler that adapts its mass matrix by the method of @seyboldt2026, as nutpie
does, minimises a divergence of this kind.

#lemma(name: [Lemma 2.2 of @chenshao2005])[
  If $rho$ is the standard normal density, then $0 < f_q (x) <= sqrt(2 pi)\/4$ for all $q$ and $x$.
] <lem:stein>

#theorem[
  Let $D$ be finite. For every point $q$ and every coordinate $j$, the variance of
  $F(q) - f_q (x_j) (u dot s - r(x_j))$ under $p$ is at most $(pi\/8) D$. The same
  bound holds when $x_j$ is replaced by any linear combination $a dot x$ with $a != 0$, with $u = Sigma a\/(a dot Sigma a)$ and $rho$ normal with mean $a dot m$ and
  variance $a dot Sigma a$.
] <thm:bound>

#proof[
  Let $tau^2 = a dot Sigma a$. By substitution, $u dot s - r(a dot x) = (a dot Sigma g)\/tau^2$. Rescaling @lem:stein
  gives $0 < f_q <= tau sqrt(2 pi)\/4$. The variance is at most the second moment, so it is at most
  $(2 pi\/16) thin EE[(a dot Sigma g)^2]\/tau^2$. By the Cauchy–Schwarz inequality $(a dot Sigma g)^2 <= tau^2 thin (g dot Sigma g)$.
]

For a normal posterior with mean $m$ and covariance $Sigma$ we have $g = 0$, and every single draw gives the exact answer. In general one number, which can be estimated from the draws,
bounds the variance of the estimated distribution functions of all linear combinations at all points. The plain estimate $ind(x_j <= q)$ has
variance $P(1 - P)$ per draw, which does not get smaller as the posterior becomes more normal, but $D$ does.
In a regular model with $N$ observations the posterior score differs from that of its normal limit by a relative
amount of order $N^(-1\/2)$, so $D$ should be of order $1\/N$. We have not proved this, but
@sec:scaling checks it numerically.

Three things limit what the bound says. It concerns the estimated probability. The variance of the quantile itself is roughly that of the probability divided by $p_j (q)^2$, which is large in the tails. It improves on
the plain estimate only if $(pi\/8) D < P(1 - P)$, and $D$ adds up over all coordinates. And it is for the basic form and independent draws. The method of the next section learns the reference and the direction, and has no such bound.

// ================================================================ 4
= The method <sec:method>

Given a chain of $n$ draws $x^((1)), ..., x^((n))$ and their scores, we estimate the quantiles of one coordinate in seven steps. The constants were fixed during development and are the same everywhere in this paper.

*1. Split.* Cut the chain into a first and a second half. Fit on one half and average on the other, then swap the halves and
take the mean of the two results.

*2. Fit.* Standardise each coordinate with the mean and standard deviation of the fitting half; write $z_k$ for the standardised
coordinates and $t_k$ for the scores on that scale. Regress $t_j$ by ridge regression on
- direction terms, for every $k != j$: the small set has only $t_k$; the middle set adds $1 + t_k z_k$ and $t_k z_j$; the large set also adds
  $z_j (1 + t_k z_k)$ and $t_k (z_j^2 - 1)$;
- functions of $z_j$: either $1, z_j$ or $1, z_j, tanh z_j, 1\/(1 + z_j^2), z_j\/(1 + z_j^2)$.
Each direction term is $h t_k + partial h\/partial z_k$ for some function $h$. Subtracting the fitted direction terms from $t_j$ therefore gives $u dot s + "div" u$ for a direction field $u$ as in
@thm:identity, and the fitted function of $z_j$ is the score $r$ of the reference. By @prop:fit the regression finds both at once.

The columns are scaled to unit mean square. The direction terms get a ridge penalty of $lambda$ times the number of draws, with $lambda$ equal to $10^(-6)$, $10^(-3)$ or $10^(-1)$, and the functions of $z_j$ are practically unpenalised ($10^(-9)$).
To choose the set of directions, the set of functions and $lambda$, we train all combinations on the first part of the fitting half and keep the one with the smallest squared error on its second part, among those with a coefficient of $z_j$ below $-10^(-3)$. If there is none, we take the simplest combination. A set of
directions is left out if it has at least $n\/4$ columns. The chosen combination is then fitted to the whole half.

*3. Integrate.* Integrate $r$ by the trapezoid rule on a grid from $-12$ to $12$ with step $0.01$, in standardised units, to get $rho$ and $F$, and interpolate linearly between grid points. Draws outside the grid are moved to its end. If the fitted
coefficient of $z_j$ is not below $-10^(-3)$, $rho$ may not be a density, and we take the standard normal reference and keep the direction.

*4. Average.* Average @eq:identity over the other half. No density or normalising constant of $p$ is needed.

*5. Safeguard.* At each point $q$ the correction gets a weight, which is computed inside the fitting half. Fit the chosen combination on the first part, and evaluate the plain and the corrected values at the draws of the second part. Average both in batches of $b = floor(sqrt(n\/4))$ draws, and let $V_0$ and $V_1$ be the
variances of these batch means. If
$ V_1 < 1/4 max(V_0, F(q)(1 - F(q))\/b), $
the weight is $1$. The second term is the variance expected under the reference, for the case that few draws fall on one side of $q$. Otherwise the weight is the number in $[0, 1]$ that minimises the variance of the batch means
of the weighted estimate, and a weight of $0$ gives back the plain estimate. The second part has already served to choose the combination in step 2, so this test is a little optimistic. The draws that are averaged in step 4 play no role in it.

*6. Error bar.* The variance of the average over each half comes from batch means of the values with their weights, with
batches of length $floor(sqrt(n\/2))$ @flegal2010, and the two halves are treated as independent.

*7. Quantile.* For the quantile at level $alpha$ we solve $hat(P)(q) = alpha$, where $hat(P)(q)$ is the estimate from the steps above. It need not increase with $q$, so there can be more than one solution. Fix the weights at their values for the plain quantile and start there. Move up if $hat(P) < alpha$ and down if $hat(P) > alpha$, in steps of a twentieth of a standard deviation, until $hat(P)$ crosses $alpha$,
and bisect the last step. The standard error of the solution is approximately that of
$hat(P)$ divided by the marginal density, as for ordinary MCMC quantiles @doss2014. We test the error bars of $hat(P)$ below, but not those of the quantile.

#proposition(name: [cross-fitting])[
  Let $theta$ be everything that is learned from the fitting half, and let $psi_theta (x)$ be the corrected value at
  the draw $x$. Suppose that each draw in the other half has distribution $p$ and is independent of $theta$, that $EE_p [psi_theta (x)] = P$ for every fixed $theta$, and that $psi_theta (x)$ is integrable jointly in $theta$ and $x$. Then the average of
  $psi_theta$ over the other half has mean $P$.
] <prop:crossfit>

#proof[Condition on $theta$.]

@thm:identity supplies the second assumption for every fitted reference, direction and weight for which its terms are integrable, because a weighted mean of two exact identities
is exact. So at a fixed $q$ fitting causes no bias when the halves are independent. The two halves of one
Markov chain are not quite independent: the draws next to the cut are correlated. We test for bias in @sec:checks.

With several chains, we correct each chain by itself and average the results. This is what our experiments measure, one chain at a time.

The cost is that of up to $18$ small ridge regressions for each half and two more fits, with at most $5(d - 1) + 5$ columns. The
gradients have to be kept, which at least doubles the storage. CmdStan writes them to a file when `diagnostic_file` is set, and
in Turing a callback of a few lines can read them from the state of the sampler. Both store them with the opposite sign.

The correction needs a chain that has explored the posterior. In our first experiments it failed when the chain was slow, so we use it only
when the effective sample size (ESS) of the worst coordinate is at least $100$ per $1000$ draws, and otherwise keep the plain estimate.
We chose the number $100$ after seeing these failures, but before the experiments with Stan and Turing.

// ================================================================ 5
= Experiments <sec:results>

== Design

We use #S.posteriors posteriors from posteriordb @magnusson2024, with between $1$ and $237$ parameters. We took the $57$ for which it stores reference draws and added $18$ others,
mostly hierarchical models that are harder to sample. Of the $75$, #fam-count("linear") are linear regressions, #fam-count("hierarchical") are hierarchical models, and the other #fam-count("other") include logistic regressions, time series and Gaussian processes.

For Stan we took CmdStan 2.40.0 at its default settings, with $1000$ warmup and $1000$ sampling iterations. Each posterior got $40$ independent chains, each
with its own warmup and random starting values. We read the gradients from the diagnostic file that CmdStan can write, and had CmdStan print $18$ digits instead of $8$.

For Turing we took Turing.jl 0.49.1 with `NUTS()`, which means $500$ warmup iterations, and again $1000$ sampling iterations and $40$ chains. We wrote #T.posteriors of the models in Turing and compared each with its Stan program:
at six random points the log densities agree up to a constant, and the gradients agree, to at least nine digits. One difference between the programs got in the way. Where the density cannot be computed, Stan rejects the proposal and goes on, while Turing stops
with an error, and this ended chains in eight of our models. We rewrote these so that they reject such proposals too, before looking at any gain.

There is also an earlier benchmark, on the same $75$ posteriors, with a NUTS sampler that we wrote in Julia. We used it to develop the method, including the safeguard and the ESS cut-off. It has no independent chains: we cut $40$ consecutive blocks of $1000$ draws out of four long chains.
The estimator has not changed since then, so the runs with Stan and Turing are a test with new samplers and new draws, but not with new models.

For each posterior we take up to $10$ coordinates and the levels $5%$, $50%$ and $95%$, and for each level the point $q$ that is the quantile of all chains together. Each chain gives a plain estimate of $PP_p (x_j <= q)$, the fraction
of draws up to $q$, and a corrected one. The _gain_ is the variance of the plain estimates over the $40$ chains divided by
the variance of the corrected ones. At a gain of $100$ the plain method would need $100$ times as many draws for the same precision. The gain of a posterior is the geometric mean over its quantiles.

We sort the posteriors by how well they mix. The ESS of a posterior is that of its worst coordinate per $1000$ draws, from batch means over all chains, and $hat(R)$ is the classical statistic over the $40$ chains. We call the chains of a posterior in disagreement if $hat(R) > 1.05$ for some coordinate.
The protocols for Stan and Turing were written before we saw their results. According to them
the result _holds_ if, among the other posteriors with an ESS of at least $100$, the median gain is at least
$100$ and at most $5%$ of the quantiles are made worse. This was not a demanding test, since we had already seen a median gain of #big(O.good_posterior_median) with our own sampler.

== Main result

#let row(name, N, g) = (name, str(N.at(g + "_posteriors")), big(N.at(g + "_posterior_median")), big(N.at(g + "_posterior_min")), big(N.at(g + "_median")), str(N.at(g + "_worse")) + " of " + sep(N.at(g + "_quantiles")))
#figure(
  placement: auto,
  table(
    columns: 6, align: (left, center, right, right, right, right), inset: (x: 6pt, y: 3.5pt),
    table.hline(stroke: 0.7pt),
    table.header([], [posteriors], [median~gain,\ by~posterior], [smallest,\ by~posterior], [median~gain,\ by~quantile], [quantiles\ made~worse]),
    table.hline(stroke: 0.4pt),
    table.cell(colspan: 6)[_Worst-coordinate ESS at least $100$ per $1000$ draws_],
    ..row([Stan], S, "good"), ..row([Turing], T, "good"), ..row([own sampler], O, "good"),
    table.hline(stroke: 0.4pt),
    table.cell(colspan: 6)[_ESS below $100$_],
    ..row([Stan], S, "low"), ..row([Turing], T, "low"), ..row([own sampler], O, "low"),
    table.hline(stroke: 0.4pt),
    table.cell(colspan: 6)[_Chains that disagree_],
    ..row([Stan], S, "mixed"), ..row([Turing], T, "mixed"),
    table.hline(stroke: 0.7pt),
  ),
  caption: [Gain of the corrected estimates of $PP_p (x_j <= q)$ over the plain ones. In the last group $hat(R) > 1.05$ across the $40$ chains. We did not separate this group for our own sampler, whose
    results come from $40$ blocks of four long chains and not from independent chains.],
) <tab:main>

@tab:main shows the result. With Stan, #S.good_posteriors posteriors reach the cut-off, #S.low_posteriors do not, and in #S.mixed_posteriors the chains disagree. The median gain in the first
group is #big(S.good_posterior_median), so the result holds in the sense of the protocol. Of the #sep(S.good_quantiles) quantiles in this group #S.good_worse were made worse, all in the same
model, a Gaussian process for motorcycle data, and in the worst case the variance grew by a factor of #calc.round(1 / S.good_min, digits: 1). With Turing the median gain is #big(T.good_posterior_median), and
#T.good_worse of #sep(T.good_quantiles) quantiles was made worse. The Turing median is larger because the models that we did not write in Turing have smaller gains. On the #C.common posteriors that mix well with both programs the medians are #big(C.stan_median) for Stan and #big(C.turing_median) for Turing,
and for every one of them the ratio of the two gains lies between #calc.round(C.ratio_min, digits: 2) and #calc.round(C.ratio_max, digits: 1).

#let famrow(name, N, k) = (name, str(N.at(k + "_posteriors")), big(N.at(k + "_posterior_median")), big(N.at(k + "_ends_median")), dec(N.at(k + "_ends_plain_sd"), 3), dec(N.at(k + "_ends_corrected_sd"), 4))
#figure(
  placement: auto,
  table(
    columns: 6, align: (left, center, right, right, right, right), inset: (x: 6pt, y: 3.5pt),
    table.hline(stroke: 0.7pt),
    table.header([], [posteriors], [gain,\ probabilities], [gain,\ end points], [standard error,\ plain], [standard error,\ corrected]),
    table.hline(stroke: 0.4pt),
    table.cell(colspan: 6)[_Stan, ESS at least $100$_],
    ..famrow([linear regressions], S, "linear"), ..famrow([hierarchical], S, "hierarchical"), ..famrow([other], S, "other"),
    table.hline(stroke: 0.4pt),
    table.cell(colspan: 6)[_Turing, ESS at least $100$_],
    ..famrow([linear regressions], T, "linear"), ..famrow([hierarchical], T, "hierarchical"), ..famrow([other], T, "other"),
    table.hline(stroke: 0.7pt),
  ),
  caption: [The gain by type of model. The third column is the median over posteriors of the gain in @tab:main. The last three are medians over the end points of $90%$ credible intervals, for the first and the last coordinate of each posterior, with standard errors in
    posterior standard deviations.],
) <tab:families>

The median hides large differences. A quarter of the gains are below #big(S.good_posterior_q25) and a quarter above #big(S.good_posterior_q75), and @tab:families shows where they come from. More than half of the well-mixing posteriors are linear regressions. Their posteriors are close to normal, and their median gain is #big(S.linear_posterior_median).
For the hierarchical models it is #big(S.hierarchical_posterior_median), and for all #S.not_linear_posteriors posteriors that are not linear regressions #big(S.not_linear_posterior_median). #S.good_posterior_below100 of the #S.good_posteriors posteriors have a gain below $100$.
The very largest gains, up to $10^13$, should not be taken seriously. They belong to the medians of coordinates whose posterior equals their normal prior, because no observation bears on them. The correction is then exact, up to the error of the numerical integration. This is one reason
for reporting medians.

The tails gain less than the centre. Over all quantiles in the group, the median gain is #big(S.good_median_q50) at the $50%$ level, #big(S.good_median_q05) at $5%$ and #big(S.good_median_q95) at $95%$.

#let cols(f) = csv(f, delimiter: "\t")
#let head(t) = { let d = (:); for (i, h) in t.at(0).enumerate() { d.insert(h, i) }; d }
// statements in the text that are not computed from the data
#assert(S.good_worse == 3 and S.ends_worse == 2 and S.good_median > 100)
#assert({
  let t = cols("data/stan_by_posterior.tsv")
  let h = head(t)
  let low = t.slice(1).filter(r => r.at(h.group) == "low")
  t.slice(1).filter(r => r.at(h.group) == "good" and int(r.at(h.worse)) > 0).map(r => r.at(0)) == ("mcycle_gp-accel_gp",) and low.filter(r => r.at(h.family) == "hierarchical").len() == low.len() - 1
})
#figure(
  placement: auto,
  canvas(length: 1cm, {
    import draw: *
    let W = 12.6
    let H = 6.2
    let (x0, x1, y0, y1) = (0.5, 3.75, -1.0, 8.0)
    let X(v) = (calc.log(v) - x0) / (x1 - x0) * W
    let Y(v) = (calc.log(v) - y0) / (y1 - y0) * H
    rect((X(100), 0), (W, H), fill: luma(246), stroke: none)
    for e in range(-1, 9) {
      line((0, (e - y0) / (y1 - y0) * H), (W, (e - y0) / (y1 - y0) * H), stroke: 0.3pt + luma(215))
      content((-0.15, (e - y0) / (y1 - y0) * H), anchor: "east", text(size: 8pt)[$10^#e$])
    }
    line((0, Y(1)), (W, Y(1)), stroke: 0.7pt + luma(90))
    for v in (5, 10, 30, 100, 300, 1000, 3000) {
      line((X(v), 0), (X(v), -0.08), stroke: 0.5pt)
      content((X(v), -0.32), text(size: 8pt)[#v])
    }
    line((X(100), 0), (X(100), H), stroke: (paint: luma(90), thickness: 0.7pt, dash: "dashed"))
    rect((0, 0), (W, H), stroke: 0.5pt)
    for (f, c) in (("data/turing_by_posterior.tsv", orange), ("data/stan_by_posterior.tsv", blue)) {
      let t = cols(f)
      let h = head(t)
      for r in t.slice(1) {
        let (e, g) = (float(r.at(h.ess)), float(r.at(h.gain_geomean)))
        let p = (X(calc.clamp(e, 3.3, 5500)), Y(calc.clamp(g, 0.11, 9e7)))
        if c == blue { circle(p, radius: 0.075, fill: c, stroke: 0.3pt + white) } else { circle(p, radius: 0.08, fill: none, stroke: 0.7pt + c) }
      }
    }
    content((W / 2, -0.8), text(size: 9pt)[ESS of the worst coordinate per $1000$ draws])
    content((-1.15, H / 2), angle: 90deg, text(size: 9pt)[gain])
    circle((0.35, H - 0.35), radius: 0.075, fill: blue, stroke: none)
    content((0.55, H - 0.35), anchor: "west", text(size: 8.5pt)[Stan])
    circle((0.35, H - 0.75), radius: 0.08, fill: none, stroke: 0.7pt + orange)
    content((0.55, H - 0.75), anchor: "west", text(size: 8.5pt)[Turing])
  }),
  caption: [Gain and mixing, one point per posterior. The dashed line is the cut-off; to its left we recommend the plain estimate. Below the solid line at $1$ the
    correction does harm.],
) <fig:ess>

== Credible intervals

All these gains are for probabilities at a fixed point $q$. We also solved for the quantiles themselves, which the protocol did not ask for, in the first and the last coordinate of every posterior.
Over the well-mixing posteriors, the ratio of the two gains has median #dec(S.inv_ratio, 2), and $90%$ of the ratios lie between #dec(S.inv_ratio_p5, 2) and #dec(S.inv_ratio_p95, 2). The median standard error of the end points of a $90%$ credible interval falls from #dec(S.inv_plain_sd, 3) to
#dec(S.inv_corr_sd, 4) posterior standard deviations. The median gain is #big(S.ends_median), and #big(T.ends_median) with Turing. It is smaller than the #big(S.good_posterior_median) in @tab:main because it is a median over end points and leaves out the $50%$ level.
Of the #S.ends end points #S.ends_worse became less precise, both in the motorcycle model, and #S.ends_below100 have a gain below $100$. With Turing #T.ends_worse of #T.ends became less precise.
@fig:intervals shows two examples, one from the middle of the range of gains and one from near the bottom.

Our first solver recomputed the weights at every point $q$. In one chain of the motorcycle model this produced a wrong solution, and the variance for that quantile was five times that of the plain estimate. We changed the solver to the rule in step 7 after seeing that. No median in this section changed.

// the caption of the next figure names the two posteriors, so check that they are still the ones in the files
#let endgain(file) = {
  let q = cols("data/stan_quantiles.tsv")
  let r = cols(file).at(0)
  calc.root(q.filter(x => x.at(0) == r.at(0) and x.at(1) == r.at(1) and x.at(2) != "0.50").map(x => float(x.at(5))).product(), 2)
}
#let (typical, hard) = (endgain("data/fig_typical.tsv"), endgain("data/fig_hard.tsv"))
#assert(cols("data/fig_typical.tsv").at(0).slice(0, 2) == ("mesquite-logmesquite_logva", "1"))
#assert(cols("data/fig_hard.tsv").at(0).slice(0, 2) == ("bball_drive_event_1-hmm_drive_1", "1"))
#let panels(file, name, coord) = {
  let t = cols(file)
  let get(l, k) = t.filter(r => r.at(2) == l).map(r => float(r.at(k)))
  let all = get("0.05", 4) + get("0.95", 4)
  let (lo, hi) = (calc.min(..all), calc.max(..all))
  let pad = 0.05 * (hi - lo)
  let (lo, hi) = (lo - pad, hi + pad)
  let raw-step = (hi - lo) / 3
  let mag = calc.pow(10.0, calc.floor(calc.log(raw-step)))
  let step = if raw-step / mag >= 5 { 5 * mag } else if raw-step / mag >= 2 { 2 * mag } else { mag }
  canvas(length: 1cm, {
    import draw: *
    let W = 6.1
    let H = 4.1
    for (o, k, c, lab) in ((0, 4, orange, [plain]), (W + 0.5, 5, blue, [corrected])) {
      let X(v) = o + (v - lo) / (hi - lo) * W
      let (a, m, b) = (get("0.05", k), get("0.50", k), get("0.95", k))
      let n = a.len()
      for i in range(n) {
        let y = H - (i + 0.7) / (n + 0.4) * H
        line((X(a.at(i)), y), (X(b.at(i)), y), stroke: 0.9pt + c)
        circle((X(m.at(i)), y), radius: 0.035, fill: black, stroke: none)
      }
      rect((o, 0), (o + W, H), stroke: 0.5pt)
      let j = calc.ceil(lo / step)
      while j * step <= hi {
        line((X(j * step), 0), (X(j * step), -0.08), stroke: 0.5pt)
        content((X(j * step), -0.3), text(size: 8pt)[#calc.round(j * step, digits: 5)])
        j += 1
      }
      content((o + W / 2, H + 0.25), text(size: 9pt)[#name, #lab])
      content((o + W / 2, -0.68), text(size: 9pt)[#coord])
    }
  })
}
#figure(
  placement: auto,
  stack(spacing: 0.5cm,
    panels("data/fig_typical.tsv", [regression], [$beta_1$]),
    panels("data/fig_hard.tsv", [hidden Markov], [$theta_1$, unconstrained scale])),
  caption: [Credible intervals from $40$ independent Stan chains, one line per chain. The ends are the $5%$ and $95%$ quantiles and the dot is the median.
    We ranked the coordinates of the well-mixing posteriors by the geometric mean of the gains of their two end points. Top: the median, in a linear regression with $5$ parameters (`logmesquite_logva`, gain #big(typical)). Bottom: the 10th percentile, a transition probability in a hidden Markov model with $6$ parameters (`hmm_drive_1`, gain #big(hard)).],
) <fig:intervals>

== Poor mixing <sec:poor>

Below the cut-off the correction is unreliable. With Stan it made #S.low_worse of #S.low_quantiles quantiles worse, in the worst case by a factor of #calc.round(1 / S.low_min) in variance. Its error bars
were also too small there, with an estimated variance of #dec(S.low_est_over_actual, 2) times the actual one in the median. All but one of these posteriors are hierarchical models. We suspect that a slow chain gives the regression
a distorted picture of the posterior, but have not looked into it. In the #S.mixed_posteriors posteriors whose chains disagree, neither estimate means much. One of them is a time series model (`arma11`) in which
five of the $40$ Stan chains, and four of the $40$ Turing chains, froze at starting values where the gradient is enormous, and no method that only sees the draws can repair that.

Someone fitting a model has a few chains, not $40$. We therefore also applied the cut-off to every chain by itself: we computed the rank-normalised bulk ESS of @vehtari2021 from that chain alone, and kept the plain estimate
if it was below $100$ for some coordinate. Over the $#(S.good_posteriors + S.low_posteriors)$ posteriors with $hat(R) <= 1.05$ this rule corrects #calc.round(S.rule_runs)% of the chains and makes #S.rule_worse of #sep(S.rule_quantiles) quantiles worse, the worst by a factor of #calc.round(1 / S.rule_min, digits: 1) in variance.
It does not catch everything, because the ESS of a single slow chain is itself uncertain: all but two of the #S.rule_worse are in posteriors whose ESS over all chains is below $100$.

== What does the work <sec:ablation>

#let abrow(name, k) = (name, big(X.at(k + "_posterior_median")), big(X.at(k + "_median")), str(X.at(k + "_worse")), big(X.at(k + "_min")))
#figure(
  placement: auto,
  table(
    columns: 5, align: (left, right, right, right, right), inset: (x: 6pt, y: 3.5pt),
    table.hline(stroke: 0.7pt),
    table.header([], [median~gain,\ by~posterior], [median~gain,\ by~quantile], [quantiles\ made~worse], [smallest\ gain]),
    table.hline(stroke: 0.4pt),
    ..abrow([basic form (@sec:bound), no regression], "basic"),
    ..abrow([constant direction, normal reference], "direction"),
    ..abrow([constant direction, flexible reference], "reference"),
    ..abrow([full method], "full"),
    table.hline(stroke: 0.4pt),
    ..abrow([full method without the safeguard], "unguarded"),
    ..abrow([fitted reference, no averaging], "marginal"),
    table.hline(stroke: 0.7pt),
  ),
  caption: [Parts of the method switched off, on the #sep(X.ablation_quantiles) quantiles of the well-mixing Stan posteriors. The basic form takes its mean and covariance from the fitting half. The second and third rows use the regression, but only with the small set of directions.
    The last row is biased. Its gain is the variance of the plain estimate divided by the mean square error around the mean of the full method over all chains.],
) <tab:ablation>

@tab:ablation switches off parts of the method, on the same draws. Where the gain comes from depends on the model. For linear regressions most of it comes from directions that change with $x$: with a constant direction the median is #big(X.linear_reference_posterior_median), and with all three sets it is #big(X.linear_full_posterior_median).
For the other types these directions add much less, from #big(X.hierarchical_reference_posterior_median) to #big(X.hierarchical_full_posterior_median) for hierarchical models and from #big(X.other_reference_posterior_median) to #big(X.other_full_posterior_median) for the rest. For hierarchical models the largest step is from the basic form, with #big(X.hierarchical_basic_posterior_median), to a fitted constant direction, with #big(X.hierarchical_direction_posterior_median).
The safeguard does nothing for the median, but without it #X.unguarded_worse quantiles instead of #X.full_worse get worse, one of them by a factor of about #big(1 / X.unguarded_min).

The last row asks whether step 4 is needed at all. The fitted reference is an estimate of the marginal density, so one could read the quantiles off its distribution function. The median is about the same as for the full method, which is better for #X.full_beats_marginal of the #sep(X.ablation_quantiles) quantiles. But this estimate is biased whenever the
marginal density is not in the fitted family, and its mean square error can be #big(1 / X.marginal_min) times that of the plain estimate. Averaging over the other half removes the bias.

== Checks <sec:checks>

#let kindrow(name, k) = (name, str(E.at(k + "_quantiles")), sci(E.at(k + "_rmse_plain")), sci(E.at(k + "_rmse_corrected")), big(E.at(k + "_gain_mse")))
#figure(
  placement: auto,
  table(
    columns: 5, align: (left, right, right, right, right),
    table.hline(stroke: 0.7pt),
    table.header([], [probabilities], [error, plain], [error, corrected], [median gain]),
    table.hline(stroke: 0.4pt),
    ..kindrow([success probabilities], "coin"),
    ..kindrow([regression coefficients], "coefficient"),
    ..kindrow([$log sigma$ in regressions], "log_sigma"),
    table.hline(stroke: 0.7pt),
  ),
  caption: [Median root mean square error over $40$ Stan chains, against exact probabilities, in #E.posteriors posteriors with known marginals. Here the gain is a ratio of mean square errors.],
) <tab:exact>

*Known answers.* A variance over chains does not show bias. For #E.posteriors of the posteriors we know the marginal distributions. In #(E.posteriors - E.regressions) of them the parameters are probabilities of success with uniform priors, whose posteriors are beta distributions, and #E.regressions are linear regressions with flat priors, whose
coefficients have Student's $t$ distributions. @tab:exact compares both estimates with the exact probabilities. The gain in mean square error has median #big(E.gain_mse_median), about the same as the gain in variance, and none of the #E.quantiles corrected estimates was worse than the plain one (Turing: #big(TE.gain_mse_median), none).
At this precision a small bias does show: #E.corrected_over2 of the #E.quantiles means over $40$ chains are more than two standard errors from the exact value, where about $#calc.round(0.052 * E.quantiles)$ are expected. It comes from the numerical integration in step 3. With a grid ten times finer the number is #X.grid_over2_fine.
This bias is of no practical interest: the finer grid moves no mean by more than #sci(X.grid_shift_max).

*Bias from fitting.* The two halves of a chain are not quite independent, so fitting on one could bias the average over the other. To test this we also corrected every chain with the fits from a different chain, which is independent of it. We did this for the first and the last coordinate of the well-mixing posteriors. The mean difference between the two estimates over the $40$ chains exceeds two standard errors for #dec(X.bias_over2, 1)% of the #X.bias_quantiles quantiles, where about $5%$ are expected, and its median size is #dec(X.bias_median_in_sd, 2) standard deviations of the corrected estimate.

*Against the plain estimate and the reference draws.* Among the well-mixing posteriors, #dec(S.good_z_over2, 1)% of the
differences between corrected and plain estimates exceed two standard errors with Stan and #dec(T.good_z_over2, 1)% with Turing, where again about $5%$ are expected. This is a weak test, because it cannot see a bias that is small compared to the error of the plain estimate. One difference exceeds four: the median of $log sigma$ in a regression with a flat prior, with Turing. There the exact answer is known, and it is the plain
estimate that is off, by #dec(C.outlier_plain_z, 1) standard errors; the corrected one is off by #dec(C.outlier_corrected_z, 1). We also compared the Stan runs with the reference draws that posteriordb provides, on #S.ref_posteriors posteriors. Here #dec(S.ref_corr_over2, 1)% of the corrected and
#dec(S.ref_plain_over2, 1)% of the plain estimates are more than two standard errors away, and none more than four.

*Error bars.* They are about right when the chain mixes well. The estimated variance of the corrected estimate, divided by its actual variance over the $40$ chains, has median #dec(S.good_est_over_actual, 2) with Stan, and $80%$ of the values lie between #dec(S.good_est_over_actual_p10, 2) and #dec(S.good_est_over_actual_p90, 2). With Turing the median is #dec(T.good_est_over_actual, 2).

*The samplers.* No chain stopped with an error in the final runs. Stan reported #sep(S.divergences) divergent transitions in #S.divergent_posteriors posteriors. Turing, whose default target acceptance rate is lower, reported #sep(T.divergences) in #T.divergent_posteriors, out of about three million draws for each program.
In some models NUTS often reached its largest tree depth of $10$: in Stan for #calc.round(S.maxtree_diamonds_percent)% of the draws in `diamonds`, #calc.round(S.maxtree_accel_gp_percent)% in the motorcycle model and #calc.round(S.maxtree_kilpisjarvi_percent)% in `kilpisjarvi`. We did not exclude any of these draws and did not tune any sampler.

*Gradients and digits.* The gradients that Stan and Turing recorded agree with those computed by BridgeStan at $100$ stored draws from each posterior, with a relative error below $10^(-7)$. This also checks our Turing models against the Stan programs, at points where the posterior has its mass. CmdStan prints draws and gradients with $8$ significant digits by default. Rounding ours in this way lowers no gain in the first group by more than $1%$.

== Means and variances

#let frow(name, f) = (name, big(S.at("good_paired_" + f + "_squirrel")), big(S.at("good_paired_" + f + "_zv1")), big(S.at("good_paired_" + f + "_zv2")))
#figure(
  placement: auto,
  table(
    columns: 4, align: (left, right, right, right),
    table.hline(stroke: 0.7pt),
    table.header([], [SQUIRREL], [linear control\ variates], [quadratic control\ variates]),
    table.hline(stroke: 0.4pt),
    ..frow([means], "mean"), ..frow([variances], "var"), ..frow([probabilities $PP_p (x_j <= q)$], "q"),
    table.hline(stroke: 0.7pt),
  ),
  caption: [Median gain for three kinds of summary, over the same #S.good_paired_q_posteriors well-mixing Stan posteriors, those with few enough parameters to fit the quadratic version. The control variates are the zero-variance ones of @mira2013, cross-fitted in the same way as our method.],
) <tab:functionals>

The same method applies to $EE_p [h(x_j)]$ for any function $h$ of one coordinate, with the solution of the Stein equation for $h$ in place of $f_q$. @tab:functionals compares it
with zero-variance control variates, whose coefficients we fitted by ridge regression with a fixed penalty of $10^(-6)$. For means neither method dominates. The quadratic control variates have the larger median gain, but ours is better for #S.good_paired_mean_wins of the #S.good_paired_mean_n coordinates and for #S.good_paired_mean_posterior_wins of the #S.good_paired_mean_posteriors posteriors.
For variances, computed around the mean of all chains, ours is better for #S.good_paired_var_wins of #S.good_paired_var_n. For probabilities the control variates achieve little, as @south2024 would lead one to expect.

== The effect of the sample size <sec:scaling>

#let sc = cols("data/scaling.tsv")
#let sch = head(sc)
#let scv(k) = sc.slice(1).map(r => float(r.at(sch.at(k))))
#let loose(k) = scv("bound").zip(scv(k)).map(((a, b)) => a / b)
#figure(
  placement: auto,
  table(
    columns: 6, align: right, inset: (x: 6pt, y: 3.5pt),
    table.hline(stroke: 0.7pt),
    table.header([observations], [gain], [$D$], [variance,\ full method], [variance,\ basic form], [bound\ $(pi\/8) D$]),
    table.hline(stroke: 0.4pt),
    ..sc.slice(1).map(r => (sep(int(r.at(sch.observations))), big(float(r.at(sch.gain_geomean))), ..("fisher_divergence", "worst_variance_per_draw", "worst_variance_per_draw_basic", "bound").map(k => sci(r.at(sch.at(k)))))).flatten(),
    table.hline(stroke: 0.7pt),
  ),
  caption: [Logistic regression with $5$ coefficients and simulated data, with our own sampler. The gain is the geometric mean over all coefficients and three levels, from $40$ blocks of
    $500$ draws. The variances are the largest over coefficients and levels: for the full method $500$ times the variance of an average over a block, for the basic form the variance of a single draw's value.],
) <tab:scaling>

@tab:scaling shows a logistic regression with simulated data of increasing size. The Fisher divergence $D$ falls roughly like the inverse of the number of
observations, and the gain rises, even faster than $1\/D$. For the basic form, to which @thm:bound applies, the bound is #calc.round(calc.min(..loose("worst_variance_per_draw_basic"))) to #calc.round(calc.max(..loose("worst_variance_per_draw_basic"))) times the largest variance. The full method, which the theorem does not cover, does better still.

== In practice

The plain estimates are not bad. With $1000$ draws their typical error is already below a tenth of a posterior standard deviation, and the correction will rarely change the conclusion of an analysis. What it buys is stable digits:
the median standard error of an end point falls by a factor of about #calc.round(S.inv_plain_sd / S.inv_corr_sd), so two runs of the same model typically agree to one or two more digits. For models that are not linear regressions the factor is about #calc.round(S.not_linear_ends_plain_sd / S.not_linear_ends_corrected_sd), and for hierarchical models about #calc.round(S.hierarchical_ends_plain_sd / S.hierarchical_ends_corrected_sd).

It also makes short runs usable. In our first benchmark we repeated the $57$ posteriors that have reference draws with $200$ draws in each block. The corrected estimates from $200$ draws were more precise than plain ones from $4000$ would be, by the $1\/n$ rule, for #O.short_better of #O.short_quantiles quantiles. The warmup still has to be paid for.

The price is small if one wants a few coordinates. For a chain whose warmup and sampling take #calc.round(S.time_warmup_s + S.time_sampling_s) seconds in the median, the correction takes a median of #calc.round(S.time_correction_ms) milliseconds per coordinate, for three probabilities, the mean and the variance, or about #tens(I.interval_ms) if one also solves for both ends of an interval.
Correcting all coordinates would take more than a tenth of the time of the chain in #cost.filter(x => x > 0.1).len() of the #cost.len() posteriors, and more than half in #cost.filter(x => x > 0.5).len(). These have many parameters, or few that are sampled very fast.

// ================================================================ 6
= Related work <sec:related>

The closest work is in molecular simulation. Adib and Jarzynski @adib2005 estimate densities by the divergence
theorem with a chosen vector field, and Assaraf, Caffarel and Scemama @assaraf2007 estimate
electron densities in quantum Monte Carlo with two free functions that reduce the variance. Zhang and Ma @zhangma2012 allow a general direction
field, with the term $"div" u$, and Purohit, Schultz and Kofke @purohit2019 introduce the reference
density. The field is reviewed by Rotenberg @rotenberg2020. Coles et al. @coles2021 combine two such
estimators, integrated from opposite ends, choosing the weight by the control variate formula. These papers estimate the densities of physical observables, and we have
not found one that treats quantiles or a statistical posterior, or that learns the reference from the draws.

In statistics, Fan, Brooks and Gelman @fan2006 are the closest. They estimate the score of a marginal from the gradients at the draws, integrate it to a density and a distribution function, and compare the results of different chains to see whether they have converged. This corresponds to reading the answer off the
fitted reference, the last row of @tab:ablation, with another fit. Chopin, Lelièvre and Stoltz @chopin2012 use the formula for the marginal score inside an adaptive sampler.
The same integration by parts appears in finance, under the name of Malliavin weights, for functionals of simulated
diffusions @bouchard2004, and there is a related likelihood ratio method for densities of simulation output @lecuyer2021.

The zero-variance principle of @assaraf1999 was brought to Bayesian computation by @mira2013, applied to HMC and other gradient-based samplers by @papamarkou2014,
and extended to regularised polynomials @south2023 and to kernels @oates2017. These control variates work well for posterior means, as
@tab:functionals confirms. But a polynomial cannot follow the jump of an indicator function, and so they help only a little with quantiles. The function $f_q$ in
@eq:stein has a kink at $q$ and removes the jump exactly. Alexopoulos, Dellaportas and Titsias @alexopoulos2022
use a normal approximation of the target in a different way, through the Poisson equation of the sampler, and name indicator functions as future work.

Gradients can also be used to reweight or thin the draws, so that a kernel Stein discrepancy to the posterior becomes small @liu2017 @riabiz2022 @wang2023. This gives one improved sample for all purposes, quantiles included. We have not compared our method with these, nor with recent ensembles of control variates @nguyen2025.


Hesterberg and Nelson @hesterberg1998 estimate quantiles without gradients, with the help of a second variable
whose distribution is known. Correcting the distribution function first and inverting it afterwards is standard there, and we do the same.

We searched for earlier work on the web and in the reference lists of these papers, and may have missed some.

// ================================================================ 7
= Limits <sec:limits>

The correction cannot explore the posterior on behalf of the chain. If the chain has missed a mode, the corrected quantiles miss it too, and
their small error bars will not say so. The usual convergence checks @vehtari2021 come first. Slow chains are the other danger, since below an ESS of $100$ the correction can make things worse.
That cut-off is a rule of thumb from our experiments, with no theorem behind it.

The density must be differentiable on the unconstrained scale. Hamiltonian samplers assume this as well, but there a violation costs efficiency, and here it costs correctness. For the density proportional to $phi(x) (1 + ind(x > 0))$, where $phi$ is the standard normal density, the gradient is that of a standard normal wherever it exists.
The corrected estimate of $PP(x <= 0)$ is $1\/2$ with an error bar near zero, and the true value is $1\/3$. A large difference between the plain and the corrected estimate is a warning sign.

The gain is in the variance after warmup. Someone who needs a fixed precision can take fewer draws, but still pays for the warmup, so the saving in
total time is far smaller than the gains in @tab:main. What the method mainly gives is more precision from the run one was going to do anyway.

Our experiments cover single coordinates on the unconstrained scale, and so all monotone functions of them. The theory
also covers linear combinations, which we have not benchmarked. The entries of a simplex or a correlation matrix are functions of several coordinates and are not covered.
For the interval end points we only solved in the first and the last coordinate of each posterior.

We developed the method on the same $75$ posteriors on which we report it, with other draws. The collection has many linear regressions, and a collection with more hierarchical models would have a smaller median. We have not tested models with more than $237$ parameters. The regression needs fewer columns than draws. With $1000$ draws it can use the largest set of directions up to $50$ parameters, the middle one up to $84$, and the
smallest one up to $250$.

// ================================================================ 8
= Formal verification <sec:lean>

@thm:identity, @prop:fit, @lem:stein, @thm:bound and @prop:crossfit are proved in Lean 4.37.1 with Mathlib, using only the three
standard axioms of Lean, as are the derivative of $f_q$ in $q$, @eq:score and the claim that every draw gives the exact answer for a normal posterior. The statements are those of the paper: any coordinate of $RR^d$ and any differentiable direction field in @thm:identity and @eq:score, and any linear combination in @thm:bound. The integrability conditions
are hypotheses there as they are here. We also proved that they hold in an example with a direction that depends on $x$, and that @thm:identity is false if one only asks for the expectation in @eq:identity to exist.

This is not everything. We have not formalised the formula for $p_j$ after @thm:identity (only the derivative of $f_q$ that it uses), that $f_q$ is the only solution of its kind, the remark that $T$ averages to the marginal score, that a given posterior satisfies the integrability conditions, that $D$ is of order $1\/N$, the example with a jump in @sec:limits, the formula for the standard error of a quantile, or the effect of the dependence between the two halves of a Markov chain.
The safeguard and the program are not verified either. We tested the program against exact answers and against an independent implementation of the gradients (@sec:checks).

*Code and data.* The method, the scripts and results for all benchmarks, the Turing models and the Lean proofs are at #link("https://github.com/storopoli/squirrel-benchmarks"). The posteriors come from posteriordb @magnusson2024
at a fixed version, and BridgeStan @roualdes2023 was used to compare gradients.

// arXiv asks authors to report significant use of generative AI tools. If a sentence is wanted, it goes here.

#[
  #set text(size: 10pt)
  #bibliography("refs.bib", style: "springer-mathphys", title: [References])
]

#pagebreak(weak: true)
#counter(heading).update(0)
#set heading(numbering: "A.1")
= Results for every posterior <app:all>

#let tb = cols("data/turing_by_posterior.tsv")
#let tbh = head(tb)
#let tur = { let d = (:); for r in tb.slice(1) { d.insert(r.at(tbh.posterior), r) }; d }
#let st = cols("data/stan_by_posterior.tsv")
#let sth = head(st)
#let short(n) = { let (a, b) = (n.split("-").at(0), n.split("-").slice(1).join("-")); if a == b or a in ("nes_logit_data",) { b } else { b + " (" + a.replace("_data", "") + ")" } }
#let nm(n) = par(justify: false, first-line-indent: 0em, text(font: "DejaVu Sans Mono", size: 0.8em, n.replace("_", "_\u{200b}")))
#let two(x) = { let s = str(int(calc.round(x * 100))); s.slice(0, s.len() - 2) + "." + s.slice(s.len() - 2) }
#let cell(r, h) = (r.at(h.ess), two(float(r.at(h.rhat))), big(float(r.at(h.gain_geomean))), big(float(r.at(h.gain_min))), r.at(h.worse) + "/" + r.at(h.quantiles))
#[
  #show figure.where(kind: table): set text(size: 7.4pt)
  #show figure: set block(breakable: true)
  #figure(
    table(
      columns: (1fr,) + (auto,) * 11, align: (left,) + (right,) * 11, inset: (x: 3.2pt, y: 1.9pt),
      table.hline(stroke: 0.7pt),
      table.header(
        [], [], table.cell(colspan: 5, align: center)[Stan], table.cell(colspan: 5, align: center)[Turing],
        [posterior], [$d$], [ESS], [$hat(R)$], [gain], [min], [worse], [ESS], [$hat(R)$], [gain], [min], [worse],
        table.hline(stroke: 0.4pt)),
      ..st.slice(1).map(r => (nm(short(r.at(0))), r.at(sth.d), ..cell(r, sth), ..(if r.at(0) in tur { cell(tur.at(r.at(0)), tbh) } else { ([–],) * 5 }))).flatten(),
      table.hline(stroke: 0.7pt),
    ),
    caption: [All posteriors, sorted by their ESS in Stan. ESS is that of the worst coordinate per $1000$ draws. _Gain_ is the geometric mean over
      the quantiles of a posterior, _min_ the smallest gain, and _worse_ counts quantiles with a gain below $1$. A dash means that the model was not written in Turing.],
  ) <tab:all>
]
