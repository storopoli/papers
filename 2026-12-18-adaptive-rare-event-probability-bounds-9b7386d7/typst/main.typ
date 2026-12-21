// Sharp tail bounds for adapted sums in terms of their compensators
// Compile with: typst compile main.typ

// ---------------------------------------------------------------------------
// Page, fonts and headings
// ---------------------------------------------------------------------------

#set document(
  title: "Sharp tail bounds for adapted sums in terms of their compensators",
  author: "Jose Storopoli",
  description: "Extremal probabilities for bounded observations and predictable conditional means",
  keywords: (
    "martingales",
    "compensators",
    "boundary crossing",
    "generalized Poisson distribution",
    "branching processes",
  ),
)
#set page(paper: "us-letter", margin: (x: 1.125in, y: 1in), numbering: "1")
#set text(font: "New Computer Modern", size: 11pt, lang: "en")
#set par(justify: true, leading: 0.55em, spacing: 0.55em, first-line-indent: 1.2em)
#show link: it => it // links stay black, as in the LaTeX version

#set heading(numbering: "1.1")
#show heading: set block(above: 1.7em, below: 1em)
#show heading.where(level: 1): set text(size: 14.4pt)
#show heading.where(level: 2): set text(size: 12pt)
#show heading: it => block({
  if it.numbering != none {
    counter(heading).display(it.numbering)
    h(1em)
  }
  it.body
})

// ---------------------------------------------------------------------------
// Mathematics
// ---------------------------------------------------------------------------

#let Bin = math.op("Bin")
#let Pois = math.op("Pois")
#let ind = math.bold(math.upright("1"))

#show math.equation.where(block: true): set block(above: 0.95em, below: 0.95em)

// Only labelled display equations are numbered.
#set math.equation(numbering: "(1)")
#show math.equation: it => {
  if it.block and it.numbering != none and not it.has("label") [
    #counter(math.equation).update(n => n - 1)
    #math.equation(block: true, numbering: none, it.body)
  ] else {
    it
  }
}

// ---------------------------------------------------------------------------
// Theorems, proofs and run-in headings
// ---------------------------------------------------------------------------

// Theorems, lemmas, corollaries and propositions share one counter.
#let theorem-like(name) = (title: none, body) => figure(
  kind: "theorem",
  supplement: name,
  numbering: "1",
  [#if title != none [ (#title)]. #emph(body)],
)
#let theorem = theorem-like("Theorem")
#let lemma = theorem-like("Lemma")
#let corollary = theorem-like("Corollary")
#let proposition = theorem-like("Proposition")

#show figure.where(kind: "theorem"): it => block(
  width: 100%,
  above: 1em,
  below: 1em,
  breakable: true,
  {
    set align(start)
    strong[#it.supplement #it.counter.display(it.numbering)]
    it.body
  },
)

#let proof(title: [Proof], body) = block(width: 100%, above: 1em, below: 1em)[
  #emph[#title.] #body#h(1fr)$square$
]

// Run-in headings start a new, unindented paragraph. The empty block ends the
// previous paragraph, so the heading sits at the margin whatever precedes it.
#let run-in(gap, title) = {
  block(above: gap, below: 0pt, height: 0pt)
  title
}

// A bold run-in heading, as \paragraph in LaTeX.
#let para(title) = run-in(1em, strong(title) + h(0.8em))

// An italic run-in heading inside a proof.
#let step(title) = run-in(0.8em, emph(title))

// ---------------------------------------------------------------------------
// References: a hand-written list, cited with @key, @key[detail] or #cites
// ---------------------------------------------------------------------------

#let reference-counter = counter(figure.where(kind: "reference"))
#let bibitem(body) = figure(kind: "reference", supplement: none, numbering: "1", body)
#show figure.where(kind: "reference"): it => block(width: 100%, above: 0.55em, below: 0.55em, {
  set align(start)
  set par(justify: false, first-line-indent: 0pt)
  grid(
    columns: (2.1em, 1fr),
    column-gutter: 0.5em,
    align(end)[\[#it.counter.display(it.numbering)\]], it.body,
  )
})
#let cites(..keys) = context {
  let numbers = keys.pos().map(key => link(key, numbering("1", ..reference-counter.at(key))))
  [\[#numbers.join(", ")\]]
}

// Cross-references print the number only; the surrounding text names the object.
#set ref(supplement: none)
#show ref: it => {
  let target = it.element
  if target == none {
    return it
  }
  if target.func() == math.equation {
    return link(target.location(), numbering(target.numbering, ..counter(math.equation).at(target.location())))
  }
  if target.func() == figure and target.kind == "reference" {
    let number = numbering("1", ..reference-counter.at(target.location()))
    let detail = if it.supplement in (none, auto) [] else [, #it.supplement]
    return link(target.location())[\[#number#detail\]]
  }
  it
}

// Tables follow the booktabs look of the LaTeX version.
#show figure.where(kind: table): set text(size: 10pt)
#show figure.where(kind: table): set block(above: 1.4em, below: 1.4em)
#set table(stroke: none, inset: (x: 0.55em, y: 0.32em))
// A caption is centred when it fits on one line and justified otherwise.
#show figure.caption: it => layout(size => {
  let caption = [#it.supplement #context it.counter.display(it.numbering)#it.separator#it.body]
  if measure(caption).width > size.width {
    align(start, par(justify: true, first-line-indent: 0pt, caption))
  } else {
    caption
  }
})

// ---------------------------------------------------------------------------
// Title and abstract
// ---------------------------------------------------------------------------

#align(center)[
  #v(1.5em)
  #text(size: 17.28pt)[Sharp tail bounds for adapted sums \ in terms of their compensators]
  #v(1.2em)
  #text(size: 12pt)[Jose Storopoli] \
  #v(-0.2em)
  #text(size: 10pt, link("mailto:jose@storopoli.com", raw("jose@storopoli.com")))
  #v(0.6em)
  #text(size: 12pt)[December 2026]
  #v(1.5em)
]

#block(inset: (x: 2.2em))[
  #set text(size: 10pt)
  #set par(first-line-indent: (amount: 1.2em, all: true))
  #align(center, strong[Abstract])
  #v(0.2em)
  Let $S_t$ be a sum of adapted observations in $[0, 1]$ with
  predictable compensator $A_t$. We determine the suprema of
  $PP(S_n <= m, A_n >= a)$ and $PP(S_n >= m, A_n <= a)$ over all
  filtrations, horizons and predictable conditional means, at real
  cutoffs. Both strictly improve Freedman's 1973 exponential bounds at
  positive unequal thresholds. For indicators and count-dependent
  thresholds, the largest probability of crossing is a
  boundary-crossing probability for a unit-rate Poisson process, with a
  loss of order $1\/n$ at horizon $n$. Constant thresholds yield
  critical generalized Poisson and generalized negative binomial laws,
  and identical marginal probabilities preserve the limiting lower
  tail. The upper tail is the sequential allocation problem of Derman,
  Lieberman and Ross (1974). We prove that the limiting form of their
  conjectured policy is optimal over unbounded horizons and that the
  policy is optimal at a fixed horizon for small budgets, and we show
  that it is not optimal in general. We also give simultaneous
  confidence limits, show that the coverage of the one-sided binomial
  limit can approach zero under feedback, and solve the lower-tail
  problem at cutoff one under a cap on each conditional probability.
]

= The extremal problem
<intro>
Let $(X_i)_(i >= 1)$ be adapted to a filtration $(cal(F)_i)_(i >= 0)$
and take values in $[0, 1]$. Write
$ p_i = EE[X_i divides cal(F)_(i - 1)], wide S_t = sum_(i = 1)^t X_i, wide A_t = sum_(i = 1)^t p_i, wide S_0 = A_0 = 0 . $
We optimize over filtered probability spaces, adapted sequences and,
unless specified, finite deterministic horizons $n >= 0$. The filtration
may contain auxiliary randomness. All constraints on random variables
hold almost surely. Adding zero observations preserves both sums.

Freedman @freedman73[Theorem~(4)] bounded
$PP(S_tau <= m, A_tau >= a)$ for $0 < m < a$ and
$PP(S_tau >= m, A_tau <= a)$ for $0 < a < m$ at stopping times
$tau$ by the same quantity
$ exp { m - a + m log(a\/m)} . $<freedmanBound>
We determine both suprema. For example, at $m = 1$, $a = 2$ the sharp
lower-tail probability is $e^(- 1) + e^(- 2)$, compared with $2 e^(- 1)$
in @freedmanBound and $3 e^(- 2)$ for a Poisson variable of mean
two. The sharp value is unchanged if one imposes $A_n = 2$ on every path.
At $m = 0$ the lower-tail bound $e^(- a)$ is sharp.

#para[Results.]
Theorem~@main treats count-dependent thresholds for indicators.
For constant thresholds, Theorem~@branch identifies the two
branching laws and Corollary~@marginals imposes equal marginals.
Section~@inference distinguishes inference at fixed exposure from
simultaneous monitoring. Theorems~@bounded and~@upper give
the sharp tails at real cutoffs by an exponential recursion and a
stopped Poisson integral. Section~@fixed treats prescribed horizons.
Under a cap $p_i <= rho$, Section~@rare gives the first variation
of the attainable laws at $rho = 0$, the exact value at cutoff one and
the large-budget limit at fixed $rho$.

#para[Related work.]
First passage of a Poisson process across a lower boundary is classical
#cites(<lefevre>, <picard>, <denuit>, <moscovich>). The optimization here is over
the compensator increments themselves. A Poisson limit of small
increments gives one inequality. The converse must also control large
increments, including certain successes. The choice of stakes is
related to the gambling problems of Dubins and Savage @dubins,
with the conditional mean charged on either outcome.

Related exponential bounds appear in @alon[Proposition~2.1]
and @kuszmaul[Corollary~16]. General martingale inequalities
for dependent observations include #cites(<kato>, <howard>, <kuch>, <chugg>).
Sharp inequalities for martingales with bounded increments
#cites(<dzind>, <kato19>) fix the number of steps and impose different
increment constraints. Pinelis @pinelis[Definition~2.1 and Theorem~2.4]
compares generalized moments under deterministic bounds on the first
two conditional moments of each observation. Here a predictable choice
can reallocate the remaining conditional mean after every observation.

For indicators, the upper-tail problem is the sequential allocation
problem of Derman, Lieberman and Ross @dlr. Their report @dlrreport
solves it for two successes at every horizon and conjectures an
optimal policy in general. Chow @chow later posed the same problem as
a question about coins, and Rosen @rosen proposed a strategy for
unbounded horizons. It is the form taken by the conjectured policy as
the horizon grows. Theorem~@upper proves that Rosen's strategy is
optimal in that limit. At a prescribed horizon, Theorem~@finiteexact
proves the conjectured policy optimal for small budgets, and
Section~@exactn shows that it is not optimal in general.

= Boundary crossing for adapted indicators
<binary>
Assume $X_i in { 0, 1 }$. Let $h = 0$ or $h = 1\/q$ for an integer $q >= 2$.
Put $cal(T)_0 =\[0, oo\)$ and $cal(T)_h = h NN_0$ for $h > 0$,
where $NN_0 = { 0, 1, dots }$. In model $h$ the allowed probabilities
are $[0, 1]inter cal(T)_h$. Write $N_0 = N$ for a rate-one Poisson
process and, for $h > 0$, set
$ N_h (t) = sum_(i = 1)^(t\/h) Y_i, wide Y_i med "independent Bernoulli"(h), wide t in cal(T)_h . $
Let $m in NN_0$, $b = (b_0, dots, b_m) in RR^(m + 1)$ and define
$ C_n^((h)) (b) = sup PP { exists thin 0 <= t <= n : med S_t <= m, med A_t >= b_(S_t) }, wide C^((h)) (b) = sup_n C_n^((h)) (b). $
Freezing at a hit gives the same suprema for a terminal check.
Suppress the superscript for $h = 0$. For fixed $h$ let
$macron(b)_k = h ceil.l b_k\/h ceil.r$ if $h > 0$ and $macron(b)_k = b_k$ otherwise.
The greatest minorant of $macron(b)$ with gaps at least one is
$ c_k = k + min_(k <= j <= m) (macron(b)_j - j). $<reduce>
Indeed, subtracting $k$ reduces the problem to taking the greatest
nondecreasing minorant.

#theorem(title: [Boundary crossing])[If $c_0 <= 0$, then $C^((h)) (b) = 1$. If $c_0 > 0$, then
$ C^((h)) (b) = PP { exists thin 0 <= k <= m : med N_h (c_k) <= k } . $<mainformula>
For $c_0 > 0$ the dependence on the horizon is as follows.
If $h = 0$, then $C(b) - C_n (b) = Theta_b (n^(- 1))$ as $n -> oo$.
If $h > 0$, then $C_n^((h)) (b) = C^((h)) (b)$ if and only if $n >= c_m\/h$.
A maximizing grid strategy uses probability $h$ until it hits $c$
or $S_t > m$, then uses certain successes as needed to reach $b$ on
a hit. Every strategy attaining $C^((h)) (b)$ on the grid must use
probability zero or $h$ up to and including the stopping step.] <main>

Rounding leaves the event unchanged. A hit of $macron(b)$ implies a hit
of $c$. Conversely, at a hit of $c$ with count $k$, choose a minimizing
$j$ in @reduce. Taking $j - k$ certain successes reaches
$macron(b)_j = c_k + j - k$. This proves equality of the suprema over horizons
and settles $c_0 <= 0$. In the rest of the proof $c_0 > 0$.

== Convexity and the one-step inequality
<convexity-and-the-one-step-inequality>
Set $d_k = c_(k + 1) - c_k$ for $k < m$ and $d_m = 1$. At count $k$, with the
current threshold at distance $x in cal(T)_h$, set
$ V_k (x) = PP { exists thin k <= j <= m : med N_h (x + c_j - c_k) <= j - k }, wide V_(m + 1) = 0 . $
Write $Delta_h f(x)=(f(x + h) - f(x))\/h$ when $h > 0$ and $Delta_0 f = f'$
with right derivatives at zero. For $k <= m$ we have
$ V_k (0) = 1, wide Delta_h V_k (x) = V_(k + 1) (x + d_k) - V_k (x). $<ode>
On the grid this follows by conditioning on the first step from
distance $x + h$. For $h = 0$, conditioning on the first arrival gives
$ V_k (x) = e^(- x) + integral_0^x e^(- s) V_(k + 1) (x + d_k - s) thin d s, $<first>
which gives smoothness and @ode by backward induction.

#lemma[Each $V_k$, $0 <= k <= m$, is strictly decreasing and
$Delta_h^2 V_k > 0$ on $cal(T)_h$.] <convex>

#proof[Coupling all distances with the same process gives monotonicity.
The claim holds for $V_m (x) = e^(- x)$ if $h = 0$ and
$V_m (x)=(1 - h)^(x\/h)$ otherwise. For $k < m$ write $W = V_(k + 1)$ and
$d = d_k$. Strict convexity of $W$ gives
$Delta_h W(d)>(W(d) - 1)\/d$ by comparison with the secant from zero.
As $d >= 1$ and $W(d) <= 1$,
$ Delta_h^2 V_k (0) = 1 - W(d) + Delta_h W(d) > 0 . $
For $g = Delta_h^2 V_k$, @ode yields
$Delta_h g(x) + g(x) = Delta_h^2 W(x + d) > 0$.
When $h = 0$ multiply by $e^x$. On the grid use
$g(x + h)>(1 - h)g(x)$. Positivity follows in both cases.
Strict convexity and monotonicity imply strict decrease on the
unbounded domain.]

#lemma[At count $k$ and distance $0 < x = c_k - A$, let the next step have
conditional probability $p$. Assign value one on hitting $c$, zero
when the count exceeds $m$, and otherwise $V_j (c_j - A')$ at the new
count $j$ and compensator $A'$. The conditional expected value is
at most $V_k (x)$. On the grid equality holds exactly at $p = 0, h$.
When $h = 0$ the expected decrease is at least
$gamma min(p, x)^2\/2$, where
$ gamma = min_(0 <= k <= m) min_(0 <= u <= c_k) V''_k (u) > 0 . $] <step>

#proof[Put $W = V_(k + 1)$ and $d = d_k$. For $p <= x$ the expectation equals
$ (1 - p)V_k (x - p) + p W(x + d - p) = V_k (x - p) + p Delta_h V_k (x - p). $
Compare with $V_k (x)$ by summing the increasing forward differences
or by Taylor's theorem. For $p > x$ the expectation is
$1 - p[1 - W(d + x - p)]$. If $k < m$, strict concavity of $1 - W$ gives
$ p[1 - W(d + x - p)] > frac(p(d + x - p), d)[1 - W(d)] >= x[1 - W(d)]. $
Here $0 < d + x - p < d$ and $(p - x)(d - p) >= 0$. For $k = m$ use $p > x$ and
$W = 0$. The expectation is thus strictly below
$1 + x Delta_h V_k (0)$. Convexity, with the curvature bound in the
continuous case, completes the proof.]

== Attainment and the finite-horizon loss
<attainment-and-the-finite-horizon-loss>
#proof(title: [Proof of Theorem~@main])[Stop on hitting $c$ or exceeding $m$. Lemma~@step gives a
bounded nonnegative supermartingale starting at $V_0 (c_0)$ and equal
to one on a hit. This proves the upper bound.

For $h > 0$, use probability $h$ until stopping or time $c_m\/h$.
The stopped value is a martingale and takes only the values zero
and one at that horizon. A first hit at count $k$ occurs at
$A = c_k$, after $c_k\/h$ trials. There is room for the $j - k$ certain
successes in the reduction, since $c_m - c_k >= j - k$ and $h <= 1$.
This proves attainment for the original boundary.

At fixed $n$ a maximizing grid policy exists by backward induction
on the finite state space of time, count and compensator. Additional
randomness cannot improve a maximum over finitely many actions.
Equality in the upper bound forces every positive pre-stopping step
to have size $h$ by Lemma~@step. If $n < c_m\/h$, prescribe successes
on the first $m$ such steps and failures thereafter. This event has
positive probability, at least $min(h, 1 - h)^n$, even if fewer than
$m$ positive steps occur. It avoids both stopping conditions:
after $k <= m$ successes, $k h < c_k$, and $n h < c_m$. The terminal
value is then strictly positive without a hit. Thus equality is
impossible.

For $h = 0$, write $x_i = c_(S_(i - 1)) - A_(i - 1)$ and
$ell_i = min(p_i, x_i)$ through the stopping step, setting $ell_i = 0$
thereafter. On each path hitting $c$, there is a first index $r$
with $p_r >= x_r$. A success there may postpone the hit, but
$ sum_(i = 1)^n ell_i >= A_(r - 1) + x_r = c_(S_(r - 1)) >= c_0 . $
Summing the expected decreases and applying Cauchy--Schwarz on the
hit event gives, for $n >= 1$,
$ C_n (b) <= C_n (c) <= V_0 (c_0)\/(1 + gamma c_0^2\/(2 n)). $<finite>

For the reverse approximation take $q = floor.l n\/c_m floor.r >= 2$
and use the grid $1\/q$. Its reduced thresholds are
$c_k^((q)) = ceil.l q c_k ceil.r\/q$, since rounding commutes with
integer shifts and finite minima. The grid optimum needs
$ceil.l q c_m ceil.r <= n$ trials. Couple each Bernoulli$(1\/q)$
increment maximally to its Poisson counterpart, independently across
intervals. Their total
variation distance is $q^(- 1) (1 - e^(- 1\/q)) <= q^(- 2)$. The probability
of any mismatch is at most $ceil.l q c_m ceil.r\/q^2$. The probability
of any Poisson arrival in the intervals $\(c_k, c_k^((q))\]$ is at
most $(m + 1)\/q$. Off these exceptional events the two crossing tests
agree. Thus $C_n (b) >= V_0 (c_0) - O_b (n^(- 1))$. Together with
@finite this gives the claimed equality and rate.]

#para[Evaluation.]
Write $pi_j^((h)) (t) = PP(N_h (t) = j)$ and
$pi_j (t) = pi_j^((0)) (t) = e^(- t) t^j\/j !$ for $j >= 0$, with
$pi_0 (0) = 1$ and zero mass at negative indices. For $c_0 > 0$, the
count at a first crossing at $c_k$ is exactly $k$. Subtracting
earlier crossings gives
$ omega_k = pi_k^((h)) (c_k) - sum_(i < k) omega_i pi_(k - i)^((h)) (c_k - c_i), wide C^((h)) (b) = sum_(k = 0)^m omega_k . $<rec>
For $h = 0$ these are the first masses of the Poisson--Goncharov
law with nodes $- c_k$ in the convention of @denuit[Section~2].
Writing $T_i$ for the arrival times of $N$, we also have
$C(b) = PP(max_(0 <= k <= m) (T_(k + 1) - c_k) > 0)$.

For an infinite boundary take increasing finite prefixes, recomputing
@reduce for each. The limit gives the supremum over all counts
and horizons. With unrestricted probabilities a strict crossing has
the same supremum. Raise every threshold by $epsilon > 0$ and let
$epsilon arrow.b 0$, using continuity for each finite prefix, including
at $c_0 = 0$. On a grid one must round a strict threshold to the next
strictly larger grid point.

= Constant boundaries and branching laws
<estproofs>
For $m in NN_0$, $a >= 0$ and $0 < rho <= 1$ let
$ R_rho (m, a) = sup { PP(S_n <= m): X_i in { 0, 1 }, med A_n = a med "a.s.", med p_i <= rho } . $<defR>
The cap $rho$ is an upper bound on each conditional probability.
Independently, let $R^([q]) (m, a)$ denote the value when $a$ and all
$p_i$ are multiples of $1\/q$, with no further restriction.
In particular, $R^([q])$ permits probabilities as large as one.

#theorem(title: [Constant boundary])[For $a <= m$ both $R_1 (m, a)$ and $R^([q]) (m, a)$ equal one whenever
defined. For $a = m + x$, $x > 0$, we have
$ R_1 (m, m + x) = H_m (x):= sum_(k = 0)^m frac(x, x + k) pi_k (x + k), $<critical>
$ R^([q]) (m, m + x) = sum_(k = 0)^m frac(r, r + q k) binom(r + q k, k) q^(- k) (1 - 1\/q)^(r + q k - k), wide r = q x in NN . $<gridlaw>
Each value is the probability that a critical Galton--Watson forest
has total progeny at most $m$, including its ancestors. The ancestor
and offspring laws are respectively $Pois(x)$ and $Pois(1)$ in
@critical, and $Bin(r, 1\/q)$ and $Bin(q, 1\/q)$ in
@gridlaw. The minimum horizon attaining @gridlaw is $q a$.] <branch>

#proof[For $a <= m$ spend $a$ in at most $m$ trials. For $a > m$ the constant
boundary $b_k = a$ reduces to $c_k = x + k$. On the grid, a first hit at
count $k$ leaves precisely $m - k$ units to spend on certain successes.
Without a hit, the $q a$ steps of size $1\/q$ spend $a$ as well.
Theorem~@main gives both optimality and the minimum horizon.

For unrestricted probabilities we use a reduction valid for every
cap $rho$. The value in @defR equals the supremum of
$PP(S_n <= m, A_n >= a)$ subject only to $p_i <= rho$.
To see this for $a > 0$, the first index with $A_(i - 1) < a <= A_i$
is predictable. At that index retain a success with independent
probability $(a - A_(i - 1))\/p_i$ and take zeros thereafter. On paths
with $A_n < a$ append trials of size at most $rho$ until the budget
is spent. Padding to $n + ceil.l a\/rho ceil.r$ gives a deterministic
horizon. The count cannot increase on the original joint event.
Inclusion proves the reverse inequality. The case $a = 0$ is immediate.
Apply Theorem~@main with $h = 0$.

For either process $N_h$ start with $N_h (x)$ ancestors in a queue.
Serving one individual takes one unit of time. Arrivals in this unit
join the queue as its offspring. Until extinction, the queue after
$k$ services has length $N_h (x + k) - k$. Its first zero gives the
crossing index. The offspring law has mean one and positive variance,
so extinction is almost sure by strict convexity of its generating
function.

Put $G(t, u) = EE u^(N_h (t))$. This is $e^(t(u - 1))$ for $h = 0$ and
$(1 - h + h u)^(t\/h)$ otherwise. The generating function $L(z)$ of the
total progeny from one ancestor satisfies $L = z G(1, L)$. The forest
has generating function $G(x, L(z))$ and mass $G(x, 0)$ at zero.
For $k >= 1$, Lagrange inversion yields
$ [z^k]G(x, L(z)) = 1 / k[u^(k - 1)]partial_u G(x, u) thin G(1, u)^k = frac(x, x + k)[u^k]G(x + k, u). $
The last equality follows by differentiating $G(x + k, u)$.]

Equation~@critical is the critical generalized Poisson law
#cites(<consul>, <denuit>, <finner>). Equation~@gridlaw is the critical
boundary case of the generalized negative binomial mass function
of Jain and Consul @jain, with parameters $(r, q, 1\/q)$.
The forest construction proves normalization at criticality.
For $q = 2$ and $r = 1$ the mass at $k$ is the Catalan number
$binom(2 k, k)\/(k + 1)$ divided by $2^(2 k + 1)$. These distributional
identities evaluate the extremal probabilities. The optimization
over predictable strategies enters through Theorem~@main.

#para[One event allowed.]
At $m = 1, a = 2$ the grid optimum and its limit are
$ R^([q]) (1, 2)=(1 - 1\/q)^q + (1 - 1\/q)^(2 q - 1) -> e^(- 1) + e^(- 2) . $<raffle>
Take $q$ trials of probability $1\/q$. If none succeeds, use one
certain success and zeros thereafter. Otherwise take $q$ further
trials of probability $1\/q$. At $q = 100$ the maximum is
$0.5013653461 dots$, compared with $0.4046456846 dots$ for
$200$ independent trials of probability $0.01$.
Under the cap $p_i <= 0.01$,
Proposition~@onecap gives $R_0.01 (1, 2) = 0.4063464560 dots$
even with arbitrarily many trials.

For any $m >= 1$ and $x > 0$, $PP { N(m + x) <= m } < H_m (x)$.
The terminal test omits, for example, paths with $N(x) = 0$ and
$N(m + x) > m$.

#corollary(title: [Equal marginal probabilities])[Fix $a > m$ and $m in NN_0$. If $q a$ is integral, the maximum
@gridlaw at $n = q a$ is attained with $PP(X_i = 1) = 1\/q$
for every $i$. With unrestricted probabilities and binary observations,
$ H_m (a - m) - sup_(A_n = a med "a.s."\
PP(X_i = 1) = a\/n, med 1 <= i <= n) PP(S_n <= m) = Theta_(a, m) (n^(- 1)). $<equalprob>] <marginals>

#proof[In the grid construction use probability $1\/q$ until the first hit
of $c$, continuing to the horizon if the count exceeds $m$.
At a hit with count $k < m$ there are $q(m - k)$ slots left. Reveal a
uniform subset of $m - k$ of these slots at the hitting time, using
fresh randomness. Set the outcomes to one on the subset and zero
elsewhere. This preserves $A_n = a$ and the terminal count on a hit.
For any slot $i$, on no hit before $i$ the conditional probability
is $1\/q$. On each earlier hitting history, before the subset is
drawn, the inclusion probability of slot $i$ is also $1\/q$. Averaging
gives the claimed marginals.

For general $n$ sufficiently large, put $q = floor.l n\/a floor.r$ and
$a' = n\/q$. Use the preceding construction with total $a'$ and
independently retain each success with probability $a\/a'$, revealing
the retention variables one at a time. Keep the original process in
the filtration. Each conditional mean is multiplied by $a\/a'$, so
the new total is $a$, every marginal is $a\/n$, and the count can only
decrease. Since $0 <= a' - a < a\/q$, the coupling in the proof of
Theorem~@main gives
$R^([q]) (m, a') = H_m (a - m) + O_(a, m) (1\/n)$.
The opposite bound on the gap follows from @finite.]

Equal #emph[conditional] probabilities $p_i = a\/n$ would force
independence. Here the subset is known before the corresponding
outcomes, so some conditional probabilities are zero or one.

= Inversion and simultaneous coverage
<inference>
Throughout this section $X_i$ is binary and the probabilities are
unrestricted. We call $A_n$ the total exposure. A fixed exposure
means that $A_n$ has the same value on every path. The individual
conditional means may still depend on the observations.

== Fixed exposure and simultaneous limits
<fixed-exposure-and-simultaneous-limits>
Let $x_(m, alpha)$ solve $H_m (x) = alpha$ for $0 < alpha < 1$.
The solution is unique by Lemma~@convex. Adding an independent
forest also proves strict decrease. Write $u(m) = m + x_(m, alpha)$.

#corollary[For deterministic $A_n = a$, the rule $u(S_n)$ is the pointwise
smallest nondecreasing function of the count alone satisfying
$ PP { u(S_n) < a } <= alpha quad "for every " n " and every feasible " a . $
For $n >= 1$, $min(1, u(S_n)\/n)$ therefore bounds the average risk
from above with coverage at least $1 - alpha$. Minimality applies
to a single exposure rule used across horizons.] <minimal>

#proof[Since $H_(m + 1) (x) > H_m (x)$ for $x > 0$, the offsets increase strictly.
For fixed $a$, either the error event is empty or it is $S_n <= m$
where $m$ is the largest integer with $u(m) < a$. Its probability is
bounded by $H_m (a - m) < alpha$. Conversely, if a nondecreasing rule
has value $v(m) < u(m)$, take $max(m, v(m)) < a < u(m)$. By
Theorem~@branch some finite experiment with $A_n = a$ has
$PP(S_n <= m) > alpha$. On that entire event $v(S_n) < a$.]

#para[A threshold chosen before the experiment.]
​<monitorproof>
Even with random exposure, for any nonnegative $b$ chosen at time zero,
$ PP { u(S_n) < b <= A_n } <= alpha . $
To see this, partition ${ b > u(0)}$ into the events
$D_k = { u(k) < b <= u(k + 1)}$. Conditioning on any $D_k$ of positive
probability preserves the conditional means because $D_k in cal(F)_0$.
On $D_k$ the event in question requires $S_n <= k$ and $A_n > u(k)$.
Its conditional probability is at most $H_k (u(k) - k) = alpha$ by the
joint form of Theorem~@branch. Sum over $k$. Taking $b = A_n$
also proves coverage when the total is random but determined at time zero.
The same argument applies at an almost surely finite stopping time
$tau >= 1$ by the crossing result. In particular, if $A_tau = a$
almost surely, $min { 1, u(S_tau)\/tau }$ covers $a\/tau$ with
probability at least $1 - alpha$.

#para[No events at a prescribed horizon.]
For $n >= 1$ and $0 <= a <= n$, even for $X_i in[0, 1]$,
$ sup PP(S_n = 0, med A_n >= a)=(1 - a\/n)^n . $
Indeed, the product of $(1 - X_i)\/(1 - p_i)$ over the successive trials
is a nonnegative supermartingale starting at one, with a factor set
to zero when $p_i = 1$. A path with $S_n = 0$ almost surely has no such
factor. On the displayed event, the arithmetic--geometric mean
inequality gives $product_i (1 - p_i)<=(1 - a\/n)^n$.
The expectation bound proves the claim for $a < n$. The event is null
at $a = n$. Independent Bernoulli trials of parameter $a\/n$ attain
equality. Thus the exact zero-count risk limit is $1 - alpha^(1\/n)$.
This controls an error at count zero alone.

#para[Checking several counts.]
If $A_n$ depends on outcomes, the cutoff in the proof of
Corollary~@minimal can be random. For $M in NN_0$ the exact
worst-case error of the fixed-exposure rule is
$ sup PP { exists t : med S_t <= M, med A_t > u(S_t)} = PP { exists thin 0 <= k <= M : med N(u(k)) <= k } . $
This follows from Theorem~@main and continuity for strict
crossings. The reduction @reduce leaves $u(k)$ unchanged
because the offsets increase. Freezing at the first miss gives
the same supremum for a terminal check restricted to counts at most $M$.
At count zero, $u(0) = - log alpha$ uses the entire error probability.
The first additional term in @rec is $u(0)e^(- u(1)) > 0$.
For $alpha = 0.05$, the error is $0.07269$ at $M = 1$, $0.13782$
at $M = 10$ and $0.22553$ at $M = 100$ (rounded).

In fact the worst-case miss probability tends to one as $M$ grows.
For the centered exponential walk $Z_j = T_j - j$, the law of the
iterated logarithm gives $limsup_j Z_j\/sqrt(j) = oo$ almost surely.
Proposition~@asym gives $u(k) - k = O_alpha (sqrt(k))$, so almost
surely $T_(k + 1) > u(k)$ for infinitely many $k$.

For a simultaneous guarantee choose $M$ first. Theorem~@main gives
$ PP { exists t : med S_t <= M, med A_t >= S_t + x_(M, alpha) } <= alpha $
with equality in the supremum. This is the smallest common offset,
since $H_M$ is strictly decreasing. Equation~@rec also permits
other allocations of the error probability across counts.
For a fixed horizon with random exposure, Mannalath et al.~@mannalath[Supplement, Propositions S1--S2] invert mixture
martingale bounds on $A_n$ and $S_n$.
For confidence sequences covering the running average of the conditional
means at all times, see Howard et al.~@howardcs[Theorem~4] and
Chugg and Ramdas @chugg.

One can also calibrate an infinite count boundary. Take
nondecreasing offsets $beta_k$ with $beta_0 = 0$ and
$liminf_(k -> oo) beta_k\/sqrt(2 k log log k) > 1$.
The iterated logarithm law implies that
$T_(k + 1) - k - beta_k -> - oo$ almost surely. Hence its maximum over
$k >= 0$ is finite and attained. The maximum has no atoms because
each arrival time has a density. Its tail decreases continuously
from one at zero to zero at infinity. Choose $c$ with tail probability
$alpha$. Applying Theorem~@main to increasing prefixes gives
an exact worst-case crossing probability of $alpha$ for
$b_k = k + beta_k + c$.

#para[Numerical inversion.]
Table~@tab:limits reports the roots for fixed budgets. The
Poisson entries are limiting exposure thresholds for independent equal
probabilities. The optimal fixed-sample rules for independent trials
with possibly unequal deterministic probabilities are studied in
#cites(<mattner>, <bancal>).

#figure(
  table(
    columns: 7,
    align: right,
    column-gutter: (0.9em, 0pt, 0pt, 1.1em, 0pt, 0pt),
    table.hline(stroke: 0.8pt),
    [],
    table.cell(colspan: 3, align: center)[50% coverage],
    table.cell(colspan: 3, align: center)[95% coverage],
    table.hline(start: 1, end: 4, stroke: 0.4pt),
    table.hline(start: 4, end: 7, stroke: 0.4pt),
    [Events $m$], [Poisson], [Feedback], [Freedman], [Poisson], [Feedback], [Freedman],
    table.hline(stroke: 0.5pt),
    [0], [0.6932], [0.6932], [0.6932], [2.9958], [2.9958], [2.9958],
    [1], [1.6784], [2.0088], [2.6784], [4.7439], [4.8830], [5.7439],
    [2], [2.6741], [3.2403], [4.1560], [6.2958], [6.5386], [7.6891],
    [5], [5.6702], [6.7470], [8.1138], [10.5131], [10.9862], [12.6283],
    [10], [10.6686], [12.3466], [14.1991], [16.9623], [17.7113], [19.8539],
    [100], [100.6669], [106.9162], [112.2407], [118.0793], [120.9553], [126.5141],
    table.hline(stroke: 0.8pt),
  ),
  caption: [Upper limits on a fixed $A_n$, rounded upward to four decimals.
    The columns invert the Poisson tail, the sharp adaptive bound
    @critical and Freedman's inequality @freedmanBound.
    For $A_n\/n$, divide by $n$ and truncate at one.],
) <tab:limits>

For $a = 2, m = 1$ the independent benchmark is sharp even under
heterogeneous deterministic probabilities. For independent Bernoulli trials of total
mean $a$, Hoeffding @hoeffding bounds $PP(S_n <= m)$ by
$PP(Bin(n, a\/n) <= m)$ for integers $0 <= m <= a - 1$.
Padding with a zero trial and applying the
same inequality shows that this binomial probability cannot decrease
with $n$. For $a = 2$ and $m = 1$ it is therefore at most $3 e^(- 2)$.

The Freedman columns invert @freedmanBound at the stated
error probability, choosing the root $a > m$. At fixed integer $m$
and $a -> oo$, the sharp bound and the Poisson tail are both
asymptotic to $e^(- a) a^m\/m !$ by @critical. Freedman's
bound has the same exponential rate. For $m > 0$ its ratio to the
sharp bound tends to $e^m m !\/m^m$.

#para[The cost of using a Poisson limit.]
​<double>
Let $F_m (a) = PP { Pois(a) <= m }$. For $x > 0$,
$ F_m (m + x) <= H_m (x) <= 2 F_m (m + x). $
Indeed, condition on the first checkpoint $k$ at which $N(x + k) <= k$.
The count there is exactly $k$. The remaining increment to time $m + x$
is an independent $Pois(m - k)$ variable, which is at most $m - k$
with probability at least half. To check this last fact for integer
$r = m - k > 0$, write $F_r (r) = PP(T_(r + 1) > r)$. The density proportional to
$t^r e^(- t)$ is larger at $r + v$ than at $r - v$ for $0 < v < r$, since
$log((1 + u)\/(1 - u)) > 2 u$ for $0 < u < 1$. The case $r = 0$ is immediate.

Let $v_alpha (m)$ solve $F_m (v_alpha (m)) = alpha$, with
$0 < alpha <= 1\/2$. Then $v_alpha (m) > m$. For a fixed total $A_n = a$,
$ PP { v_alpha (S_n) < a } <= 2 alpha . $
Use the largest $m$ with $v_alpha (m) < a$, as in Corollary~@minimal.
The factor two is sharp. Take $a = v_alpha (m) + 1\/m$ as $m -> oo$.
By the Poisson central limit theorem, $(a - m)\/sqrt(m) -> Phi^(- 1) (1 - alpha)$. Proposition~@asym and its proof give
$H_m (a - m)-> 2 alpha$, using monotonicity when $alpha = 1\/2$.
Theorem~@branch lets us approach this probability with finite
experiments. Thus inverting the Poisson tail at $alpha\/2$ gives a
simple conservative rule for fixed exposure.

== The large-count correction
<the-large-count-correction>
Write $phi.alt, Phi$ for the standard normal density and distribution
function. For independent mean-one exponentials $E_i$, set
$Z_j = sum_(i = 1)^j (E_i - 1)$. The arrival-time representation gives
$ H_m (x) = PP { max_(1 <= j <= m + 1) Z_j > x - 1 } . $
The half-normal limit and its correction fit the theory of corrected
diffusion approximations @siegmund. Working directly with the
crossing law lets us account for the shift by one and bound the
remainder in the quantile expansion.

#proposition[For fixed $0 < alpha < 1$ and $z = Phi^(- 1) (1 - alpha\/2)$,
$ x_(m, alpha) = z sqrt(m) + z^2\/3 + O_alpha (m^(- 1\/2)). $
For fixed $x > 0$, $1 - H_m (x)tilde.op x sqrt(2\/(pi m))$.] <asym>

#proof[We sum the complementary tail in @critical. Let $y$ range
over a compact subset of $(0, oo)$ and set $x = y sqrt(m)$.
Uniformly over this set and $k > m$, Stirling's formula and the
expansion of $log(1 + x\/k)$ give
$ frac(x, x + k) pi_k (x + k) = x / k^(3\/2) phi.alt(x\/sqrt(k))[1 - x / k + frac(x^3, 3 k^2) + O ( m^(- 1) )] . $
The omitted log terms are bounded by constants times
$k^(- 1) + x^2\/k^2 + x^4\/k^3$. With $u = k\/m$ the leading integrand is
$f_y (u) = y u^(- 3\/2) phi.alt(y\/sqrt(u))$, and the correction has integrand
$f_y (u)(- y\/u + y^3\/(3 u^2))$. Their derivatives are bounded by
$C u^(- 5\/2)$ on $\[1, oo\)$, uniformly on the chosen compact set.
The Riemann sum error is thus $O(m^(- 1))$, and the summed error from
the bracket is also $O(m^(- 1))$ since $m^(- 1) sum_(k > m) f_y (k\/m) = O(1)$.
Substitution of $v = y\/sqrt(u)$ yields
$ 1 - H_m (y sqrt(m)) = 2 Phi(y) - 1 + frac(2, y sqrt(m)) integral_0^y (v^4\/3 - v^2)phi.alt(v) thin d v + O(m^(- 1)). $
The integral equals $- y^3 phi.alt(y)\/3$. By monotonicity,
$y_m = x_(m, alpha)\/sqrt(m)$ lies near $z$ for large counts.
Since $phi.alt(z) > 0$, the expansion first gives $y_m - z = O(m^(- 1\/2))$.
Substituting this estimate back yields $y_m - z = z^2\/(3 sqrt(m)) + O(m^(- 1))$.
For fixed $x$, summing the asymptotic equivalent
$x\/(sqrt(2 pi) k^(3\/2))$ proves the second assertion.]

== Underestimation by the binomial rule
<walkproof>
For independent trials with a common probability, Taleb @taleb
studies the smallest nondecreasing upper limit with coverage at
least one half. This is the one-sided Clopper--Pearson rule $q_n$
defined by
$ PP { Bin(n, q_n (j)) <= j } = 1\/2 quad (j < n), wide q_n (n) = 1 . $
Under feedback it can underestimate $A_n\/n$ more than half the time
with just three trials. Take $p_1 = 0.3$. If $X_1 = 0$, use $(p_2, p_3)=(0.3, 1)$.
If $X_1 = 1$, use $(0.65, 0.65)$. Either way $A_3 = 1.6$, and
$ PP(S_3 <= 1) = 0.7^2 + 0.3(0.35)^2 = 0.52675 . $
On this event the reported limit is at most $1\/2 < 1.6\/3$.

#para[An exact finite-sample error probability.]
Coverage can approach zero. The idea of using fair flips until
a lead can be secured appears in a comment by bobuhito @bobuhito
on Chow's question @chow. Here we reverse the roles of heads and tails. For $n = 2 r$, toss fair coins until
$i - 2 S_i = 2$ for the first time. Since $i$ is even, fill the remaining
slots with $(n - i)\/2$ certain successes and as many certain failures.
Every path has $A_n = r$. On a hit, $S_n = r - 1$, so by symmetry the
binomial upper limit is strictly below $1\/2$.

To compute the hit probability, run the fair walk for all $n$ steps.
Reflection after the first visit
to 2 pairs paths that hit and end below 2 with paths ending above 2.
Thus for $Y tilde.op Bin(2 r, 1\/2)$ the probability of a hit is
$ PP(Y >= r + 1) + PP(Y > r + 1) = 1 - PP(Y = r) - PP(Y = r + 1)-> 1 . $
The probability of underestimation equals this hitting probability.
Indeed, without a hit $S_n >= r$ and $q_n (S_n) >= 1\/2$. For the
unmodified walk it is $PP(Y < r)=(1 - PP(Y = r))\/2$.
At $n = 200$ the two probabilities are $88.79 %$ and $47.18 %$,
respectively. On the hit event $q_200 (99)tilde.eq 0.4975$ while
$A_200\/200 = 0.5$. The frequency of underestimation can thus be
large even when its magnitude is small.

#corollary[There are adapted binary experiments with $A_n = a$ almost surely,
$PP(X_i = 1) = a\/n$ for every $i$, $a\/n -> 0$, and
$PP(n q_n (S_n) < a)-> 1$.] <failure>

#proof[For each $m >= 1$ take $a = m + 1$. For fixed $m$, the binomial threshold in exposure units
converges to the median of a
$"Gamma"(m + 1, 1)$ law @taleb, strictly below its mean
$m + 1$. To see strictness, pair Poisson masses at $m - j$ and $m + 1 + j$
for mean $m + 1$. The upper-to-lower ratio starts at one and increases
since $(m + 1)^2\/((m - j)(m + 2 + j)) > 1$ for $0 <= j < m$.
The upper side also has unpaired mass, so the Poisson lower tail at
mean $m + 1$ is below $1\/2$. By Corollary~@marginals, for all
sufficiently large $n$ we can impose the claimed marginals while
ensuring $PP(S_n <= m) >= H_m (1) - 1\/m$. Choose such an $n$ with
$n q_n (m) < m + 1$ and $a\/n <= 1\/m$. By monotonicity, $q_n$
underestimates the average risk at every count up to $m$.
As $m$ grows, Proposition~@asym shows that the probability of
these counts tends to one.]

Individual $p_i$ can still equal one as the average risk tends to zero.

= Lower tails for observations in the unit interval
<general>
We now allow arbitrary $[0, 1]$-valued observations. The auxiliary
problem imposes a pathwise bound on $S_n$ and optimizes a tail of
$A_n$. A shift of both arguments by one recovers the joint tail.

For $r, t >= 0$ put $B(r, t) = 1$ when $t <= r$ and $B(0, t) = 0$ for $t > 0$.
For $r > 0$ write
$ r = k + theta, wide k = ceil.l r ceil.r - 1, wide 0 < theta <= 1 . $
For integer $r$ this convention gives $theta = 1$. For $t >= r$ set
$ B(r, t) = e^(-(t - r)\/theta) + 1 / theta integral_0^(t - r) e^(- s\/theta) B(k, t - s) thin d s . $<Bdef>
To interpret the recursion, wait an exponential time of mean
$theta$. If the wait exceeds $t - r$, the strategy wins. Otherwise
the allowance falls from $r$ to $k$ at the end of the wait.
In particular, $B(r, t) = e^(1 - t\/r)$ when $0 < r <= 1$ and $t >= r$.

#theorem[For adapted observations in $[0, 1]$ and real $r, t, m, a >= 0$,
$ sup_(S_n <= r med "a.s.") PP(A_n >= t) = B(r, t), $<realized>
$ sup PP(S_n <= m, med A_n >= a) = sup_(A_n = a med "a.s.") PP(S_n <= m) = B(m + 1, a + 1). $<boundedjoint>
All suprema range over finite horizons. Requiring $S_n = r$ almost
surely leaves the first supremum unchanged. In @boundedjoint
we may also test the joint event at a finite stopping time or ask
whether it occurs at any time along a path. For integer $m >= 0$
and $x > 0$,
$ B(m + 1, m + 1 + x) = H_m (x). $
For $m = ell + theta$ with $ell in NN_0$ and $0 < theta < 1$,
$ B(m + 1, m + 1 + x) = e^(- x\/theta) + 1 / theta integral_0^x e^(- s\/theta) H_ell (x + theta - s) thin d s . $<fraction>
For $t > r > 0$ in @realized, or $a > m$ in @boundedjoint,
the gap between each displayed supremum and its $n$-trial version
has order $1\/n$ for fixed thresholds.] <bounded>

For the joint event at an integer cutoff, binary observations give
the same supremum as arbitrary observations in $[0, 1]$. At a
fractional cutoff the two values can differ substantially.
For $m = 1\/2$ and $a = 1$, the sharp probability is
$3 e^(- 1) - 2 e^(- 3\/2)$ by @fraction. Restricting the observations
to be binary reduces it to $e^(- 1)$.

== Interpolation in the remaining allowance
<interpolation-in-the-remaining-allowance>
For $t >= r > 0$ use right derivatives at $t = r$ and put
$ q_r (t) = - partial_t B(r, t) = frac(B(r, t) - B(k, t), theta), wide lambda_r = q_r (r). $<qdef>
Changing variables to $t - s$ in @Bdef gives this identity.
Write $q_0 (t) = 0$ for $t > 0$. Differentiation yields
$theta q'_r = q_k - q_r$. Each function is smooth on its right
half-line. For $0 < r <= 1$ we have
$q_r (t) = e^(1 - t\/r)\/r$. For $k >= 1$,
$ lambda_(k + theta) = 1 / theta integral_k^(k + theta) q_k (v) thin d v . $
Suppose inductively that $q_k$ is positive and strictly decreasing.
The average then exceeds $q_k (k + theta)$. The differential equation implies
$q_r (t) > q_k (t)$ and $q'_r (t) < 0$ for all $t >= r$, since the
difference solves a linear equation with positive forcing $- q'_k$.
Hence $B(r, dot.op)$ is strictly convex on $\[r, oo\)$. The averages
also show that $lambda_r$ is nonincreasing in $r$, with matching
one-sided limits at positive integers.

#lemma[For $t >= r > 0$ and $0 <= u <= min(1, r)$,
$ B(r - u, t) <= B(r, t) - u q_r (t). $<chordineq>
Equality holds at $u = theta$.] <chord>

#proof[The proposed chord joins the values at allowances $r$ and $k$.
We first control the graph between these endpoints, then extend the
comparison past $k$ when the step is larger than $theta$.
Start with slopes within a single interval $\(k, k + 1\]$.
For $0 < v <= 1$ and $s > 0$ define
$ J_v (s) = cases(
  (1 - B(k, k + s))\/s\, quad & s <= v\,,
  q_(k + v) (k + s)\, quad & s >= v .,
) $
The branches agree at $v$. The first is a decreasing average of
$q_k$ for $k >= 1$ and equals $1\/s$ for $k = 0$. Both decrease and
satisfy
$ min(s, v)J'_v (s) = q_k (k + s) - J_v (s). $<J>
If $0 < v <= w <= 1$, then $J_v = J_w$ up to $v$ and
$min(s, w)J'_v <= q_k (k + s) - J_v$ afterwards.
An integrating factor yields $J_v <= J_w$. With $s = t - k >= theta$
and $v = theta - u$, this proves @chordineq for $u < theta$
by @qdef. At $u = theta$ the bound is an equality.

If $u > theta$ then $k >= 1$. Write $v = 1 + theta - u in\[theta, 1\)$, so
$r - u = k - 1 + v$. For $s >= 0$ put
$ D(s) = frac(B(k, k + s) - B(k - 1 + v, k + s), 1 - v) . $
Applying the preceding case at the integer $k$ gives $D(0) >= q_k (k)$.
By @qdef, $v D' = q_k (k + s) - D$. For comparison,
$J_theta (0 +) = q_k (k)$, and @J gives
$v J'_theta <= q_k (k + s) - J_theta$ since $v >= theta$.
Thus $D(s) >= J_theta (s)$. Taking $s = t - k$ yields
$B(r - u, t) <= B(k, t)-(1 - v)q_r (t)$, which is @chordineq.]

== The sharp bound and the cost of a finite horizon
<the-sharp-bound-and-the-cost-of-a-finite-horizon>
#proof(title: [Proof of Theorem~@bounded])[For @realized, let $r$ be the remaining allowance for $S$
and $t$ the remaining target for $A$. When $t > r > 0$, the next
observation $X$ satisfies $0 <= X <= min(1, r)$ and has conditional
mean $p$. In this step we condition on the past. If $p <= t - r$,
Lemma~@chord at $t - p$ and convexity give
$ EE B(r - X, t - p) <= B(r, t - p) - p q_r (t - p) <= B(r, t). $<Bstep>
If $p > t - r$, put $z = t - p in(0, r)$. When $r - X < z$, apply
Lemma~@chord at the smaller allowance $z$ with $u = z - r + X <= 1$.
When $r - X >= z$, the next value is one. In either case
$ B(r - X, z) <= 1 - lambda_z (z - r + X). $
The conditional expectation is at most
$1 - lambda_z (t - r) <= 1 - lambda_r (t - r) <= B(r, t)$.
The final inequality in each case uses a tangent to $B(r, dot.op)$.
If $r = 0$, no positive step is possible. Stopping when $t <= r$
gives a supermartingale that equals one on reaching the target.

To approach the bound, start at $(r_0, t_0)$ with $t_0 > r_0 > 0$.
Choose $h > 0$ no larger than the initial $theta$. While $t > r > 0$,
take $p = min(h, t - r)$ and choose $X = theta$ with probability
$p\/theta$ and zero otherwise, using the current decomposition
$r = k + theta$. The first positive observation leaves an integer
allowance, so all later positive observations have size one.
Each step gives equality in @chordineq. The tangent in
@Bstep costs at most $L p^2\/2$, where $L$ bounds the second
derivatives over the finitely many allowance levels visited and
$r <= t <= t_0$. Since $sum p <= t_0$ up to stopping, the total
expected loss is at most $L h t_0\/2$.

Each step shorter than $h$ ends this phase or reduces the allowance
to a smaller integer. At $t = r$, spend the remaining allowance
deterministically in pieces of size at most one. At $r = 0 < t$, the
attempt has failed. In both cases $S_n = r_0$. Before padding, the
strategy takes at most $floor.l t_0\/h floor.r + 2 ceil.l r_0 ceil.r + 1$
steps. Taking $h = 2 t_0\/n$ for sufficiently large $n$ gives the lower
bound up to $O(1\/n)$. If $t_0 <= r_0$, deterministic spending suffices.

For the upper bound in @boundedjoint, stop the first time
$S > m$ or at the terminal time, whichever comes first. On a win,
append one certain unit. The sum is now at most $m + 1$ on every
path, and the compensator is at least $a + 1$ on every win. The bound
follows from @realized. For stopping times and pathwise
crossings, freeze at the first joint hit and let the finite horizon
increase.

Conversely, start the preceding strategy at $(m + 1, a + 1)$ for $a > m$.
Every positive remaining allowance is at least one, so before
stopping we have $t - p >= r >= 1$ at each step. On reaching $t = r$,
spend only $r - 1$ deterministically. Then $A_n = a$ and $S_n = m$.
On failure ($r = 0$), spend the remaining budget $t - 1$ on Bernoulli
trials. This keeps $A_n = a$ on every path. A bounded number of
extra trials preserves the $O(1\/n)$ loss. For $a <= m$,
take deterministic observations summing to $a$.

At integer $r$, the recursion @Bdef coincides with
@first for unit spacings, so $B(m + 1, m + 1 + x) = H_m (x)$ for
integer $m$. One more application of @Bdef gives @fraction.

To see why a loss of order $1\/n$ is unavoidable in @realized,
write $b = B(r_0, t_0) > 0$ with $t_0 > r_0 > 0$.
We need a uniform lower bound $eta > 0$ on $- q'_r (t)$ for
$r_0\/2 <= r <= r_0$, $r <= t <= t_0$. For $r <= 1$ this follows
from the explicit formula. For $k >= 1$, the average defining
$lambda_r$ gives
$ - q'_r (r) = frac(lambda_r - q_k (r), theta) >= inline(1 / 2) min_(k <= v <= t_0) (- q'_k (v)). $
Differentiating $theta q'_r = q_k - q_r$ shows that the lower bound
persists. Since only finitely many $k$ occur, both tangent bounds
on this range lose at least
$eta min(p, t - r)^2\/2$.

Set $delta = min((t_0 - r_0)\/2, r_0 b\/8)$ and let $J$ be the first
index with $A_J >= delta$, or $n + 1$ if none. Since
${ i < J } = { A_i < delta }$ is predictable,
$EE S_(J - 1) = EE A_(J - 1) <= delta$.
Except on an event of probability at most $b\/4$, we have
$S_(J - 1) <= r_0\/2$. On every winning path outside this exception,
each step through $J$ starts with $r >= r_0\/2$ and $t - r >= delta$.
The sum of $min(p, t - r)$ over these steps is therefore at least
$delta$. If the probability of a win is $P$, summing the losses
and applying Cauchy--Schwarz gives
$b >= P + eta delta^2 (P - b\/4)\/(2 n)$. This bounds the gap from below.
The reduction by one additional trial gives the same order for
@boundedjoint.]

== Consequences and comparisons
<consequences-and-comparisons>
#corollary[For real $m >= 0$ define $x_(m, alpha) > 0$ by
$B(m + 1, m + 1 + x_(m, alpha)) = alpha$, $0 < alpha < 1$.
Then $u(m) = m + x_(m, alpha)$ is the pointwise smallest nondecreasing
upper limit based on $S_n$ alone with coverage at least $1 - alpha$
over all finite horizons and adapted observations in $[0, 1]$ with
deterministic $A_n$. The expansion in Proposition~@asym for
$x_(m, alpha)$ holds as $m$ tends to infinity through real values.] <continuousrule>

#proof[For fixed $r > 0$, $B(r, t)$ decreases continuously from one to zero
on $\[r, oo\)$ by @qdef and @Bdef, so the root exists
and is unique. Appending deterministic observations summing to
$d > 0$ increases both sums by $d$, so @boundedjoint gives
$x_(m + d, alpha) >= x_(m, alpha)$. For fixed $a$, the set of $s >= 0$
with $u(s) < a$ is a bounded lower interval or empty. For every $m$
in it, $PP(S_n <= m) <= B(m + 1, a + 1) < alpha$. If the interval
excludes its upper endpoint, approach it from below to obtain
coverage. For minimality, choose the intermediate value of $a$ as
in Corollary~@minimal and apply @boundedjoint. The
offset lies between those at $floor.l m floor.r$ and $ceil.l m ceil.r$,
whose expansions agree to the stated order.]

#para[Comparison with Freedman's bound.]
Fix $0 < m < a$, put $v = m\/a$, and define
$W_j (x) = e^(-(1 - v)(j + x)) v^(- j)$ for real $j >= 0$.
Write $cal(B)_j (x) = B(j + 1, j + 1 + x)$. For $j > 0$ take
$d = j - ceil.l j ceil.r + 1 in\(0, 1\]$. Equation @qdef gives
$ d cal(B)'_j (x) + cal(B)_j (x) = cal(B)_(j - d) (x + d). $
The corresponding left side for $W$ is
$(1 - d + d v)W_j (x) >= v^d W_j (x) = W_(j - d) (x + d)$ by the weighted
arithmetic--geometric mean inequality. Since $W_0 (x) >= cal(B)_0 (x) = e^(- x)$ and
$W_j (0) > 1 = cal(B)_j (0)$ for $j > 0$, comparison of these linear equations
gives $cal(B)_m (a - m) < W_m (a - m)=(a\/m)^m e^(m - a)$.

#para[A bound on total risk.]
For nonnegative adapted observations with $S_n <= r$ almost surely,
Osękowski @ose[Theorem~1.5(iii)] gives the sharp bound
$e^(1 - t\/r)$ for $PP(A_n >= t)$, $t > r > 0$, without a separate
constraint on each observation. Pemantle @pemantle gives an
exponential comparison in convex order. When $r <= 1$, the bound on
each observation holds automatically. For $t > r > 1$, imposing it
strictly improves the bound,
$ B(r, t) < e^(1 - t\/r) . $
To verify this, take $E_r (t) = e^(1 - t\/r)$ and $r = k + theta$ with $k >= 1$.
Then
$theta E'_r + E_r = (k\/r)E_r > E_k$ because
$(k\/r)e^(t(1\/k - 1\/r)) > 1$. Induction in @qdef starts at $0 < r <= 1$.

The restriction on $S_n$ must hold almost surely. Toss two fair
coins. If both outcomes are zero, use $(p_3, p_4)=(1, 0)$.
Otherwise toss two more fair coins. In either case $A_4 = 2$, yet
$ PP(S_4 <= 1, med A_4 >= 2) = inline(1 / 4) + inline(1 / 2) dot.op inline(1 / 4) = inline(3 / 8) > e^(- 1) . $
Truncating each $X_i$ by $ind_({ S_n <= 1 })$ can reduce its
conditional mean even on the event ${ S_n <= 1 }$.

#para[Feedback in blocks.]
Suppose we observe binary outcomes in blocks of $d$ trials.
Information stays fixed within each block, and outcomes in a block
may have arbitrary dependence. Let $A$ be the sum of the individual
probabilities computed at the start of each block. If the total count
is almost surely bounded by an integer $K >= 1$, then
$ sup PP(A >= t) = B(K\/d, t\/d). $
Dividing each block count by $d$ gives an observation in $[0, 1]$.
Conversely, every jump in the construction for @realized
is a multiple of $1\/d$, including those in the deterministic
completion, so a block of binary outcomes can realize each jump.
For $K = 2$ and $t = 3$, immediate feedback gives $e^(- 1) + e^(- 2)$,
while observing outcomes in pairs gives $e^(- 1\/2)$.
The larger number uses the freedom to make both results in a pair
identical and to compute both probabilities before seeing either
result. With conditionally independent outcomes within each block,
delaying the feedback alone cannot raise the immediate-feedback
supremum.

#para[Quadratic variation.]
For a real discrete martingale $M$ with $abs(Delta M_i) <= 1$, take
$X_i = (Delta M_i)^2$. Then $S_n = [M]_n$ and $A_n = chevron.l M chevron.r_n$
with both variations starting at zero. The bounds in @realized
and @boundedjoint are sharp for these variations as well.
Given any adapted $X_i in[0, 1]$, take martingale differences
$epsilon.alt_i sqrt(X_i)$. Choose the fair signs independently of one
another and of the entire experiment, revealing each at its own
step. This correspondence also appears in @ose[Section~2].

= Upper tails and sequential allocation
<other>
Derman, Lieberman and Ross @dlr studied the following allocation
problem. A system needs at least $m$ working components, and at most
$n$ may be built in sequence from a budget of $a$. A component on
which $x <= 1$ is spent works with probability $x$, and each amount
may depend on the earlier outcomes. Chow @chow later asked the same
question about coins: maximize the probability of at least $m$ heads
in $n$ flips, choosing the probability of heads before each flip
subject to a total budget of $a$.

For $m = 2$ the technical report @dlrreport[Section~4] gives the
optimal policy and its value at every $n$. For general $m$ it proposes
a policy and conjectures that it is optimal. Rosen @rosen proposed
a strategy for the limit $n -> oo$ and gave a recursion for its
success probability. It is the form taken by the conjectured policy as
$n -> oo$. He left optimality open.

At fixed $n$, exchanging heads and tails turns $S_n <= m$ with
$A_n = a$ into at least $n - m$ tails with budget $n - a$. Thus the
two binary problems are equivalent at a given horizon. Letting
$n$ grow with $m, a$ fixed in one problem makes both parameters
grow in the other.

We prove that Rosen's strategy is optimal in this limit and extend
the result to arbitrary $[0, 1]$-valued observations. The same Poisson
arrival times that describe the lower tail give the exact supremum
over horizons. Section~@fixed treats a prescribed $n$, where the
conjectured policy is optimal for small budgets but not in general.

Use the arrival times $T_i$ of a rate-one Poisson process with $T_0 = 0$.
For $r = k + theta > 0$ with $k = ceil.l r ceil.r - 1$ and $0 < theta <= 1$,
write
$ E_k (theta) = { T_i <= theta + i - 1, med 1 <= i <= k } . $
The empty intersection has probability one. Define
$ U_r (t) = 1 / theta EE lr(size: #120%, [ (t - T_k)_(+) ind_(E_k (theta)) ]) quad (0 <= t <= r). $<upperdef>
Set $U_r (t) = 1$ for $t > r$, and $U_0 (t) = 1$ for $t >= 0$.

#theorem[For adapted observations in $[0, 1]$ and real $m, a >= 0$,
$ sup PP(S_n >= m, med A_n <= a) = sup_(A_n = a med "a.s.") PP(S_n >= m) = U_m (a). $<upperformula>
The first supremum is unchanged if we ask whether the joint event
ever occurs. Binary observations suffice for integer $m$.
For $0 < a < m$, $U_m (a)<(a\/m)^m e^(m - a)$. The two tail formulas
have boundary slopes of equal magnitude,
$ U'_r (r -) = lambda_r = - partial_t B(r, r +) = frac(PP(E_k (theta)), theta), wide r > 0 . $<common>] <upper>

#proof[For $0 < r <= 1$ we have $U_r (t) = t\/r$ on $[0, r]$.
For $r > 1$ and $0 <= t <= r - 1$, condition on the last independent
exponential increment in $T_k$. Whenever $T_k <= t$, the final
constraint $T_k <= r - 1$ is automatic. Since $r - 1 = (k - 1) + theta$,
$ U_r (t) = integral_0^t e^(- s) U_(r - 1) (t - s) thin d s, wide U'_r (t) + U_r (t) = U_(r - 1) (t). $<upode>
For $r - 1 <= t <= r$, @upperdef is affine with slope
$PP(E_k (theta))\/theta$. The slope equals $lambda_r$ because
the complementary event is a crossing of probability $H_(k - 1) (theta) = B(k, r)$ when $k >= 1$. Formula @common is immediate for
$k = 0$. The derivative is continuous across
$r - 1$ because $T_k$ has no atoms for $k >= 1$. Hence
$U_r (r) = U_r (r - 1) + U'_r (r - 1) = U_(r - 1) (r - 1) = 1$ by induction.
In particular
$ U_r (t) = 1 -(r - t)lambda_r, quad (r - 1)_(+) <= t <= r . $<upline>
The expectation in @upperdef shows that $U_r$ is increasing
and convex on $[0, r]$.

#step[The one-step inequality.]
For $0 <= u <= min(1, r)$ and $0 <= t < r$, we will prove
$ U_(r - u) (t) <= U_r (t) + u U'_r (t). $<upchord>
Suppose first that $t >= (r - 1)_(+)$. Apply @upline and use
$lambda_(r - u) >= lambda_r$ when $t < r - u$. When $t >= r - u$, the
right side is at least one. This covers all $0 < r <= 1$.

We proceed by induction on $ceil.l r ceil.r$. For $r > 1$ and
$0 <= t <= r - 1$, put
$s = r - u > 0$ and $L(t)=(1 - u)U_r (t) + u U_(r - 1) (t)$, the right side
of @upchord by @upode. If $s > 1$, on $0 <= t < s - 1$
we have
$ L' + L = U_(r - 1) + u U'_(r - 1) >= U_(s - 1) = U'_s + U_s $
by induction, since $u < r - 1$. The initial values vanish, so
$L >= U_s$ up to $s - 1$.

On the remaining interval $(s - 1)_(+) <= t <= r - 1$, the function
$U_(r - 1)$ is affine. Solving @upode backwards from $r - 1$ gives
$ 1 - U_r (t)=(r - t)lambda_(r - 1) -(lambda_(r - 1) - lambda_r)e^(r - 1 - t) . $
Consequently
$ frac(1 - L(t), s - t) = lambda_(r - 1) -(1 - u)(lambda_(r - 1) - lambda_r)frac(e^(r - 1 - t), s - t) . $
For $0 < s - t <= 1$ this ratio is nonincreasing in $t$. At the left
endpoint it is at most $lambda_s$ by the preceding comparison,
or by $L(0) = U_s (0) = 0$ if $s <= 1$. We obtain $L(t) >= U_s (t)$
from @upline, with the case $s = t$ following by continuity.
This completes the induction for @upchord.

#step[Upper bound and sharpness.]
It suffices to consider the deterministic budget $A_n = a$. Freeze
the strategy at the first joint win. If a step would exceed $a$,
replace it by one whose mean equals the remaining budget and stop.
On paths that end below $a$, spend the balance in additional trials.
This preserves every win and requires only a bounded number of
extra trials.

Suppose the remaining target is $r > 0$ and the remaining budget is
$0 < t < r$. For a step $X$ of conditional mean $p <= t$, apply
@upchord with $u = X and r$ and take conditional expectations
to obtain
$ EE U_((r - X)_(+)) (t - p) <= U_r (t - p) + p U'_r (t - p) <= U_r (t). $
For $t >= r$ the value is already one, and for $t = 0$ no positive
step is possible. Iteration proves the upper bound.

For $t >= r$ secure the target deterministically and spend any excess.
At $0 < t < r <= 1$ take $X = r$ with probability $t\/r$ and zero otherwise.
For $r > 1$ take a unit Bernoulli trial with
$ p = cases(
  t -(r - 1)\, quad & r - 1 < t < r\,,
  min(h, t)\, quad & 0 < t <= r - 1\,,
) $
for $0 < h < 1$. At integer $r$ this is a finite-step version of
Rosen's strategy. In both cases
$t - p <= r - 1$, so @upode gives equality in the first
inequality of the one-step bound. The tangent in the second is exact
in the affine region and loses at most $C_m p^2$ on small steps.
To see this, use @upode to bound the second derivatives on
the finitely many relevant intervals. The first derivatives agree
at the junctions. The total loss is $O_m (a h)$.

For each remaining target the step from the affine region can occur
at most once. Every other step spends $h$, exhausts the budget or
ends the game. The horizon is therefore bounded for each $h$, and
letting $h arrow.b 0$ proves sharpness. For integer $m$, Bernoulli
trials suffice to spend any excess budget.

#step[Strict comparison.]
Fix $v = m\/a > 1$ and set $Z_r (t) = e^((v - 1)t) v^(- r)$.
For $0 < r <= 1$, $U_r (t) = t\/r <= (t\/r)^r < Z_r (t)$ for $0 < t < r$,
by minimizing the exponential bound over $v$.
Also $Z_r (r) >= 1$ for all $r >= 0$. For $r > 1$ the functions $Z_r$
satisfy the differential equation in @upode, with positive
initial values. Induction therefore gives $U_r < Z_r$ up to $r - 1$.
For $t = r - 1 + p$ with $0 < p < 1$,
$ U_r (t)=(1 - p)U_r (r - 1) + p <= (1 - p + p v)Z_r (r - 1) < Z_r (t) $
by $v Z_r (r - 1) = Z_(r - 1) (r - 1) >= 1$. Taking $r = m$, $t = a$ finishes
the proof.]

For example, $U_2 (t) = t - 1 + e^(- t)$ on $[0, 1]$ and
$U_2 (t) = 1 -(2 - t)(1 - e^(- 1))$ on $[1, 2]$. For $m = 4$ and $a = 3.5$,
the supremum over horizons is $1 - inline(1 / 2)(1 - H_2 (1))tilde.eq 0.78895$.

#para[Comparison with Lenglart's inequality.]
For $0 < a < m$, Lenglart's domination argument @lenglart[p.~172]
gives the bound $a\/m$. Indeed, keep only the increments
$X_i ind_({ A_i <= a })$. The indicator is predictable, so the
expected sum is at most $a$. Every joint hit makes this sum at least
$m$. Markov's inequality proves the claim. The value $U_m (a)$ equals
$a\/m$ for $m <= 1$. For $m > 1$ it is strictly smaller, since $U_m$
is convex on $[0, m]$ with endpoints 0 and 1 and right derivative
zero at 0. Equality with the chord at an interior point would force
affinity throughout.

#para[Evaluation and stopping times.]
Let $J_j (t) = EE(t - T_j)_(+) = t - j + sum_(i = 0)^(j - 1) (j - i)pi_i (t)$ for
$t >= 0$, by integrating the arrival-time distribution. Partition
the paths excluded in @upperdef at the first missed checkpoint.
With $omega_i$ from @rec at $h = 0$ and $c_i = theta + i$ this gives
$ theta U_r (t) = J_k (t) - sum_(i = 0)^(k - 1) omega_i J_(k - i) ((t - c_i)_(+)), wide 0 <= t <= r . $
Both joint bounds extend to possibly infinite stopping times if we
use the limits of the nondecreasing sums. Lower the compensator
threshold to $a - epsilon.alt$ for the lower tail and the sum threshold
to $m - epsilon.alt$ for the upper tail. Apply the finite-time crossing
bounds and let $epsilon.alt arrow.b 0$. Continuity follows from
@Bdef in its second argument and from @upperdef as
$r$ increases to $m > 0$ with $k$ eventually fixed. The cases $a = 0$
in the lower tail and $m = 0$ in the upper tail are immediate.

= Prescribed horizons
<fixed>
== Uniform half-normal approximation
<uniform-half-normal-approximation>
Let $0 < a < n$ and $V = a(1 - a\/n)$. A diffusion argument in
@raphael suggested a half-normal approximation for the allocation
problem of Section~@other. We bound its additive error uniformly, even when $a\/n$
approaches zero or one.

#theorem[For either choice of sign, uniformly in $d >= 0$ as $V -> oo$,
$ sup_(A_n = a med "a.s.") PP { plus.minus(S_n - a) >= d } = 2 Phi(- d\/sqrt(V)) + O lr(size: #120%, ( (log V)\/sqrt(V) )) . $<fixedformula>
The approximation holds both for binary observations and for all
observations in $[0, 1]$, with $n$ prescribed.] <fixedthm>

#proof[We use a special case of Fan's martingale normal approximation
@fan[Theorem~2.1]. Consider a martingale starting at zero with
jumps bounded by one and deterministic final predictable quadratic
variation $V >= 4$. After division by $sqrt(V)$, its terminal law is
within Kolmogorov distance $O((log V)\/sqrt(V))$ of the standard
normal. Indeed, for the normalized differences $xi_i$ and
$epsilon = V^(- 1\/2) <= 1\/2$ we have
$ EE(abs(xi_i)^3 divides cal(F)_(i - 1)) <= epsilon thin EE(xi_i^2 divides cal(F)_(i - 1)), wide sum_i EE(xi_i^2 divides cal(F)_(i - 1)) = 1 . $
These are Fan's conditions (A1) and (A2) with moment parameter
one and variance error zero. His inequality (20) gives
$O(epsilon abs(log epsilon))$.

Replacing $X_i$ by $1 - X_i$ reduces the proof to the plus sign.
For the martingale $M_i = S_i - A_i$,
$ Q = chevron.l M chevron.r_n <= sum_i p_i (1 - p_i) <= V $
by concavity. To form an auxiliary martingale, append $ceil.l V ceil.r$
independent fair signs scaled by $sqrt((V - Q)\/ceil.l V ceil.r)$.
The total predictable variation is now $V$. On $M_n >= d$, the
new martingale finishes at or above $d$ with conditional probability
at least $1\/2$ by symmetry. The normal approximation then gives the
upper bound.

For the lower bound, take independent Bernoulli trials with parameter
$p = a\/n$ until the centered walk first reaches or exceeds
$c = ceil.l a + d ceil.r - a$. Check for a hit through time $n$, including
time zero. On a hit at time $i$, the remaining budget $(n - i)p$
pays for $ceil.l a + d ceil.r - S_i$ certain successes if needed.
Since $(n - i)p <= n - i$, we can spend the balance in the other slots.
Every hit therefore secures a win.

To estimate the hit probability, let a second auxiliary martingale
follow the centered walk until the first hit and then use independent
fair signs scaled by $sqrt(p(1 - p))$. Its predictable variation is
exactly $V$. Without a hit it finishes below $c$. At the first hit
its value is strictly below $c + 1$, so symmetry bounds the conditional
probability of finishing at or above $c + 1$ by $1\/2$. The probability
of a hit is therefore at least twice the terminal tail of this
martingale at $c + 1$. The normal approximation and $0 <= c - d < 1$
give @fixedformula.]

For integer $0 <= m < n$, let $u_n (m)$ be the supremum of $a in[0, n]$
for which the probability of $S_n <= m$ under some binary strategy
with $A_n = a$ exceeds $alpha$. Set $u_n (n) = n$.
As in Corollary~@minimal, this gives the smallest nondecreasing
exposure limit at horizon $n$.
If $V_m = m(1 - m\/n)-> oo$ and $z = Phi^(- 1) (1 - alpha\/2)$, then
$ u_n (m) = m + z sqrt(V_m) + O_alpha (log V_m). $<fixedquantile>
Shortening the budget within the given horizon shows that the
maximal probability is nonincreasing in $a$. At
$a = m + z sqrt(V_m) plus.minus C log V_m$, we have
$V = V_m + O_alpha (sqrt(V_m))$ for each fixed $C$. Substituting
both budgets in @fixedformula brackets $alpha$ for
sufficiently large $C$, since $phi.alt(z) > 0$. The leading correction is
$0.67449 dots sqrt(m(1 - m\/n))$ at half coverage.

The probability of underestimation in Corollary~@failure can
approach one for #emph[any] integer sequence $m = m_n$ with
$V_m -> oo$. Choose $a = m + C log V_m$ for a sufficiently large
absolute constant $C$.
Under independent trials of parameter $a\/n$, the normal approximation
used above gives
$ PP(S_n <= m) = Phi((m - a)\/sqrt(V)) + O((log V)\/sqrt(V)) < 1\/2 $
for large $n$, since $V tilde.op V_m$ and the leading departure from
$1\/2$ has coefficient $- C phi.alt(0)$. Hence $n q_n (m) < a$. At the
same $n, a$, applying the adaptive construction of
Theorem~@fixedthm to failures gives $PP(S_n <= m) >= 1 - O((log V_m)\/sqrt(V_m))$. On this entire event the binomial
rule underestimates the realized average risk.

== Equality in the binomial comparison
<exactn>
Let $P_n (r, a)$ be the largest probability of $S_n >= r$ with
$X_i in [0, 1]$ and $A_n = a$ almost surely. For indicators and
integer $r$ this is the value of the allocation problem of
Section~@other. Derman, Lieberman and Ross found $P_n (2, a)$ for
every $n$ @dlrreport[Theorems~2 and~3]. Granger @granger gave the
binary recursion and solved it for two heads in three and four flips
and for three heads in four flips. Here we retain a classical convex upper bound and ask
when a strategy attains it.

#theorem[Let $1 < r = k + theta <= n$, with $k$ an integer and $0 < theta <= 1$.
For $0 <= a <= r$ and $Y tilde.op Bin(n, a\/n)$,
$ P_n (r, a) <= frac(EE(Y - k)_(+), theta), wide "with equality exactly when" quad a <= frac(n theta, n - k) . $<reach>
For $k = 1$ the remaining range also has an exact formula. Write
$d_j (v)=[1 -(1 - v\/j)^j]\/v$ for $j >= 1$ and $0 < v <= 1$. Then
$ P_n (1 + theta, a) = cases(
  [a - 1 + (1 - a\/n)^n]\/theta\, quad & 0 <= a <= n theta\/(n - 1)\,,
  1 - d_(n - 1) (theta)(1 + theta - a)\, quad & n theta\/(n - 1) <= a <= 1 + theta .,
) $<twoheads>
At integer targets the strategies attaining the displayed bounds
use only binary outcomes.] <finiteexact>

#proof[#emph[The binomial bound.]
For convex $f$ we have $EE f(S_n) <= EE f(Y)$.
The independent comparison goes back to Hoeffding @hoeffding.
Bentkus @bentkus[Eqs.~(3.1)--(3.5)] uses positive parts for
martingale differences with deterministic endpoints. We give the
argument for predictable probabilities whose sum is fixed.

With $N$ steps left, current sum $s$ and remaining budget $t$,
bound the conditional expectation by $EE f(s + Bin(N, t\/N))$.
For $N = 1$ this follows from the chord between zero and one.
For $N > 1$, let the next step have mean $p$, put
$q = (t - p)\/(N - 1)$ and apply induction to the remaining steps.
Their binomial parameter $q$ is known before this step. Convexity
again lets us replace the step by a Bernoulli variable of mean $p$.
The resulting bound is
$ G(p) = EE f(s + xi_p + B_(N - 1, q)), $
where $xi_p$ and $B_(j, q)$ denote independent Bernoulli and
binomial variables with parameters $p$ and $(j, q)$, respectively.
With $Delta f(y) = f(y + 1) - f(y)$, differentiating the finite sum gives
$ G'(p)=(q - p)EE Delta^2 f(s + B_(N - 2, q)). $
Indeed, differentiating in the first probability gives the mean
first difference over the other trials. The other $N - 1$ derivatives
each carry the factor $- 1\/(N - 1)$. Subtracting leaves the displayed
second difference. Thus $G$ is maximized at $p = t\/N$.
Take $f(y)=(y - k)_(+)$ and use
$theta ind_({ y >= r }) <= f(y)$.

#step[Attainment.]
Take independent trials of probability $a\/n$ until the $k$th head.
If it arrives at time $j$, the balance $b = (n - j)a\/n$ is at most
$theta$ in the stated range. If a slot remains, pay $theta$ with
probability $b\/theta$ and zero otherwise. Use zeros thereafter.
The conditional expected excess over $k$ in the original binomial
experiment was exactly $b$. The replacement pays that excess in
expectation and now $theta ind_({ S_n >= r }) = (S_n - k)_(+)$ on every
path. This proves equality.

#step[Necessity.]
The maximum exists. On the compact cube of coordinates
$(p_1, X_1, dots, p_n, X_n)$, the laws with $sum p_i = a$ and
$EE[(X_i - p_i)g(p_1, X_1, dots, p_i)] = 0$ for every continuous
$g$ form a weakly compact set. These are precisely the admissible
laws, by revealing $p_i$ just before $X_i$. The event $S_n >= r$
is closed, so its probability is upper semicontinuous.

Suppose $a > n theta\/(n - k)$ and equality holds. Put $z = a\/n in(0, 1)$.
Every conditional comparison must then be an equality almost surely.
Whenever $0 < k - s < N$ and $0 < t < N$, this forces $p = t\/N$. Indeed, if
$N >= 2$ then $Delta^2 f(s + i) > 0$ for some $i in { 0, dots, N - 2 }$
with $abs(s + i + 1 - k) < 1$. For $0 < q < 1$ this makes the maximum of $G$
unique. For $N = 1$ the budget fixes $p$.
Moreover, if $s$ is nonintegral the step must be binary. The
binomial continuation has positive probability of
$floor.l k - s floor.r$ heads, placing the kink of the positive part
strictly inside the chord. This argument includes a continuation
of length zero.

Follow outcomes at least $z$ until the sum reaches $k$. Each such
choice has positive conditional probability since the mean remains
$z$. From an integer sum we may see a fractional step. Thereafter
every selected outcome is one until we reach $k$. Thus after $j$
selected steps while still below $k$, either $s = j$ or
$s = j - 1 + delta$ with $z <= delta < 1$. In both cases $0 < k - s < n - j$,
so the argument continues. With positive probability we reach
$k$ in $k$ steps or $k + delta$ in $k + 1$ steps. The conditional
mean of the final sum is then at least $k + (n - k)z > k + theta$.
Equality in the indicator bound requires $S_n <= k + theta$
almost surely, a contradiction.

#step[The second branch for $1 < r <= 2$.]
The first branch of @twoheads follows from @reach.
We prove the second by induction, keeping the auxiliary inequality
$ 1 - P_n (1 + v, t) med >= med d_n (v)(1 + v - t)_(+), wide 0 < v <= 1, quad v <= t <= n . $
It holds at $n = 1$ because a single step cannot exceed one.
The function $d_j (v)$ decreases weakly in $v$ by concavity of
$1 -(1 - v\/j)^j$ and decreases in $j$ since $(1 - v\/j)^j$ increases.

Let $n >= 2$ and $a >= n theta\/(n - 1)$, with $a <= 1 + theta$.
Condition on the first probability $p$ and write $b = a - p$.
If $b <= theta$, the convex comparison with $p$ held fixed gives
$ theta PP(S_n >= 1 + theta divides cal(F)_0) <= a - 1 + (1 - p)(1 - b\/(n - 1))^(n - 1) . $
This is $G(p)$ at $s = 0$ for the hinge at one. Since
$p >= a - theta >= a\/n$, the right side is largest at
$p = a - theta$. Substitution gives the second branch as an upper bound.

If $b > theta$, condition also on the outcome $X$ and put
$u = 1 + theta - X$. For $u > 1$ use the auxiliary inequality with
$v = u - 1 <= theta$ and $n - 1$ steps. For $u <= 1$ Markov's inequality
bounds the failure probability from below by $(u - b)_(+)\/u$.
Either way it is at least $d_(n - 1) (theta)(u - b)_(+)$.
Averaging gives a lower bound of $d_(n - 1) (theta)(1 + theta - a)$
on the probability of failure. To attain it, start with a
Bernoulli trial of mean $a - theta$. On a head take a certain
payment of $theta$. On a tail use the first branch with $n - 1$
steps and budget $theta$, which gives probability zero if $n = 2$.

To finish the induction, verify the auxiliary inequality for $n$.
On the second branch use $d_(n - 1) (v) >= d_n (v)$. On the first
branch, for $v <= t <= n v\/(n - 1)$ and $t < 1 + v$, the ratio
$ frac((1 - t\/n)^n, 1 + v - t) $
is nonincreasing, since $1 - t\/n <= 1 + v - t$. Compare with its value
at $t = v$ and use @twoheads. For $t >= 1 + v$ the claim is
immediate.]

#para[Consequences.]
The same value $P_n (r, a)$ bounds the joint event $S_n >= r, med A_n <= a$.
First replace $X_i$ by $X_i ind_({ A_i <= a })$. This predictable
cutoff preserves the event's winning paths and keeps exposure at
most $a$. If a step would leave more than $n - i$ units unspent,
raise its mean $p_i$ to $q = a - A_(i - 1) -(n - i) <= 1$, using the updated
exposure. Do so by replacing its outcome by one with independent
conditional probability $(q - p_i)\/(1 - p_i)$. Make every later step
one. This only increases the sum and ensures final exposure $a$.

For $n >= 2$ and a unit budget, @twoheads gives
$ P_n (2, 1)=(1 - 1\/n)^n, wide P_n (3\/2, 1) = (1 - frac(1, 2(n - 1)))^(n - 1) . $
They converge to $e^(- 1)$ and $e^(- 1\/2)$, respectively. By applying
the result to $1 - X_i$ we also obtain exact lower tails in the
corresponding range. For instance, for integer $0 <= m <= n - 2$
and $n m\/(m + 1) <= a <= n$,
$ sup_(A_n = a med "a.s.") PP(S_n <= m) = EE lr(size: #120%, [ (m + 1 - Bin(n, a\/n))_(+) ]) . $

#para[The conjecture of Derman, Lieberman and Ross.]
For indicators and integer $r$, formula @twoheads at $theta = 1$ is
their solution for two successes. The fractional targets and the
equality range in @reach are new. For more successes they proposed
the following policy @dlrreport[Section~4]. With $n$ flips left,
budget $a$ and $r$ heads still needed, use probability $a\/n$ if
$a <= n(r - 1)\/(n - 1)$ and $a - (r - 1)$ otherwise, where $a <= r$. They
conjectured that it is optimal. As $n -> oo$ this rule tends to
Rosen's strategy from the proof of Theorem~@upper, with ever smaller
steps below the threshold. For $a <= n\/(n - r + 1)$ it is the strategy of the
attainment step above, and is therefore optimal by @reach.

The policy is not optimal in general. For three heads in four flips,
Granger's solution @granger has an optimal first probability that
differs from $a\/4$ when $2 < a < 2.84$, although it is not compared
with the conjecture there. To see the gap directly, take $n = 4$,
$r = 3$ and $a = 5\/2$. The policy starts with probability $5\/8$ and then continues
optimally, since by @twoheads and @reach its continuations have the
values $P_3 (2, 15\/8) = 29\/32$ after a head and
$P_3 (3, 15\/8) = (5\/8)^3$ after a tail. It therefore succeeds with
probability
$ 5 / 8 dot.op 29 / 32 + 3 / 8 dot.op 125 / 512 = 2695 / 4096 < 0.658 . $
Starting with probability $7\/10$ instead gives
$ P_4 (3, 5\/2) >= 7 / 10 P_3 (2, 9\/5) + 3 / 10 P_3 (3, 9\/5) = 7 / 10 dot.op 17 / 20 + 3 / 10 dot.op 27 / 125 = 3299 / 5000 > 0.659 . $

#para[Choosing projects under a budget.]
Consider the adaptive knapsack problem of İlhan, Iravani and
Daskin @ilhan, or its binary version, the $i$-heads problem
of Wang, Gupta and Williams @probing[Section~1.2.3].
Projects have known positive costs and independent rewards in
$[0, 1]$. Choose each at most once, seeing its reward before
choosing the next. Let $a$ be the greatest expected reward of
any affordable list chosen in advance. Even if the choices depend
on earlier rewards, the chance of earning at least $r$ cannot
exceed $U_r (a)$. An unchosen reward retains its mean. On every
run the chosen list is affordable, so the sum of those means is
at most $a$. Apply Theorem~@upper.

This bound is sharp over finite catalogues with that value of $a$.
For $a > 0$, take the finite decision tree from the proof of
Theorem~@upper with budget $a$. Give each node of positive
mean $p$ its own independent project with that reward law and
cost $p$. Skip zero steps. With spending limit $a$ every path
has cost $a$, so every complete path specifies an affordable fixed
list of expected reward $a$. Following the tree adaptively recovers
its success probability. Let the mesh decrease. A given catalogue
can have a smaller optimum.

For example, set the spending limit to one. Offer $n >= 2$ coins
of probability $1\/n$ and one additional coin of probability $j\/n$
for each $1 <= j < n$. Price each coin at its probability. At most
$n$ coins fit in the budget. Write $q = 1 - 1\/n$. The best probabilities
of at least two heads on this same catalogue are
$ underbrace(1 - q^n - q^(n - 1), "fixed list") med -> med 1 - 2\/e tilde.eq 26.42 %, wide underbrace(q^n, "adaptive choices") med -> med 1\/e tilde.eq 36.79 % . $
For a fixed list, pad with zero trials and apply Hoeffding
@hoeffding to the number of tails, whose mean is at least
$n - 1$. The $n$ small coins attain the bound. For adaptive choices,
apply @twoheads and the joint-event argument above.
Use the coins of price $1\/n$ until the first head, then spend any
remaining balance on a single coin of that price.

= Upper bounds on the conditional probabilities
<rare>
== First variation about the Poisson law
<first-variation-about-the-poisson-law>
We return to binary observations and integer $m$. Freedman
#cites(<freedman73>, <freedman74>) studied Poisson approximation for
adapted indicators with small conditional probabilities. Brown's
compensator estimate @brown, as stated in
@barbour[Eq.~(1.1)], gives
$ d_"TV" (cal(L)(S_n), pi(a)) <= EE abs(A_n - a) + EE sum_i p_i^2 <= a rho $
when $A_n = a$ and $p_i <= rho$. Related approximations use time changes
@brownnair. The distance bound leaves open which #emph[signed]
changes from the Poisson law are attainable to first order. To find
them, we optimize the local error over the choice of the next trial.

Fix $a > 0$ and let $cal(L)_rho (a)$ be the $ell^1$ closure of the
laws of $S_n$ in @defR. Randomizing at the outset makes this
set convex. Define $P_t g(k) = EE g(k + N(t))$ for bounded functions on
$NN_0$ and put $D g(k) = g(k + 1) - g(k)$. Then $P_t = exp(t D)$ and
$norm(D)_oo <= 2$ in operator norm. A Bernoulli step acts by $I + p D$.
We use the pairing
$mu g = sum_k mu_k g(k)$ and write $pi(a)$ for the Poisson law.
For a real function $f$, $f_(+)$ denotes its pointwise positive part.

#theorem[For every bounded real $g$ and $0 < rho <= 1$,
$ sup_(mu in cal(L)_rho (a)) mu g = P_a g(0) + rho G_g (a, 0) + E, quad abs(E) <= (inline(1 / 2) + 9 a + 4 a^2)rho^2 norm(g)_oo, $<firstorder>
$ G_g (t, dot.op) = 1 / 2 integral_0^t P_(t - u) lr(size: #120%, [ (- D^2 P_u g)_(+) ]) thin d u . $<G>
With budget $t$ remaining and count $k$, choose a step of size $rho$
if $D^2 P_t g(k) < 0$ and $rho^2$ otherwise. Truncate the step at the
remaining budget. This rule attains the expansion with the stated error.] <pert>

#proof[By positive homogeneity it suffices to take $norm(g)_oo <= 1$.
Write $F(t) = P_t g$, $H(t)=(- D^2 F(t))_(+)\/2$
and $G(t) = G_g (t, dot.op)$. Then
$ F' = D F, quad G' = D G + H, quad norm(H)_oo <= 2, quad norm(G ( t ))_oo <= 2 a, quad norm(G' ( t ))_oo <= 4 a + 2 $
on $[0, a]$, and $H$ is Lipschitz with constant $4$ since
$norm(D^3 F ( t ))_oo <= 8$ and the positive part is a contraction.
All derivatives are in the sup norm. For $p <= t$,
differentiating $(I + v D)F(t - v)$ in $v$ gives $- v D^2 F(t - v)$.
Integration gives the one-step change $- p^2 D^2 F(t)\/2$ with error
at most $8 p^3\/3$ in norm. The corresponding derivative for $G$ is
$- H(t - v) - v D G'(t - v)$, so its change is $- p H(t)$ with error at most
$integral_0^p [4 v + 2 v(4 a + 2)] thin d v = (4 + 4 a)p^2$.

Put $U = F + rho G$ and $q = - D^2 F(t, k)\/2$. The conditional expected
change in $U(a - A_i, S_i)$ from state $(t, k)$ is
$ p^2 q - rho p q_(+) + r, wide abs(r) <= (7 + 4 a)rho^2 p . $
The main term is nonpositive. Summing and using $sum p_i = a$ and
$U(0) = g$ proves the upper bound. Under the proposed rule the main
term vanishes when $q > 0$ and $p = rho$. For $q <= 0$ the loss is at
most $2 rho^2 p$. A truncated step with positive $q$ can occur
only once and costs at most $2 p(rho - p) <= rho^2\/2$. The strategy
takes at most $ceil.l a\/rho^2 ceil.r$ trials. Adding the errors proves
@firstorder.]

#para[Geometry of the attainable laws.]
For measurable $w :[0, a]times NN_0 ->[0, 1]$ define a signed measure
by
$ nu_w g = - 1 / 2 integral_0^a sum_(k >= 0) pi_k (a - u)w(u, k)D^2 P_u g(k) thin d u . $
Expanding the second difference as a signed sum of three shifted
Poisson laws gives an $ell^1$ sequence of norm at most $2 a$.
Let $K_a$ be the $ell^1$ closure of all such measures.

#corollary[In the Hausdorff distance induced by $ell^1$,
$ d_H lr(size: #120%, ( cal(L)_rho (a), med pi(a) + rho K_a )) <= (inline(1 / 2) + 9 a + 4 a^2)rho^2 . $] <geometry>

#proof[Both sets are closed, bounded and convex. Maximizing pointwise over
$w$ gives $sup_(nu in K_a) nu g = G_g (a, 0)$. For such sets, the
Hausdorff distance is the supremum over the dual unit ball of the
absolute difference between their support functions. This follows
by separating a point from a convex set enlarged by an open ball.
Apply Theorem~@pert and $(ell^1)^(*) = ell^oo$.]

For deterministic schedules, the first-order directions lie on a
single line. The classical Poisson--Charlier correction
@charlier gives, uniformly over these schedules,
$ EE g(S_n) = P_a g(0) - 1 / 2 lr(( sum_i p_i^2 )) D^2 P_a g(0) + O_a (rho^2 norm(g)_oo). $<det>
To verify the error bound, expand $product_i (I + p_i D)$ about $product_i P_(p_i)$.
A single replacement contributes $- p_i^2 D^2 P_a\/2 + O(p_i^3)$
in operator norm. Terms with two or more replacements cost
$O_a ((sum_i p_i^2)^2)$ since $norm(I + p_i D - P_(p_i))_oo <= 2 p_i^2$.
To realize any limiting coefficient $sum_i p_i^2\/rho$ in $[0, a]$,
spend the desired portion of the budget in steps of size $rho$
and the rest in steps of size $rho^2$, truncating the last step
of each portion. An adaptive strategy can choose the step size
according to the sign of the curvature at each state.

== Sensitivity of the exposure threshold
<sensitivity-of-the-exposure-threshold>
Set $F_m (a) = sum_(j = 0)^m pi_j (a)$ and let $a_0$ solve
$F_m (a_0) = alpha$. Define $a_rho = inf { a : R_rho (m, a) <= alpha }$.
Monotonicity in $a$ follows by shortening a schedule at the smaller
budget. Coupling an extra step of size $h <= rho$ gives
$R_rho (m, a + h)>=(1 - h)R_rho (m, a)$, hence continuity.
For large $a$, the bound $R_rho <= R_1$ ensures that the threshold
is finite.

#corollary[For fixed $m$ and $0 < alpha < 1$,
$ R_rho (m, a) & = F_m (a) + rho pi_m (a)D_m (a) + O_a (rho^2), \
a_rho & = a_0 + rho D_m (a_0) + O_(m, alpha) (rho^2), wide D_m (a) = 1 / 2 integral_0^1 frac(EE[(B_(m, t) - a t)_(+)], t) thin d t, $<slope>
where $B_(m, t) tilde.op Bin(m, t)$. In particular $D_0 = 0$ and
$D_1 (a) = 1\/(4 a)$ for $a >= 1$. For every $m >= 1$ this correction
is strictly positive. For deterministic schedules and $a > m$ the
supremum has zero first-order correction.] <sensitivity>

#proof[With $g(k) = ind_({ k <= m })$ and $j = m - k$,
$- D^2 P_u g(k) = pi_(j - 1) (u) - pi_j (u)$.
For $u > 0$, the rule in Theorem~@pert therefore chooses the
larger step before truncation precisely when $j > u$.
For $0 <= j <= m$, use
$pi_(m - j) (a - u)pi_j (u) = pi_m (a)PP(B_(m, u\/a) = j)$
and substitute $t = u\/a$ to obtain the first line.
The remainder in @firstorder is locally uniform in $a$.
Since $F'_m = - pi_m < 0$ at $a_0$, monotonicity and continuity give
$a_rho -> a_0$ and $R_rho (m, a_rho) = alpha$. It follows that
$a_rho - a_0 = O(rho)$. The positive-part formula implies
$abs(D_m (a) - D_m (b)) <= abs(a - b)\/2$, so Taylor expansion about $a_0$
yields @slope.
The term $B_(m, t) = m$ for small $t > 0$ proves positivity.
For deterministic schedules, use @det and
$D^2 P_a g(0) = pi_m (a)(1 - m\/a) > 0$, and allow arbitrarily fine steps.]

For one event and $alpha = 1\/2$, the intercept and slope at a
zero cap are approximately $1.678347$ and $0.148956$, respectively.
The unrestricted threshold at $rho = 1$ is about $2.008763$.
At $m = 1, a = 2$, the slope of the #emph[probability] with respect to the
cap is $pi_1 (2)D_1 (2) = e^(- 2)\/4$.

#figure(
  table(
    columns: 7,
    align: (left, right, right, right, right, right, right),
    table.hline(stroke: 0.8pt),
    [Events $m$], [0], [1], [2], [5], [10], [100],
    table.hline(stroke: 0.5pt),
    [$D_m (a_0)$], [0], [0.1490], [0.2569], [0.4924], [0.7707], [2.8928],
    table.hline(stroke: 0.8pt),
  ),
  caption: [Right derivatives of the exposure limits at $rho = 0$
    for $alpha = 1\/2$. Here $a_0$ is the Poisson median threshold
    in Table~@tab:limits.],
) <tab:slopes>

== Exact optimization at cutoff one
<capone>
After the first success the relevant event is that all remaining
trials fail. Its sharp probability depends only on the remaining
exposure. This reduces the control problem to the schedule before
the first success.

For $0 < rho <= 1$ put
$ F_p (w) = e^p lr(size: #120%, [ (1 - p)w + p ]), wide w_0 = 1, quad w_(k + 1) = F_rho (w_k). $
For $s = k rho + p$ with $k in NN_0$ and $0 <= p < rho$, define
$f_rho (s) = F_p (w_k) - s$. This is continuous at the multiples of $rho$.

#proposition[For binary trials of total exposure $a >= 0$,
$ R_rho (1, a) = e^(- a) [a + max_(0 <= s <= a) f_rho ( s )] . $<oneformula>
For a maximizing $s = k rho + p$, the following rule approaches the
supremum. While the count is zero, spend $a - s$ in many equal small
steps, then take one step of size $p$ and $k$ steps of size $rho$.
As soon as a head occurs, spend the entire remaining budget in
many equal small steps.] <onecap>

#proof[With $t$ left to spend, the chance of no further heads is at most
$e^(- t)$. This follows by induction from $(1 - p)e^(-(t - p)) <= e^(- t)$.
Spending $t$ in $L$ equal steps attains the limit as $L -> oo$.

For $0 <= t <= n rho$, let $M_n (t)$ be the maximum of
$F_(p_1) compose dots.c compose F_(p_n) (1)$ over lists in $[0, rho]^n$
summing to $t$, with $M_0 (0) = 1$. These maxima exist by compactness
and depend continuously on $t$, since changing the sum by $delta$
requires a change of only $abs(delta)$ in the $ell^1$ norm of the list.
With no heads so far and $n$ trials left, the conditional probability of
winning is at most $e^(- t) M_n (t)$. Indeed, given the past, a step
of size $p$ leaves budget $t - p$ on either outcome. By induction the
conditional probability is at most
$ e^(-(t - p)) lr(size: #120%, [ (1 - p)M_(n - 1) (t - p) + p ]) <= e^(- t) M_n (t). $
This comparison allows arbitrary information in the filtration.

Conversely, follow any given list until the first head and then
split the balance into $L$ equal steps. Taking $L >= a\/rho$ respects
the cap, and the same induction now gives the composition in the
limit after multiplication by $e^a$. We may even use a list of total
size $s <= a$ if we prepend $J$ steps of size $b\/J$, with $b = a - s$.
For fixed $J$ take the limit in $L$ first. Since
$F_(b\/J)^(compose J) (w)-> w + b$ by the geometric sum for this affine map,
letting $J$ grow gives
$ e^a R_rho (1, a) - a = sup {F_(p_1) compose dots.c compose F_(p_n) ( 1 ) - sum_i p_i : n >= 0 , med 0 <= p_i <= rho , med sum_i p_i <= a} . $
All approximating strategies can be padded to finite deterministic lengths.

Fix $n$ and maximize the expression on the right. We may sort the
positive steps in increasing order and discard zeros. Indeed, writing
$h(p) = 1 + (1 - e^(- p))\/p$ for $p > 0$, we have
$ F_p (F_q (v)) - F_q (F_p (v)) = p q thin e^(p + q) lr(size: #120%, [ h(p) - h(q) ]) . $
The function $h$ decreases strictly and each $F_p$ is nondecreasing.

Suppose the first two positive steps satisfy $0 < p <= q < rho$.
Let $v$ be the value of the suffix and $w = F_q (v)$. We can reduce $p$
alone, so at a maximum
$ 0 <= frac(d, d p) lr(size: #120%, [ F_p (w) - p ]) = p e^p lr(size: #120%, [ h(p) - w ]) . $
In particular $w < 2$. Now hold $c = p + q$ fixed and write
$D(z) = F_z (F_(c - z) (v))$. Differentiation and substitution of
$w = e^q [(1 - q)v + q]$ give
$ (1 - q)e^(- p) D'(p)=(q - p)(w - 2)+(1 - p)(1 + q - e^q) < 0 . $
Moving a small amount from $p$ to $q$ therefore increases the
objective, a contradiction. Only the first step can be strictly
between zero and the cap. This proves @oneformula.]

#para[Finding the maximum.]
For $0 < p < rho$, $f'_rho (k rho + p) = p e^p [h(p) - w_k]$.
The $w_k$ increase until they exceed two, since $F_rho (2) > 2$
and $F_rho$ has slope in $\[0, 1\)$. Let $k$ be the first index
with $w_k >= h(rho)$. Then
$w_(k + 1) >= F_rho (h(rho)) = 1 + (e^rho - 1)\/rho > 2$.
Thus $f_rho$ increases up to $s_(*) = k rho + p_(*)$ and decreases afterwards.
Take $p_(*) = 0$ if $w_k >= 2$ and otherwise solve $h(p_(*)) = w_k$ in $\(0, rho\]$.
The maximizing $s$ is $min(a, s_(*))$.

At $rho = 0.01$ we have $w_99 < h(rho) < 2 < w_100$, so $s_(*) = 1$.
For $a >= 1$ this gives $R_0.01 (1, a) = e^(- a) (a - 1 + w_100)$.
At $a = 2$ the answer is $0.4063464560 dots$.
At $rho = 1$ the same calculation has $w_1 = e$ and recovers
$e^(- 1) + e^(- 2)$ at $a = 2$.

With a 1% cap and one observed event, the upper exposure limits are
$1.6798447456 dots$ at 50% coverage and $4.7443948774 dots$ at 95%.
To see that this inversion gives a valid rule, take the thresholds
$a_rho$ of Corollary~@sensitivity at each integer cutoff.
They are nondecreasing in the count by inclusion of the events.
Continuity and monotonicity in the budget give coverage by the
argument of Corollary~@minimal. A smaller value at any one
count fails for some budget strictly between that value and the
threshold, by the definition of the infimum.

== Large budgets at a fixed cap
<large>
Each trial contributes conditional variance $1 - p_i$ per unit of
budget. Varying the step size therefore controls the volatility.
It also changes the number of trials, so we prove the limit directly
in the discrete model.

#theorem[Suppose $a -> oo$, $(m - a)\/sqrt(a) -> y$, and $0 < rho < 1$ is fixed.
Put $s = sqrt(1 - rho)$. Then
$ R_rho (m, a) med -> med L_s (y) = cases(
  2 Phi(y)\/(1 + s)\, quad & y <= 0\,,
  1 - 2 s Phi(- y\/s)\/(1 + s)\, quad & y > 0 .,
) $<GN>
For $rho = 1$ the same conclusion holds with $L_0 (y) = 1$ on $y >= 0$.] <diffusion>

The function in @GN is the one-sided $G$-normal capacity
with volatility range $[s, 1]$ @pyy[Eq.~(4.6)],
@peng[Corollary~1]. McNamara @mcnamara studied the
analogous rule of switching between two diffusion coefficients
according to the sign of the state. In our discrete model the budget
spent plays the role of time. We take the supremum of the distribution
functions pointwise, so a maximizing strategy may depend on the
threshold. At the mean, the limiting maximal probability is
$1\/(1 + sqrt(1 - rho))$. At $rho = 1$ we recover the critical branching
result.

#proof[For $s > 0$ put $U(t, x) = L_s (x\/sqrt(t))$. Direct differentiation gives
$ U_t = inline(1 / 2) max_(s^2 <= v <= 1) v U_(x x) . $
Indeed, put $sigma = 1$ for $x <= 0$ and $sigma = s$ otherwise.
With $z = x\/(sigma sqrt(t))$ and $C = 2\/(1 + s)$,
$ U_x = C t^(- 1\/2) phi.alt(z), quad U_(x x) = - C z phi.alt(z)\/(sigma t), quad U_t = - C sigma z phi.alt(z)\/(2 t). $
The two pieces agree through the second spatial derivative at zero.
For $t >= epsilon > 0$, differentiating on either side bounds
$U_(x x x), U_(t x), U_(t t)$ by constants depending only on $s, epsilon$,
since every polynomial times $phi.alt$ is bounded.
Splitting at zero gives global Lipschitz bounds for $U_(x x)$ in space
and for $U_t$ in both variables.

Just before step $i$ let $t = 1 - A_(i - 1)\/a + epsilon$ be the remaining
normalized time and $x = (m - a + A_(i - 1) - S_(i - 1))\/sqrt(a) + h$ the position,
with fixed shift $h$.
A step of size $p$ changes time by $- p\/a$. The centered displacement
$(p - X)\/sqrt(a)$ has variance $p(1 - p)\/a$ and third absolute moment
at most $p\/a^(3\/2)$. Expand first in space at the original time,
then in time at the new position. The conditional expected change is
$ p / a [- U_t + frac(1 - p, 2) U_(x x)] + O_(s, epsilon) (p\/a^(3\/2)). $
The remainder from the time expansion is bounded by a constant times
$(p\/a)^2 + (p\/a)abs(p - X)\/sqrt(a)$. Here $abs(p - X) <= 1$ and $p^2 <= p$.
The bracket is nonpositive.

For the lower bound, take $p = min(rho, a^(- 1\/2))$ on $x <= 0$ and
$p = rho$ on $x > 0$, truncating at the remaining budget. Since
$U_(x x) >= 0$ on $x <= 0$ and $U_(x x) <= 0$ on $x > 0$, the total loss
from the bracket is $O_(s, epsilon) (a^(- 1\/2))$, including at most one
shortened final step. The strategy takes at most
$ceil.l a\/min(rho, a^(- 1\/2))ceil.r$ steps. Summing the estimates
shows that the supremum of the smoothed terminal expectation
converges to $U(1 + epsilon, y + h)$.

For $w = (m - S_n)\/sqrt(a)$ and $delta > 0$,
$ U(epsilon, w - delta) - L_s (- delta\/sqrt(epsilon)) <= ind_({ w >= 0 }) <= U(epsilon, w + delta) + 1 - L_s (delta\/sqrt(epsilon)). $
Apply the estimates for the two shifts and let $epsilon arrow.b 0$
followed by $delta arrow.b 0$. At $rho = 1$, use Theorem~@branch and
the uniform expansion in Proposition~@asym, with monotonicity at $y = 0$.]

#para[Undercoverage at a fixed cap.]
​<capmiss>
Fix $0 < rho < 1$ and let $a -> oo$ with $a\/n -> 0$. For deterministic
$A_n = a$ and $p_i <= rho$,
$ limsup PP { n q_n (S_n) < a } <= frac(1, 1 + sqrt(1 - rho)) . $
Indeed, let $m$ be the largest count with $n q_n (m) < a$. This is the
largest integer with $PP(Bin(n, a\/n) <= m) < 1\/2$. The binomial central
limit theorem gives $(m - a)\/sqrt(a) -> 0$ since $a(1 - a\/n)tilde.op a$.
Apply Theorem~@diffusion to $R_rho (m, a)$. The right side
is attainable in the limit along a sequence. Take $a = m + 1$ and
approximate $R_rho (m, a)$ within $1\/m$. Pad with zeros so that
$n q_n (m) < a$ and $a\/n <= 1\/m$, using the binomial limit in the
proof of Corollary~@failure.

If exposure stays bounded while $n -> oo$, the miss probability
also stays away from one. Otherwise, along a subsequence with
miss probability tending to one we could take $a -> a_(*) < oo$.
The offending counts are bounded by Markov's inequality for
$Bin(n, a\/n)$, so we could fix the largest such count $m$ along
a further subsequence. The Poisson limit gives $F_m (a_(*)) <= 1\/2$,
hence $a_(*) > m$. The unrestricted bound $H_m (a - m)$ then converges
to a value strictly below one.

#para[Sensitivity as the cap tends to zero.]
For $0 < alpha <= 1\/2$, set $z = Phi^(- 1) (1 - alpha)$.
Theorem~@diffusion and monotonicity give
$ lim_(m -> oo) frac(a_rho - m, sqrt(m)) = Phi^(- 1) #h(-0.167em) (1 - frac(alpha(1 + sqrt(1 - rho)), 2)) . $
The right derivative of this limit at zero is $alpha\/(4 phi.alt(z))$.
We obtain the same slope by first expanding at fixed count.

#proposition[For $a_0$ as in Corollary~@sensitivity and $0 < alpha <= 1\/2$,
$ lim_(m -> oo) D_m (a_0)\/sqrt(m) = Phi(- z)\/(4 phi.alt(z)). $] <capslope>

#proof[The Poisson central limit theorem and monotonicity give
$(a_0 - m)\/sqrt(m) -> z$. Apply the binomial central limit theorem
at each $0 < t < 1$ in @slope. Bounded second moments give
uniform integrability for each such parameter. The scaled integrand
is bounded by a constant times $1 + t^(- 1\/2)$ since
$EE abs(B_(m, t) - m t) <= sqrt(m t(1 - t))$. With a standard normal $Z$,
the limit is
$ 1 / 2 integral_0^1 EE[(Z sqrt((1 - t)\/t) - z)_(+)] thin d t = 1 / 2 integral_0^oo v arctan(v\/z)phi.alt(v) thin d v . $
For $z > 0$ the equality follows by integrating first up to
$t = v^2\/(z^2 + v^2)$ for $Z = v > 0$. Integration by parts yields
$inline(1 / 2) integral_0^oo phi.alt(v)z\/(z^2 + v^2) thin d v$.
Insert $z\/(z^2 + v^2) = integral_0^oo e^(- z u) cos(v u) thin d u$ and use
the Gaussian Fourier transform. The result is
$inline(1 / 4) integral_0^oo e^(- z u - u^2\/2) thin d u = Phi(- z)\/(4 phi.alt(z))$.
Continuity gives $z = 0$.]

= Evaluation and open problems
<numerics>
To check the first-order expansion independently, restrict the budget
and stakes to a grid of spacing $1\/L$. With $j$ events still allowed
and $r$ budget units left, the optimal grid probability satisfies
$ Q_j (r) = max_(1 <= h <= min(r, floor.l L rho floor.r)) [( 1 - h \/ L ) Q_j ( r - h ) + ( h \/ L ) Q_(j - 1) ( r - h )], $
where $Q_(- 1) = 0$ and $Q_j (0) = 1$ for $j >= 0$.
Table~@tab:grid uses $L = 4\/rho^2$. Each grid value bounds the corresponding
unrestricted supremum from below. For $(m, a) = (1, 2)$,
Proposition~@onecap gives the exact scaled excesses $.040395$,
$.036864$, $.035294$ and $.034551$ at the four caps. They decrease to
the same limit, and their distance from the first row of the table is
the loss from restricting the stakes to the grid.

#figure(
  table(
    columns: 6,
    align: (center, right, right, right, right, right),
    table.hline(stroke: 0.8pt),
    [$(m, a)$], [$1\/4$], [$1\/8$], [$1\/16$], [$1\/32$], [Predicted limit],
    table.hline(stroke: 0.5pt),
    [$(1, 2)$], [.029554], [.031522], [.032639], [.033227], [.033834],
    [$(2, 3)$], [.048561], [.048876], [.049266], [.049511], [.049787],
    table.hline(stroke: 0.8pt),
  ),
  caption: [Scaled excess $[Q_m (L a) - F_m (a)]\/rho$ as the cap $rho$
    decreases. The last column gives the predicted limit $pi_m (a) D_m (a)$.],
) <tab:grid>

For the irregular boundary $b = (1.5, 2, 4.5, 5.25)$, the optimal
crossing probabilities on grids of spacing $1\/L$ are
$0.535566, 0.545312, 0.547666$ at $L = 16, 64, 256$, respectively.
The unrestricted probability is $0.548444$ by @rec.

#para[Evaluating the sensitivity.]
For large $m$, the alternating terms in a binomial expansion can
cancel and cost precision. We can instead evaluate a sum of
nonnegative terms. Write
$2 D_m (a) = sum_(j = 1)^m I_j$ by conditioning on $B_(m, t) = j$
in @slope. For $j >= a$ beta integration gives $I_j = 1 - a\/(m + 1)$.
For $j < a$ put $v = j\/a$ and $K tilde.op Bin(m, v)$. Then
$ I_j = binom(m, j) j v^j integral_0^1 s^(j - 1) (1 - s)(1 - v s)^(m - j) thin d s = EE frac((K - j + 1)_(+), K + 1) . $
The first identity uses $t = v s$, and the second follows by expanding
$1 - v s = (1 - v) + v(1 - s)$ before beta integration.

#para[Fractional cutoffs.]
At $a = 1$, @fraction gives, for $0 < m < 1$,
$ B(m + 1, 2) = e^(1 - 1\/m) + frac(e^(- 1), 1 - m) lr(size: #120%, ( 1 - e^(-(1 - m)^2\/m) )) . $
For $1 < m <= 2$, @upline and @common give $U_m (1) = e^(1 - m)$.
At noninteger cutoffs the corresponding binary events are a zero
count on the left and at least two on the right, each with sharp
probability $e^(- 1)$ by @critical and @upperdef.

#para[Scope.]
With unrestricted probabilities and positive reduced thresholds,
Theorem~@main gives a loss of order $1\/n$ at a fixed horizon.
The leading constant in this loss remains open. For an intermediate
cap $0 < rho < 1$ and a fixed budget, we have an exact formula at
cutoffs zero and one. The general case $m >= 2$ remains open.
Theorems~@pert and~@diffusion take different limits. Agreement
of the resulting slopes does not establish a uniform error bound
in both parameters.

#heading(numbering: none)[References]

#[
#set text(size: 10pt)
#bibitem[N. Alon, O. Gurel-Gurevich and E. Lubetzky (2010).
  #link("https://doi.org/10.1214/09-AAP656")[Choice-memory tradeoff in allocations].
  #emph[Ann. Appl. Probab.] 20, 1470--1511. See arXiv:0901.4056v4.] <alon>
#bibitem[J.-D. Bancal and P. Sekatski (2022).
  #link("https://arxiv.org/abs/2212.12558")[Simple Buehler-optimal confidence intervals on the average success
  probability of independent Bernoulli trials]. arXiv:2212.12558.] <bancal>
#bibitem[A. D. Barbour and T. C. Brown (1992).
  #link("https://doi.org/10.1214/aop/1176989704")[The Stein--Chen method, point processes and compensators].
  #emph[Ann. Probab.] 20, 1504--1527.] <barbour>
#bibitem[V. Bentkus (2004).
  #link("https://doi.org/10.1214/009117904000000360")[On Hoeffding's inequalities].
  #emph[Ann. Probab.] 32, 1650--1673.] <bentkus>
#bibitem[bobuhito (2012).
  #link("https://mathoverflow.net/questions/107390/flipping-coins-on-a-budget#comment278694_107390")[Comment on #emph[Flipping coins on a budget]].
  MathOverflow, September 26.] <bobuhito>
#bibitem[T. C. Brown (1983).
  #link("https://doi.org/10.1214/aop/1176993517")[Some Poisson approximations using compensators].
  #emph[Ann. Probab.] 11, 726--744.] <brown>
#bibitem[T. C. Brown and M. G. Nair (1988).
  #link("https://doi.org/10.1016/0304-4149(88)90040-3")[Poisson approximations for time-changed point processes].
  #emph[Stochastic Process. Appl.] 29, 247--256.] <brownnair>
#bibitem[T. Chow (2012).
  #link("https://mathoverflow.net/questions/107390/flipping-coins-on-a-budget")[Flipping coins on a budget].
  MathOverflow question 107390, September 17.] <chow>
#bibitem[B. Chugg and A. Ramdas (2025).
  #link("https://arxiv.org/abs/2512.21300")[Closed-form empirical Bernstein confidence sequences for scalars and
  matrices]. arXiv:2512.21300.] <chugg>
#bibitem[P. C. Consul and G. C. Jain (1973).
  #link("https://doi.org/10.1080/00401706.1973.10489112")[A generalization of the Poisson distribution].
  #emph[Technometrics] 15, 791--799.] <consul>
#bibitem[M. Denuit (1997). #link("https://doi.org/10.2143/AST.27.2.542049")[A new distribution of Poisson-type
  for the number of claims]. #emph[ASTIN Bulletin] 27, 229--242.] <denuit>
#bibitem[C. Derman, G. J. Lieberman and S. M. Ross (1973).
  #link("https://apps.dtic.mil/sti/pdfs/AD0767710.pdf")[Optimal allocations in the construction of $k$-out-of-$n$ reliability systems].
  Report ORC 73-17, Operations Research Center, University of California, Berkeley. DTIC AD-767 710.] <dlrreport>
#bibitem[C. Derman, G. J. Lieberman and S. M. Ross (1974).
  #link("https://doi.org/10.1287/mnsc.21.3.241")[Optimal allocations in the construction of $k$-out-of-$n$ reliability systems].
  #emph[Management Sci.] 21, 241--250.] <dlr>
#bibitem[L. E. Dubins and L. J. Savage (1965).
  #link("https://books.google.com/books/about/How_to_Gamble_If_You_Must.html?id=yUOdzgEACAAJ")[#emph[How to Gamble If You Must]]. McGraw--Hill, New York.] <dubins>
#bibitem[D. Dzindzalieta (2013).
  #link("https://arxiv.org/abs/1305.6735")[Random walks maximizing the probability to visit an interval].
  arXiv:1305.6735.] <dzind>
#bibitem[X. Fan (2019).
  #link("https://doi.org/10.1016/j.jmaa.2018.09.049")[Exact rates of convergence in some martingale central limit theorems].
  #emph[J. Math. Anal. Appl.] 469, 1028--1044.] <fan>
#bibitem[H. Finner, P. Kern and M. Scheer (2015).
  #link("https://doi.org/10.1016/j.insmatheco.2015.03.012")[On some compound distributions with Borel summands].
  #emph[Insurance Math. Econom.] 62, 234--244.] <finner>
#bibitem[D. Freedman (1973).
  #link("https://doi.org/10.1214/aop/1176996800")[Another note on the Borel--Cantelli lemma and the strong law, with
  the Poisson approximation as a by-product]. #emph[Ann. Probab.] 1, 910--925.] <freedman73>
#bibitem[D. Freedman (1974).
  #link("https://doi.org/10.1214/aop/1176996707")[The Poisson approximation for dependent events].
  #emph[Ann. Probab.] 2, 256--269.] <freedman74>
#bibitem[Granger (2012).
  #link("https://mathoverflow.net/a/108127")[Answer to #emph[Flipping coins on a budget]].
  MathOverflow answer 108127, September 26.] <granger>
#bibitem[W. Hoeffding (1956).
  #link("https://doi.org/10.1214/aoms/1177728178")[On the distribution of the number of successes in independent trials].
  #emph[Ann. Math. Statist.] 27, 713--721.] <hoeffding>
#bibitem[S. R. Howard, A. Ramdas, J. McAuliffe and J. Sekhon (2020).
  #link("https://doi.org/10.1214/18-PS321")[Time-uniform Chernoff bounds via nonnegative supermartingales].
  #emph[Probab. Surv.] 17, 257--317.] <howard>
#bibitem[S. R. Howard, A. Ramdas, J. McAuliffe and J. Sekhon (2021).
  #link("https://doi.org/10.1214/20-AOS1991")[Time-uniform, nonparametric, nonasymptotic confidence sequences].
  #emph[Ann. Statist.] 49, 1055--1080.] <howardcs>
#bibitem[T. İlhan, S. M. R. Iravani and M. S. Daskin (2011).
  #link("https://doi.org/10.1287/opre.1100.0857")[The adaptive knapsack problem with stochastic rewards].
  #emph[Oper. Res.] 59, 242--248.] <ilhan>
#bibitem[G. C. Jain and P. C. Consul (1971).
  #link("https://doi.org/10.1137/0121056")[A generalized negative binomial distribution].
  #emph[SIAM J. Appl. Math.] 21, 501--513.] <jain>
#bibitem[G. Kato (2019). #link("https://arxiv.org/abs/1905.06003")[A tight bound of tail probabilities for
  a discrete-time martingale with uniformly bounded jumps]. arXiv:1905.06003.] <kato19>
#bibitem[G. Kato (2020). #link("https://arxiv.org/abs/2002.04357")[Concentration inequality using unconfirmed
  knowledge]. arXiv:2002.04357.] <kato>
#bibitem[A. K. Kuchibhotla (2024). #link("https://arxiv.org/abs/2412.20542")[On the missing factor in some
  concentration inequalities for martingales]. arXiv:2412.20542.] <kuch>
#bibitem[W. Kuszmaul and Q. Qi (2021).
  #link("https://arxiv.org/abs/2102.05077")[The multiplicative version of Azuma's inequality, with an application
  to contention analysis]. arXiv:2102.05077.] <kuszmaul>
#bibitem[C. Lefèvre and P. Picard (1996).
  #link("https://doi.org/10.1007/978-1-4612-0749-8_11")[On the first-crossing of a Poisson process in a lower boundary].
  In #emph[Athens Conference on Applied Probability and Time Series
  Analysis], Vol.~I, 159--175. Springer.] <lefevre>
#bibitem[E. Lenglart (1977).
  #link("https://www.numdam.org/article/AIHPB_1977__13_2_171_0.pdf")[Relation de domination entre deux processus].
  #emph[Ann. Inst. H. Poincaré Sect. B] 13, 171--179.] <lenglart>
#bibitem[V. Mannalath, V. Zapatero, K. Tamaki and M. Curty (2026).
  #link("https://arxiv.org/abs/2607.17690")[Quantum key distribution beyond stationary channels].
  arXiv:2607.17690.] <mannalath>
#bibitem[L. Mattner and C. Tasto (2015). #link("https://arxiv.org/abs/1403.0229")[Confidence intervals for
  average success probabilities]. #emph[Probab. Math. Statist.] 35, 301--312.] <mattner>
#bibitem[J. M. McNamara (1984).
  #link("https://doi.org/10.1137/0322007")[Control of a diffusion by switching between two drift-diffusion
  coefficient pairs]. #emph[SIAM J. Control Optim.] 22, 87--94.] <mcnamara>
#bibitem[A. Moscovich and B. Nadler (2017).
  #link("https://doi.org/10.1016/j.spl.2016.11.027")[Fast calculation of boundary crossing probabilities for Poisson processes].
  #emph[Statist. Probab. Lett.] 123, 177--182.] <moscovich>
#bibitem[A. Osękowski (2010).
  #link("https://alea.impa.br/articles/v7/07-13.pdf")[Sharp inequalities for sums of nonnegative random variables and for
  a martingale conditional square function].
  #emph[ALEA Lat. Am. J. Probab. Math. Stat.] 7, 243--256.] <ose>
#bibitem[R. Pemantle (1996). #link("https://doi.org/10.1016/0167-7152(95)00137-9")[Maximum variation of total risk].
  #emph[Statist. Probab. Lett.] 28, 285--289.] <pemantle>
#bibitem[S. Peng, S. Yang and J. Yao (2023).
  #link("https://doi.org/10.1093/jjfinec/nbaa022")[Improving Value-at-Risk prediction under model uncertainty].
  #emph[J. Financ. Econom.] 21, 228--259. Equation numbers follow arXiv:1805.03890v4.] <pyy>
#bibitem[S. Peng and Q. Zhou (2020). #link("https://doi.org/10.1016/j.spl.2019.108623")[A hypothesis-testing perspective
  on the $G$-normal distribution theory]. #emph[Statist. Probab. Lett.]
  156, 108623. See also arXiv:1909.03530.] <peng>
#bibitem[P. Picard and C. Lefèvre (1996).
  #link("https://doi.org/10.2307/1428184")[First crossing of basic counting processes with lower non-linear boundaries.
  A unified approach through pseudopolynomials (I)].
  #emph[Adv. Appl. Probab.] 28, 853--876.] <picard>
#bibitem[I. Pinelis (2016).
  #link("https://doi.org/10.1214/16-EJP4474")[Optimal binomial, Poisson, and normal left-tail domination for sums of
  nonnegative random variables]. #emph[Electron. J. Probab.] 21, 1--19.
  doi:10.1214/16-EJP4474.] <pinelis>
#bibitem[RaphaelB4 (2018).
  #link("https://mathoverflow.net/a/302162")[Answer to #emph[Flipping coins on a budget]].
  MathOverflow answer 302162, June 6.] <raphael>
#bibitem[J. Rosen (2012).
  #link("https://mathoverflow.net/a/107435")[Answer to #emph[Flipping coins on a budget]].
  MathOverflow answer 107435, September 18.] <rosen>
#bibitem[D. Siegmund and Y.-S. Yuh (1982).
  #link("https://doi.org/10.1007/BF00531747")[Brownian approximations to first passage probabilities].
  #emph[Z. Wahrscheinlichkeitstheorie verw. Gebiete] 59, 239--248.] <siegmund>
#bibitem[N. N. Taleb (2026). #link("https://arxiv.org/abs/2612.03869v1")[Maximum ignorance probability and rare
  events]. arXiv:2612.03869v1.] <taleb>
#bibitem[W. Wang, A. Gupta and J. K. Williams (2022).
  #link("https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ITCS.2022.120")[Probing to minimize].
  In #emph[ITCS 2022], LIPIcs 215, 120:1--120:23.] <probing>
#bibitem[V. Zacharovas and H.-K. Hwang (2010).
  #link("https://doi.org/10.1007/s10986-010-9073-5")[A Charlier--Parseval approach to Poisson approximation and its applications].
  #emph[Lith. Math. J.] 50, 88--119.] <charlier>
]
