# Proof and prior-art review

**Reviewed 18 December 2026** · *Counting events when the odds depend on the past* · Working manuscript by Jose Storopoli

The technical subtitle is *Sharp tail bounds for adapted bounded sums and their compensators*. The illustrated text occupies the first seven pages. Appendices A–J contain the formal results, proofs and numerical checks. The revision retained the original theorem and equation numbers and added Proposition 18 and Theorem 19.

## Assessment

**The strongest case for a research contribution is the pair of exact extremal inequalities in Theorems 8 and 11.** I found an earlier exponential bound for both events, a sharp solution for one range of the total-risk problem, and an earlier proposal for the upper-tail strategy. I did not locate a proof of the two sharp formulas for all adapted observations in $[0,1]$ and real cutoffs. Theorem 1 and Theorem 13 with Corollary 14 are further plausible contributions.

This is a research assessment. Neither the search nor the tests establish priority. The most useful outside review would be by a specialist in sharp martingale inequalities, particularly someone familiar with predictable projections and conditional square functions.

### The question that matters for priority

An experiment produces observations $0\le X_i\le1$ revealed at time $i$. Write $S_n=\sum_i X_i$ and $A_n=\sum_i E[X_i\mid\mathcal F_{i-1}]$. Each next law may depend on the complete past. Which law and horizon maximize either joint tail, or the corresponding tail with $A_n=a$ on every path?

For a nonnegative integer $m<a$, the answer is

$$
\sup P(S_n\le m,A_n\ge a)
=\sum_{j=0}^m \frac{a-m}{a-m+j}P\{\operatorname{Pois}(a-m+j)=j\}.
$$

The supremum covers finite deterministic horizons of arbitrary size. At a *prescribed* horizon the value is generally smaller. For $m=1,a=2$ the formula gives $0.5032147\ldots$, between the Poisson tail $0.4060058\ldots$ and Freedman's $0.7357589\ldots$. The distinction is the optimization over adaptive processes. The individual probabilities on the right are classical.

## Results and their closest precedents

### 1. Sharp comparison with the compensator

- [Freedman (1973), p. 911, Theorem (4)(a) and (b)](https://doi.org/10.1214/aop/1176996800) addresses the very same two events for observations in $[0,1]$ at a stopping time. The [text on page 911](https://scispace.com/pdf/another-note-on-the-borel-cantelli-lemma-and-the-strong-law-45bghp9hum.pdf#page=2) gives $(a/m)^m e^{m-a}$ in our notation. Theorems 8 and 11 give strictly smaller values at every positive pair with unequal thresholds. At a zero lower cutoff Freedman's $e^{-a}$ is already sharp. This is the 1973 conditional Borel–Cantelli paper, distinct from the 1975 martingale variance inequality.
- [Osękowski (2010), Theorem 1.5(iii), equation (1.19)](https://alea.impa.br/articles/v7/07-13.pdf) settles the hard-cap problem with nonnegative increments and $S_n\le r$ almost surely. By scaling, his sharp value is $e^{1-t/r}$ for $t>r>0$. This covers the entire $r\le1$ case of (11). Once $r>1$, imposing $X_i\le1$ gives a strict improvement. His Theorems 1.3 and 2.1 also explain the correspondence with martingale square functions. That correspondence is established prior work.
- [Pemantle (1996), Theorems 1 and 2](https://www2.math.upenn.edu/~pemantle/papers/estimator.pdf) gives exponential convex-order domination in the unit-total setting, with a more general formulation using dual predictable projection. The paper's discussion of Kesten on p. 4 of the linked manuscript deserves care. Interpreting the displayed exponential bound as a general joint-event inequality would fail for the four-trial example below. We use only the convex-order result under its hypotheses. This observation concerns that reading of the preprint and makes no claim about Kesten's theorem or wording in other versions.
- [Pinelis (2016), Definition 2.1 and Theorem 2.4](https://arxiv.org/pdf/1503.06482) permits dependence and proves optimal comparisons for specified test functions. His hypotheses use deterministic per-step bounds on conditional first and second moments. A fixed sum of random conditional means need not supply those deterministic bounds at the same aggregate levels.
- [Alon, Gurel-Gurevich and Lubetzky, Proposition 2.1](https://arxiv.org/pdf/0901.4056), [Kuszmaul and Qi, Corollary 16](https://arxiv.org/pdf/2102.05077) and [Kato, Theorem 1](https://arxiv.org/pdf/2002.04357) give related concentration bounds. [Dzindzalieta (2009)](https://www.zurnalai.vu.lt/LMR/lt/article/download/18001/17160/30346), [his later paper](https://arxiv.org/abs/1305.6735) and [Kato (2019)](https://arxiv.org/abs/1905.06003) optimize fixed-length martingale walks under jump constraints. [Gushchin's exposition](https://www.cirm-math.fr/ProgWeebly/Renc1816/Gushchin.pdf) studies possible joint laws of a general increasing process and its compensator. The extra restriction on every jump is material in our problem.

**A diagnostic example.** Toss two fair coins. After two zeros take a certain success and a certain failure. Otherwise toss two further fair coins. Then $A_4=2$ always and $P(S_4\le1)=1/4+(1/2)(1/4)=3/8>e^{-1}$. On an event where $S_n\le1$, replacing every $X_i$ by $X_i1_{\{S_n\le1\}}$ can still change its earlier conditional expectation. For example $E[X_1 1_{\{S_4\le1\}}]=1/16$, whereas $E X_1=1/2$. This explains the different allowances in equations (11) and (12).

### 2. Classical distributions and the new extremal question

- [Lefèvre and Picard (1996)](https://doi.org/10.1007/978-1-4612-0749-8_11) and [Picard and Lefèvre (1996)](https://doi.org/10.2307/1428184) study first crossing of a lower Poisson boundary. [Denuit (1997), pp. 230–231, equations (2.3)–(2.4)](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/1539DE3B105AECC2B17E48F27CE00951/S0515036100012058a.pdf/div-class-title-a-new-distribution-of-poisson-type-for-the-number-of-claims-div.pdf) explicitly connects the Poisson–Goncharov law to the same crossing event. Use his nodes $-c_k$. The linear nodes give the [Consul–Jain family](https://doi.org/10.1080/00401706.1973.10489112). [Finner, Kern and Scheer, Theorem 3.1](https://arxiv.org/pdf/1409.3113) includes the critical Borel parameter one. Claim no new distribution, first-passage recursion, or branching identity.
- The candidate contribution in Theorem 1 is the boundary reduction $c_k=k+\min_{j\ge k}(b_j-j)$ together with a sharp comparison over **all discrete adaptive Bernoulli controls**, including certain successes. A direct Poisson limit of small steps gives only one direction. The finite-horizon loss of order $1/n$ also needs a separate proof.
- [Siegmund and Yuh (1982), Theorem 1 and remarks](https://doi.org/10.1007/BF00531747) place the quantile calculation in the theory of corrected diffusion approximations to random-walk first passage. The exact walk has $m+1$ increments and level $x-1$. The manuscript derives the correction directly, avoiding an extrapolation of a joint first-passage expansion to an endpoint. Do not rely on the coefficient $z^2/3$ as a priority claim.

### 3. Reverse inequality and fixed horizons

- [Timothy Chow's 2012 question](https://mathoverflow.net/questions/107390/flipping-coins-on-a-budget) asks about a prescribed number of flips. [Julian Rosen's answer](https://mathoverflow.net/a/107435) already gives the limiting policy **and its recursion** for integer targets, and explicitly leaves optimality unproved. Douglas Zare's comment suggests the one-step test. Theorem 11 verifies that test, permits fractional outcomes and cutoffs, and gives a common Poisson arrival-time representation for the two tails. At four required successes and budget $3.5$, the unrestricted value is $0.78894766\ldots$.
- [Granger's answer](https://mathoverflow.net/a/108127) gives a finite-horizon dynamic program, with an approximate value of $0.72826$ for **seven** flips in that example. Theorem 11 does not give the optimum at seven flips. [RaphaelB4's 2018 answer](https://mathoverflow.net/a/302162) proposes the leading Gaussian formula and constant play until the target is secured. Theorem 12 supplies a discrete proof with a uniform additive error, using [Fan (2019), Theorem 2.1, case (20)](https://doi.org/10.1016/j.jmaa.2018.09.049), also available in the [author's PDF](https://cam.tju.edu.cn/en/research/downAchiev.php?id=250). The manuscript does not claim that the leading approximation or those strategies originated here.

### 4. Inference and small probabilities

- [Hoeffding (1956)](https://doi.org/10.1214/aoms/1177728178), checked through [Tang and Tang, Theorem 2.1 and Example 2.2](https://arxiv.org/pdf/1908.10024#page=2), gives the sharp independent comparison for integer counts at least one below the mean. This covers $m=1,a=2$. It does not cover the whole curve for $1<a<2$. I checked the original bibliographic record and used the survey for the inequality and endpoint condition.

- [Taleb, v1, Proposition 1](https://arxiv.org/pdf/2612.03869v1) studies the binomial model with one common success probability. [Mattner and Tasto](https://arxiv.org/abs/1403.0229) and [Bancal and Sekatski](https://arxiv.org/abs/2212.12558) allow independent heterogeneous trials. The example of failure under feedback leaves those independent-model results intact. Here the estimand is the average of the conditional means along the observed history. Corollaries 5 and 10 assume that their sum is deterministic. The separate crossing result handles random sums. [Howard et al.](https://arxiv.org/abs/1808.03204) and [Chugg and Ramdas](https://arxiv.org/abs/2512.21300) give wider methods of time-uniform inference.
- [Freedman (1974)](https://doi.org/10.1214/aop/1176996707) treats Poisson approximation for dependent events. [Brown (1983)](https://doi.org/10.1214/aop/1176993517), as quoted in [Barbour and Brown (1992), p. 1504, equation (1.1)](https://user.math.uzh.ch/barbour/pub/Barbour/BBrown_compensators.pdf), gives the total variation bound $a\rho$ in the deterministic-budget setting. [Brown and Nair (1988)](https://doi.org/10.1016/0304-4149(88)90040-3) study time changes. [Zacharovas and Hwang](https://arxiv.org/abs/0810.4756) develop Charlier expansions for independent sums. Theorem 13 optimizes the **signed first-order change for each bounded payoff**. The positive part is taken at each remaining time and state before averaging. Corollary 14 identifies the corresponding set of signed directions in $\ell^1$.
- [Peng, Yang and Yao, equation (4.6)](https://arxiv.org/pdf/1805.03890v4) and [Peng and Zhou, Corollary 1](https://arxiv.org/pdf/1909.03530) give the one-sided $G$-normal formula. [McNamara (1984)](https://doi.org/10.1137/0322007) studies switching diffusion coefficients. Theorem 16 verifies the known capacity with the predictable budget as clock. It does not assert convergence to a single optimizing probability law for all thresholds.

### 5. The case of at most one event under a cap

The new Proposition 18 solves the capped problem for a binary count with cutoff one, at any fixed exposure and over arbitrary finite horizons. The first head reduces the continuation value to the probability of zero additional heads. This makes an exchange argument possible. Only one step between zero and the cap can be needed in the final block. I found no match for this formula in the supplementary search. The conclusion about priority is tentative.

The follow-up search covered optimal stopping, sums of dependent indicators, Poisson approximation, controlled Bernoulli trials and bounds for one or two successes. [Derbazi](https://arxiv.org/abs/2406.07283) chooses when to stop to identify a specified success in an independent sequence. [Baillon, Cominetti and Vaisman](https://arxiv.org/abs/0806.2350) bound individual masses for independent Bernoulli sums. [Ibragimov and Brown](https://cowles.yale.edu/sites/default/files/2022-08/d1518.pdf) study conditionally symmetric signs and option payoffs. I checked the abstracts of these papers. The available abstract and excerpts of [Teerapabolarn](https://doi.org/10.1007/s40840-014-0014-z) concern errors in Poisson approximation for dependent indicators. [Wang's 2009 article](https://zbmath.org/7587949) on counts and conditional probabilities was available to me only through a bibliographic record identifying strong limit theorems as a subject. Neither of the last two papers received a full-text check.

### 6. Fixed sample sizes and adaptive selection

[Hoeffding (1956)](https://doi.org/10.1214/aoms/1177728178) and [Bentkus (2004), equations (3.1)–(3.5)](https://arxiv.org/pdf/math/0410159#page=10) are central here. Bentkus's hypothesis (1.9) uses nonrandom endpoints, and the proof compares positive parts to binomial moments. The manuscript proves the comparison needed here by conditioning on the remaining budget. The main question in Theorem 19 is **when the probability itself attains that moment bound**. I would make no separate claim of priority for the convex comparison.

[Granger (2012)](https://mathoverflow.net/a/108127) gives the finite recursion, solves the two-head cases for two, three and four flips and suggests extending the pattern. All of these cases agree with Theorem 19. The proposed addition is the complete range of attainment for a real target $k+\theta$ at every sample size, with a second branch covering all budgets for $1<r\le2$. This still leaves many finite problems with larger targets, including the seven-flip example with four required successes. The earlier finite-horizon approximation in Theorem 12 has a different purpose.

[İlhan, Iravani and Daskin (2011), Section 2](https://users.iems.northwestern.edu/~iravani/Stochastic_Knapsack.pdf#page=3) pose the sequential problem on a given list of independent random rewards with known costs. [Wang, Gupta and Williams (2022), Section 1.2.3](https://drops.dagstuhl.de/storage/00lipics/lipics-vol215-itcs2022/LIPIcs.ITCS.2022.120/LIPIcs.ITCS.2022.120.pdf#page=5) explicitly pose the corresponding coin selection problem and study approximation with resource augmentation. Appendix I gives a bound in terms of the best expected reward of an affordable fixed list. Its sharpness allows the list to vary. An explicit family also gives exact optima with and without feedback on the same list. These results do not solve the optimization problem on an arbitrary given list.

A further relevant treatment of the statistical problem is [Mannalath et al. (2026), Supplement, Propositions S1–S2](https://arxiv.org/pdf/2607.17690#page=6). It uses mixtures of martingales to bound random exposure and observed totals at a fixed horizon. Theorem 1 instead computes the worst crossing probability of a specified boundary for binary trials over arbitrary horizons. A general claim to be the first to give inferential bounds on random exposure would be incorrect.

## Proof audit

I found a gap in an early finite-horizon argument and repaired it as described below. I found no remaining counterexample or unresolved proof step in the revised manuscript. The checks below are a mathematical review with finite computational tests. Two AI reviewers assessed the illustrated draft before the addition of Proposition 18 and Theorem 19. Their main concern was the scope of the inference claims. See **REVIEWS.md** for the reports and the changes they prompted. There has been no external human review or machine verification of the full theorems.

| Result | Check and disposition |
|---|---|
| Theorem 1 and Lemmas 2–3 | **Repaired.** With $c=(1/2,3/2)$ and two stakes $3/4$, a success followed by a failure hits only on the second step. The first step used more than its distance to the old threshold. In the revised proof stop the charge calculation at the *first* index $j$ with $p_j\ge x_j$. The cumulative charge through $j$ equals $c_{S_{j-1}}\ge c_0$. This suffices for Cauchy–Schwarz. The proof of the upper bound uses the lower curvature on a compact set. For the reverse inequality the Poisson coupling compares unmodified paths before the adaptive switch, which uses only observed outcomes. |
| Theorem 4, Corollaries 5 and 7 | The last budget step can be thinned using fresh randomness revealed with the observation. Paths falling short must receive extra trials. This is an argument over horizons. The queue includes the initial Poisson ancestors. At zero ancestors the atom is $e^{-x}$. The count-only rule can fail with a random compensator already at the second checkpoint. |
| Inference in Appendix B | At count zero the product supermartingale and the arithmetic–geometric mean inequality give the exact fixed-sample bound even for random exposure. For a prespecified threshold, conditioning on its interval is legitimate at time zero. With unrestricted monitoring the centered exponential walk crosses the fixed-budget limits almost surely by the law of the iterated logarithm. A common offset through count $M$ uses the entire allowed error once. Conditioning on the first Poisson checkpoint hit and pairing points of the gamma density gives the sharp factor of two for the Poisson rule at fixed exposure. |
| Proposition 6 | In the complementary tail $k>m$, $x=y\sqrt m$, the relative log remainder is bounded by a constant times $k^{-1}+x^2/k^2+x^4/k^3$. Summing the resulting uniform relative error costs $O(m^{-1})$. The integral of $(v^4/3-v^2)\phi(v)$ from zero to $y$ equals $-y^3\phi(y)/3$. This fixes the sign and factor of the quantile correction. |
| Theorem 8 and Lemma 9 | Checked both sides of every integer seam. The smaller residual allowance can cross at most one integer. On a single interval the functions $J_v$ solve the same first-order equation with rate $1/\min(s,v)$. Across the seam the comparison starts at the integer endpoint. When a step overshoots, apply the chord at the smaller target $t-p>0$, then use the decreasing boundary slope. The lower strategy always has a finite horizon for each mesh. The finite-gap argument restricts curvature to allowances bounded away from zero. |
| Corollary 10 | Adding $d$ deterministic units raises both totals by $d$ and proves monotonicity of the offset. The coverage event is a lower interval, so an excluded endpoint needs approximation from below. The error in the expansion from rounding a real count to either neighbor is $O(m^{-1/2})$. |
| Theorem 11 | Conditioning on the last exponential increment gives $U_r'+U_r=U_{r-1}$ only up to $r-1$. Thereafter the formula is affine. On the final comparison interval the derivative of $e^{r-1-t}/(s-t)$ has the sign of $1-(s-t)$, so the ratio bound has the required direction. At $s=t$ use continuity. The shared boundary slope follows independently by identifying the complement of the Poisson crossing. For $r\le1$ the exact upper probability is $t/r$ on $[0,r]$. |
| Theorem 12 | In the upper comparison the additional signs have a scale known at time $n$ and make the bracket exactly $V$. In the lower comparison the fair signs after hitting preserve the bracket of the constant strategy. The overshoot is strictly less than one, hence the factor of two at $c+1$. The auxiliary martingales are used only for analysis. The actual coin strategy has $n$ trials and spends exactly $a$. The additive error can dominate extreme tail probabilities. |
| Theorem 13 and Corollaries 14–15 | The one-step error from the Poisson semigroup is at most $8p^3/3$. For the perturbation term it is at most $(4+4a)\rho p^2$. There is at most one truncated positive-curvature-reward step with loss at most $\rho^2/2$. This gives the uniform coefficient $1/2+9a+4a^2$. Initial randomization and padding give convexity, so uniform support-function control implies the Hausdorff claim. The Poisson bridge identity gives the binomial integral. Evaluating it as a positive sum avoids cancellation. |
| Theorem 16 and Proposition 17 | The diffusion comparison is smoothed at positive remaining time, with opposite shifts for the two bounds. The two spatial pieces match through order two. All Taylor remainders retain a factor of the step probability, essential with a variable number of steps. For the limiting slope the integrable bound is proportional to $1+t^{-1/2}$. Equality of two iterated sensitivities supplies no uniform joint error estimate. |
| Proposition 18 | Conditional induction allows extra information in the filtration. The remaining budget is the same after either outcome. After a head, arbitrarily many equal small steps approach the zero-count bound. Before the prescribed list, an infinitesimal allocation adds its exposure to the normalized value. This justifies optimizing over lists whose sum is at most the budget. The first-step derivative is one-sided at a binding budget. For two positive steps below the cap the transfer derivative is strictly negative even when the steps are equal. The endpoints $a=0$, $a\le\rho$ and $\rho=1$ all recover the direct answers. |
| Theorem 19 | The laws of the predictable probabilities and outcomes form a weakly compact family. For the binomial comparison the derivative has sign $q-p$ times a nonnegative expected second difference. At an integral current sum the chord can tie for a fractional observation. Once a fractional observation occurs, the chord becomes strict at interior points while the target remains in reach. A positive-probability sequence of large outcomes then forces conditional final mean above the target if the budget exceeds the stated range. The second branch uses a lower bound on failure probability that decreases with both remaining horizon and fractional allowance. |
| Finite catalogues | Independent rewards retain their means until selected. Every affordable realized list therefore gives an upper bound on the sum of those conditional means via the best fixed expected reward. Assigning an independent project to every node of a finite tree proves sharpness over lists. The explicit two-success example has at most $n$ choices on any path. The static comparison follows by applying Hoeffding to the complementary count. |

### A separate way to check the interpolation

For $k\ge1$ fix $s\ge v$ and let $Z$ be an exponential of mean $v$. Draw a uniform $W$ on $[0,v]$ independently. Use $Y_v=s-Z$ if $s-Z\ge v$ and $Y_v=W$ otherwise. Solving the scalar differential equation in Lemma 9 gives $q_{k+v}(k+s)=E[q_k(k+Y_v)]$. For $0\le y\le s$ its sampling distribution is

$$
P(Y_v\le y)=
\begin{cases}
(y/v)\exp(1-s/v), & y\le v,\\
\exp(-(s-y)/v), & v\le y\le s.
\end{cases}
$$

Both pieces increase with $v\le s$ and agree at the join. Since $q_k$ decreases, the required slope increases with $v$. For $k=0$ differentiate $e^{1-s/v}/v$ directly. This checks the single-interval part by stochastic ordering. The cross-interval comparison is still needed.

## Search record and limitations

The accompanying **literature-search.tsv** records the search strings. Each bibliographic request has its public URL, record counts and, for forward searches, the seed identifiers and titles. Repeated requests for a larger page were consolidated. Web and full-text discovery queries have blank count fields because rankings change. The log omits failed requests, individual document lookups and DOI metadata checks. Counts describe the search process only.

| Source | Queries | Records returned |
|---|---:|---:|
| OpenAlex | 110 | 847 |
| zbMATH Open | 38 | 492 |
| arXiv API | 17 | 1,117 |
| DataCite | 8 | 1 |
| Zenodo | 5 | 0 |
| HAL | 1 | 0 |
| Web discovery | 327 | uncounted |
| arXiv literature discovery | 32 | uncounted |

Of 538 queries, the first 435 covered the initial manuscript. I added 48 on the cap and the independent comparison, then 55 on stochastic control, gambling, project selection and the finite binomial bound. There were 18 forward-query groups covering 33 OpenAlex seed records, including translations and combined queries. These are included in the OpenAlex line. A citation search on the broad Consul–Jain family used topical filters. Among 2,457 returned records there were duplicates, irrelevant matches and 36 suppressed or missing titles. I used titles, available abstracts, keyword filtering and citation trails to prioritize inspection. The counts measure raw retrieval and include repeated papers.

The closest accessible items were checked at statement level, especially Freedman (1973), Osękowski, Pemantle, Pinelis, Denuit, Finner et al., the MathOverflow thread and comments, Fan, and the two $G$-normal formulas. Some older works were accessible only through a publisher abstract, bibliographic record or a later paper's explicit restatement. In particular the 1996 crossing papers were checked through their descriptions and Denuit's formula, Brown's estimate through Barbour and Brown, and Freedman (1974) through the publisher's description and later citations. There was no comprehensive MathSciNet, Scopus or Web of Science review. Search terms in other languages were exploratory. Theses, less accessible books, unpublished solutions, recent preprints and results phrased as stochastic control problems remain possible sources of overlap.

## Reproduction

Run these commands from the directory containing the manuscript with Python 3.9 or later and assertions enabled. Only the standard library is needed.

~~~sh
python3 verify.py
python3 proof_checks.py
python3 bounded_checks.py
python3 one_event.py
python3 finite_horizon.py
python3 illustrations.py
~~~

- **verify.py** reproduces the three numerical tables, 105 branching identities, four illustrative irregular boundaries and 60 additional seeded optimizations.
- **proof_checks.py** checks 343 small boundary problems using rational arithmetic and exponential enclosures, 648 reachable crossing states, 100 fair-walk reflection identities and 102 exact-integral comparisons. It rechecks the roots and slopes in Tables 1 and 2 with 88-digit decimal arithmetic. The parity-payoff checks and the asymptotic diagnostics use floating point.
- **bounded_checks.py** checks 9,636 lower and 6,476 upper chord comparisons, 40 common slopes, 20,790 lower one-step comparisons including 1,639 overshoots, 1,638 lower or hard-cap grid optima, 376 upper grid optima and 644 fixed-horizon binary problems. Counts include the same parameter pairs on more than one grid. The optimizations consider every allowed action on their respective grids. The arithmetic is rational, with alternating Taylor enclosures for exponentials. These tests can expose a false inequality on the grid but cannot prove a continuum supremum.

- **one_event.py** compares 16,492 budget and cap combinations against a dynamic program that optimizes every admissible grid step and allows a Poisson block. It also checks 24 purely Bernoulli grids, 5,000 seeded parameter pairs and 48 numerical inversions. For $a=2,\rho=0.01$ it uses rational enclosures to establish $0.4063464560359 < R_\rho(1,2) < 0.4063464560360$. The 50% exposure limit lies strictly between 1.67984474562 and 1.67984474563, and the 95% limit lies strictly between 4.74439487740 and 4.74439487741.
- **finite_horizon.py** compares 7,046 optima on grids with outcomes in quarters and conditional means in eighths, twelfths or twenty-fourths. It checks 4,004 first-hit formulas, 26 fractional first moves and the optimal static and adaptive choices on 14 finite catalogues. All these computations are rational.
- **illustrations.py** checks the two 200-flip examples and the plotted coordinates, including seven monitoring thresholds, 202 comparisons with rational enclosures for the fractional-cutoff graph and 401 points for the cap graph. It independently simulates 20,000 pairs for each experiment in Figures 1 and 5. Use the optional `--write` flag to regenerate the coordinates embedded in **main.tex**.

Upload **main.tex** alone. The optional **adaptive-source.zip** contains exactly that file. For a local build, run `pdflatex main.tex` three times to resolve the cross-references. The manuscript includes all seven TikZ figures, their coordinates and the bibliography. The six verification scripts stay in the local project directory and play no role in typesetting.

The three standalone HTML demonstrations use seeded JavaScript simulations and work offline. **risk-lab.html** compares two coin rules. **family-lab.html** follows arrivals until a queue empties. **coverage-lab.html** simulates repeated checks on the same 20,000 Poisson paths and evaluates the exact formula at 100 probability caps. The Python and JavaScript simulations use different random number generators, so their observed frequencies fluctuate around the same exact probabilities. The demonstrations, review notes and search log are separate from the LaTeX archive.

