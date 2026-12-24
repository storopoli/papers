# Stan benchmark: protocol

Written on 2026-12-24, before any Stan result was seen.

**Question.** Do the gains found with our own Julia NUTS hold for Stan's sampler at
its default settings?

**Sampler.** CmdStan 2.40.0, defaults everywhere: 1,000 warmup and 1,000 sampling
iterations, diagonal metric, adapt_delta 0.8, max_treedepth 10, random inits. The only
changes are the seed and the number of printed digits.

**Gradients.** Read from CmdStan's own `diagnostic_file`, so nothing is recomputed.
They are checked against BridgeStan on a few draws.

**Estimator.** `code/est.jl`, unchanged since the first benchmark.

**Posteriors.** The same 75: 57 main, 10 hard, 8 hold-out. The same coordinates (up to
10 per posterior, unconstrained scale) and the same quantile levels (5%, 50%, 95%).

**Replicates.** 40 independent Stan chains per posterior, each with its own warmup.
Each chain is one replicate. Gain = variance of the plain estimate over variance of the
corrected one, across the 40 chains. Quantile locations come from the 40 chains pooled.

**Primary result.** Posteriors with worst-coordinate ESS ≥ 100 per 1,000 draws, measured
the same way as before: number, median gain, smallest gain, quantiles made worse.

The result *holds* if, in that group, the median gain is at least 100 and at most 5% of
quantiles are made worse. Otherwise it does not.

**Secondary results.**

1. The rule a user could apply: correct a run only if that run's own worst ESS is at
   least 100, else keep the plain estimate.
2. Error bars: estimated over actual variance.
3. Bias: corrected minus plain, as z-scores; and corrected against the posteriordb
   reference draws for the 57 main posteriors.
4. Time: warmup, sampling and correction, in seconds.
5. Precision: the same estimates from gradients printed at CmdStan's default digits.

**Failures.** Nothing is dropped silently. A posterior whose 40 chains disagree
(R-hat > 1.05) is reported separately, since neither estimate means much there. Failed
chains and divergences are counted.
