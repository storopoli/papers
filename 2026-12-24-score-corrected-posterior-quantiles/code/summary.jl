# Turns one sampler's result files into the numbers and the per-posterior table used in the paper.
# usage: julia summary.jl <est_worker out dir> <check.tsv> <index.tsv> <out dir> <prefix> <chains asked for> <8-digit out dir or -> <inversion dir> <families.tsv>
# writes <prefix>_{all,by_posterior,quantiles}.tsv and <prefix>_numbers.toml
using Statistics, Printf
const RES, CHK, IDX, DIR, PRE = ARGS[1:5]; const ASKED = parse(Int, ARGS[6]); const RES8, INV, FAM = ARGS[7:9]
const BYP, ALL, QUA, NUM = (joinpath(DIR, "$(PRE)_$x") for x in ("by_posterior.tsv", "all.tsv", "quantiles.tsv", "numbers.toml"))
num(x) = something(tryparse(Float64, x), NaN); read(f) = [split(l, '\t') for l in eachline(f)]
names = [String(split(l, '\t')[1]) for l in eachline(IDX)]
# main results: posterior d reps coord functional var_plain vr_corr vr_guard vr_zv1 vr_zv2 z_corr z_guard grads rhat est/actual
rows = reduce(vcat, (read(joinpath(RES, "$n.tsv")) for n in names if isfile(joinpath(RES, "$n.tsv")))); done = unique(String(r[1]) for r in rows)
open(ALL, "w") do io
    println(io, "posterior\td\treplicates\tcoordinate\tfunctional\tvar_plain\tvr_corrected\tvr_guarded\tvr_zv1\tvr_zv2\tz_corrected\tz_guarded\tgrads_per_draw\trhat\test_over_actual_var"); foreach(r -> println(io, join(r, '\t')), rows)
end
C = read(CHK); H = Dict(String(h) => i for (i, h) in enumerate(C[1])); C = C[2:end]; c(r, k) = num(r[H[k]])
first1 = Dict{String,Vector{SubString{String}}}(); foreach(r -> get!(first1, String(r[1]), r), C)
isq(r) = startswith(r[5], "q"); gain(r) = num(r[8]); med(v) = isempty(v) ? NaN : median(v); low(v) = isempty(v) ? NaN : minimum(v); pct(v, p) = isempty(v) ? NaN : quantile(v, p); gm(v) = exp(mean(log.(v)))
fam = Dict(String(r[1]) => replace(String(r[2]), " regression" => "") for r in read(FAM)[2:end])      # linear, hierarchical or other
grp(n) = (k = first1[n]; c(k, "rhat") > 1.05 ? "mixed" : c(k, "ess_pooled") >= 100 ? "good" : "low")
out = Pair{String,Any}[]; put(k, v) = push!(out, k => v)
put("posteriors", length(done)); put("missing", length(names) - length(done))
reps = Dict(String(r[1]) => num(r[3]) for r in rows); put("chains", sum(values(reps))); put("failed_chains", ASKED * length(done) - sum(values(reps))); put("failed_posteriors", count(<(ASKED), values(reps)))
for g in ("good", "low", "mixed")
    N = [n for n in done if grp(n) == g]; q = [gain(r) for r in rows if isq(r) && grp(String(r[1])) == g]
    put("$(g)_posteriors", length(N)); put("$(g)_quantiles", length(q)); isempty(q) && continue
    pp = [gm([gain(r) for r in rows if isq(r) && r[1] == n]) for n in N]
    put("$(g)_median", med(q)); put("$(g)_min", minimum(q)); put("$(g)_max", maximum(q)); put("$(g)_worse", count(<(1), q)); put("$(g)_below10", count(<(10), q)); put("$(g)_posterior_median", med(pp)); put("$(g)_posterior_min", minimum(pp))
    put("$(g)_posterior_q25", quantile(pp, 0.25)); put("$(g)_posterior_q75", quantile(pp, 0.75)); put("$(g)_posterior_below100", count(<(100), pp)); w = [med([gain(r) for r in rows if isq(r) && r[1] == n]) for n in N]; put("$(g)_posterior_median_of_medians", med(w))
    for l in ("q05", "q50", "q95"); put("$(g)_median_$l", med([gain(r) for r in rows if r[5] == l && grp(String(r[1])) == g])); end
    for (a, i) in (("zv1", 9), ("zv2", 10)); v = filter(!isnan, [num(r[i]) for r in rows if isq(r) && grp(String(r[1])) == g]); put("$(g)_$(a)_median", med(v)); end
    for f in ("mean", "var"), (a, i) in (("squirrel", 8), ("zv1", 9), ("zv2", 10))
        v = filter(!isnan, [num(r[i]) for r in rows if r[5] == f && grp(String(r[1])) == g]); put("$(g)_$(f)_$(a)", med(v))
    end
    both = [r for r in rows if grp(String(r[1])) == g && !isnan(num(r[10]))]      # where the quadratic version could be fitted
    for f in ("mean", "var", "q"); v = [r for r in both if startswith(r[5], f)]; put("$(g)_paired_$(f)_squirrel", med(gain.(v))); put("$(g)_paired_$(f)_zv2", med([num(r[10]) for r in v])); put("$(g)_paired_$(f)_zv1", med([num(r[9]) for r in v]))
        put("$(g)_paired_$(f)_n", length(v)); put("$(g)_paired_$(f)_wins", count(r -> gain(r) > num(r[10]), v)); put("$(g)_paired_$(f)_ratio", med([gain(r) / num(r[10]) for r in v]))
        ps = unique(r[1] for r in v); put("$(g)_paired_$(f)_posteriors", length(ps)); put("$(g)_paired_$(f)_posterior_wins", count(n -> mean(log(gain(r) / num(r[10])) for r in v if r[1] == n) > 0, ps)); end
    eoa = [num(r[15]) for r in rows if isq(r) && grp(String(r[1])) == g]; put("$(g)_est_over_actual", med(eoa)); put("$(g)_est_over_actual_p10", quantile(eoa, 0.1)); put("$(g)_est_over_actual_p90", quantile(eoa, 0.9))
    z = filter(!isnan, [num(r[12]) for r in rows if isq(r) && grp(String(r[1])) == g]); put("$(g)_z_over2", 100mean(abs.(z) .> 2)); put("$(g)_z_over4", count(abs.(z) .> 4))
end
anyc = [c(r, "var_plain") / c(r, "var_rule") for r in C]; put("rule_all_quantiles", length(anyc)); put("rule_all_worse", count(<(0.999), anyc))
ok = [r for r in C if c(r, "rhat") <= 1.05]; rule = [c(r, "var_plain") / c(r, "var_rule") for r in ok]
put("rule_quantiles", length(rule)); put("rule_median", med(rule)); put("rule_worse", count(<(0.999), rule)); put("rule_min", low(rule)); put("rule_unchanged", count(r -> c(r, "runs_corrected") == 0, ok)); put("rule_posteriors_off", length(unique(r[1] for r in ok if c(r, "runs_corrected") == 0)))
on = [r for r in ok if c(r, "runs_corrected") > 0]; put("rule_on_median", med([c(r, "var_plain") / c(r, "var_rule") for r in on])); rr = [c(first1[n], "runs_corrected") / reps[n] for n in done if grp(n) != "mixed"]; put("rule_runs", isempty(rr) ? NaN : 100mean(rr))
refr = [r for r in ok if !isnan(c(r, "z_corr_vs_reference")) && c(r, "ess_pooled") >= 100]
if !isempty(refr); put("ref_posteriors", length(unique(r[1] for r in refr))); put("ref_quantiles", length(refr)); put("ref_corr_over2", 100mean(abs(c(r, "z_corr_vs_reference")) > 2 for r in refr)); put("ref_plain_over2", 100mean(abs(c(r, "z_plain_vs_reference")) > 2 for r in refr)); put("ref_corr_over4", count(abs(c(r, "z_corr_vs_reference")) > 4 for r in refr)); end
F = [first1[n] for n in done]; put("divergences", sum(c(r, "divergences") for r in F)); put("divergent_posteriors", count(c(r, "divergences") > 0 for r in F))
deep = sort([(c(r, "maxtree") / (1000 * reps[String(r[1])]), String(r[1])) for r in F]; rev = true); put("maxtree_transitions", Int(sum(c(r, "maxtree") for r in F))); put("maxtree_posteriors", count(x -> x[1] > 0.01, deep)); put("maxtree_largest_percent", 100deep[1][1])
for x in ("diamonds", "accel_gp", "kilpisjarvi"), (p, n) in deep; endswith(n, "-" * x) && put("maxtree_$(x)_percent", 100p); end
put("time_correction_ms", 1000med([c(r, "correction_s_per_coord") for r in F])); put("time_sampling_s", med([c(r, "sampling_s") for r in F])); put("time_warmup_s", med([c(r, "warmup_s") for r in F])); put("time_ratio", med([c(r, "correction_s_per_coord") / (c(r, "warmup_s") + c(r, "sampling_s")) for r in F]))
if RES8 != "-"
    g8 = Dict((r[1], r[4], r[5]) => gain(r) for n in done if isfile(joinpath(RES8, "$n.tsv")) for r in read(joinpath(RES8, "$n.tsv"))); ra = [g8[(r[1], r[4], r[5])] / gain(r) for r in rows if isq(r) && haskey(g8, (r[1], r[4], r[5])) && grp(String(r[1])) == "good"]
    g = [g8[(r[1], r[4], r[5])] for r in rows if isq(r) && haskey(g8, (r[1], r[4], r[5])) && grp(String(r[1])) == "good"]; put("digits_quantiles", length(ra)); put("digits_median_gain", med(g)); put("digits_ratio_median", med(ra)); put("digits_ratio_min", low(ra)); put("digits_worse", count(<(1), g))
end
if INV != "-"
    I = reduce(vcat, [read(joinpath(INV, f)) for f in readdir(INV) if startswith(f, "inv.") && !endswith(f, ".chains")]); pos = Dict(n => i for (i, n) in enumerate(names)); sort!(I; by = r -> (pos[String(r[1])], num(r[2]), num(r[3])))
    open(QUA, "w") do io; println(io, "posterior\tcoordinate\tlevel\tplain_sd\tcorrected_sd\tgain\tgain_at_fixed_q"); foreach(r -> println(io, join(r, '\t')), I); end
    I = [r for r in I if grp(String(r[1])) == "good"]; ra = [num(r[6]) / num(r[7]) for r in I]; put("inv_ratio_p5", pct(ra, 0.05)); put("inv_ratio_p95", pct(ra, 0.95)); put("inv_min", low([num(r[6]) for r in I]))
    put("inv_quantiles", length(I)); put("inv_median", med([num(r[6]) for r in I])); put("inv_worse", count(num(r[6]) < 1 for r in I)); put("inv_plain_sd", med([num(r[4]) for r in I if r[3] != "0.50"])); put("inv_corr_sd", med([num(r[5]) for r in I if r[3] != "0.50"])); put("inv_ratio", med([num(r[6]) / num(r[7]) for r in I]))
    J = [num(r[6]) for r in I if r[3] != "0.50"]; put("ends", length(J)); put("ends_median", med(J)); put("ends_worse", count(<(1), J)); put("ends_min", low(J)); put("ends_below100", count(<(100), J))      # end points of the 90% intervals
    for f in ("linear", "hierarchical", "other", "not_linear")
        inf(n) = f == "not_linear" ? fam[n] != "linear" : fam[n] == f
        N = [n for n in done if grp(n) == "good" && inf(n)]; e = [r for r in I if r[3] != "0.50" && inf(String(r[1]))]; q = [gain(r) for r in rows if isq(r) && String(r[1]) in N]
        put("$(f)_posteriors", length(N)); put("$(f)_posterior_median", med([gm([gain(r) for r in rows if isq(r) && r[1] == n]) for n in N])); put("$(f)_quantiles", length(q)); put("$(f)_worse", count(<(1), q)); put("$(f)_ends", length(e)); put("$(f)_ends_median", med([num(r[6]) for r in e])); put("$(f)_ends_plain_sd", med([num(r[4]) for r in e])); put("$(f)_ends_corrected_sd", med([num(r[5]) for r in e]))
    end
end
open(NUM, "w") do io; for (k, v) in out; v isa Real && (isnan(v) || isinf(v)) && continue; println(io, k, " = ", v isa Integer || v == round(v) && abs(v) < 1e6 ? Int(v) : @sprintf("%.5g", v)); end; end
open(BYP, "w") do io
    println(io, "posterior\tfamily\td\tess\trhat\tdivergences\tgain_geomean\tgain_min\tworse\tquantiles\trule_gain_geomean\test_over_actual\tgroup")
    for n in sort(done; by = n -> -c(first1[n], "ess_pooled"))
        q = [r for r in rows if isq(r) && r[1] == n]; v = gain.(q); k = first1[n]; ru = [c(r, "var_plain") / c(r, "var_rule") for r in C if r[1] == n]
        @printf(io, "%s\t%s\t%d\t%.0f\t%.4f\t%d\t%.4g\t%.4g\t%d\t%d\t%.4g\t%.3f\t%s\n", n, fam[n], num(q[1][2]), c(k, "ess_pooled"), c(k, "rhat"), c(k, "divergences"), gm(v), minimum(v), count(<(1), v), length(v), gm(ru), med([num(r[15]) for r in q]), grp(n))
    end
end
