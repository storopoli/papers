# Formats the results in data/ for the LaTeX paper. Run it again whenever a file in data/ changes.
# usage: julia latex_numbers.jl [paper folder]
# writes numbers.tex, with the numbers that \val{...} prints and the rows of the two long tables,
# and data/intervals_{typical,hard}.tsv, which the figure of credible intervals reads.
#
# \val{stan.ends_median} is the entry ends_median of data/stan_numbers.toml. To add a file, put it in FILES. RULES
# says how an entry is printed, by its name. An integer without a rule is printed as it is. Any other entry without
# a rule is left out, and LaTeX stops with an error if the paper asks for it.
using TOML, Printf, Statistics
const DIR = isempty(ARGS) ? dirname(@__DIR__) : ARGS[1]; data(f) = joinpath(DIR, "data", f)

const FILES = ["stan" => "stan_numbers", "turing" => "turing_numbers", "own" => "own_numbers", "compare" => "compare_numbers", "time" => "interval_time",
    "extra" => "extra_numbers", "exact" => "stan_exact_numbers", "turing_exact" => "turing_exact_numbers",
    "heldout" => "heldout_numbers", "stein" => "stein_numbers"]

# ---- how to print a number
dec(x, n) = Printf.format(Printf.Format("%.$(n)f"), round(x, RoundNearestTiesAway; digits = n))              # n decimals
sep(n) = replace(string(round(Int, n)), r"(?<=\d)(?=(\d{3})+$)" => ",")                                      # 12345 -> 12,345
tens(x) = sep(10round(x / 10, RoundNearestTiesAway))
function big(x)            # two significant digits, but small numbers keep their decimals: 12345.6 -> 12,000
    x < 0.01 && return dec(x, 4); x < 0.1 && return dec(x, 3); x < 1 && return dec(x, 2); x < 9.95 && return dec(x, 1)
    x < 99.5 && return dec(x, 0); e = floor(Int, log10(x)) - 1; sep(round(x / 10.0^e, RoundNearestTiesAway) * 10.0^e)
end
sci(x) = (e = floor(Int, log10(x)); "\$$(dec(x / 10.0^e, 1)) \\cdot 10^{$e}\$")
const RULES = [r"^seconds_" => x -> dec(x, 1), r"plain_sd$" => x -> dec(x, 3), r"corr(ected)?_sd$" => x -> dec(x, 4),
    r"(z|ref_corr|ref_plain|bias)_over2$|outlier_.*_z$|ratio_max$" => x -> dec(x, 1),                         # percentages and z values
    r"est_over_actual|inv_ratio|in_sd$|ratio_min$" => x -> dec(x, 2), r"percent$|rule_runs$|correction_ms$" => x -> dec(x, 0),
    r"rmse|shift_max$" => sci, r"interval_ms$" => tens, r"(gain_mse|median|min|max|q\d\d|squirrel|zv\d)$" => big]     # the last ones are gains
function show_number(k, v)
    for (r, f) in RULES; occursin(r, k) && return f(float(v)); end
    v isa Integer ? sep(v) : nothing
end

# ---- the entries of the .toml files
const VAL = Dict{String,String}(); const N = Dict(p => TOML.parsefile(data(f * ".toml")) for (p, f) in FILES)
for (p, _) in FILES, (k, v) in N[p]; s = show_number(k, v); s === nothing || (VAL["$p.$k"] = s); end

# ---- numbers that are computed from other entries
S, X, E = N["stan"], N["extra"], N["exact"]
table(f) = (t = [split(l, '\t') for l in eachline(data(f))]; h = String.(t[1]); [Dict(zip(h, String.(r))) for r in t[2:end]]); num(x) = parse(Float64, x)
VAL["stan.good_worst_factor"] = dec(1 / S["good_min"], 1); VAL["stan.low_worst_factor"] = dec(1 / S["low_min"], 0); VAL["stan.rule_worst_factor"] = dec(1 / S["rule_min"], 1)
VAL["extra.unguarded_worst_factor"] = big(1 / X["unguarded_min"]); VAL["extra.marginal_worst_factor"] = big(1 / X["marginal_min"])
VAL["stan.agreeing_posteriors"] = sep(S["good_posteriors"] + S["low_posteriors"]); VAL["stan.hierarchical_ends_median_tens"] = tens(S["hierarchical_ends_median"])
VAL["exact.success_posteriors"] = sep(E["posteriors"] - E["regressions"]); VAL["exact.expected_over2"] = dec(0.052E["quantiles"], 0)
VAL["stan.sd_ratio"] = dec(S["inv_plain_sd"] / S["inv_corr_sd"], 0); VAL["stan.time_chain_s"] = dec(S["time_warmup_s"] + S["time_sampling_s"], 0)
for k in ("not_linear", "hierarchical"); VAL["stan.$(k)_sd_ratio"] = dec(S["$(k)_ends_plain_sd"] / S["$(k)_ends_corrected_sd"], 0); end
for f in ("linear", "hierarchical", "other"); VAL["families.$f"] = string(count(r -> replace(r["family"], " regression" => "") == f, table("families.tsv"))); end
# time to correct every coordinate over the time to run the chain, one value per posterior
cost = Dict{String,Vector{Float64}}()
for r in table("stan_check.tsv"); push!(get!(cost, r["posterior"], Float64[]), num(r["d"]) * num(r["correction_s_per_coord"]) / (num(r["warmup_s"]) + num(r["sampling_s"]))); end
VAL["cost.posteriors"] = string(length(cost)); VAL["cost.over_tenth"] = string(count(>(0.1) ∘ mean, values(cost))); VAL["cost.over_half"] = string(count(>(0.5) ∘ mean, values(cost)))
SC = table("scaling.tsv"); loose = [num(r["bound"]) / num(r["worst_variance_per_draw_basic"]) for r in SC]
VAL["scaling.bound_ratio_min"] = dec(minimum(loose), 0); VAL["scaling.bound_ratio_max"] = dec(maximum(loose), 0)

# ---- cells of the long tables
function short(n)          # the data set in brackets, unless it says nothing new
    (a, b) = split(n, '-'; limit = 2); a == b || a == "nes_logit_data" ? b : "$b ($(replace(a, "_data" => "")))"
end
mono(n) = "\\texttt{" * replace(n, "_" => "\\_\\allowbreak{}") * "}"
cells(r) = [r["ess"], dec(num(r["rhat"]), 2), big(num(r["gain_geomean"])), big(num(r["gain_min"])), r["worse"] * "/" * r["quantiles"]]

# ---- posteriors that were not used in development
HO = table("heldout_by_posterior.tsv"); HF = Dict(r["posterior"] => r for r in table("heldout_families.tsv")); HX = table("heldout_exact.tsv")
fresh = [num(r["gain_geomean"]) for r in HO if r["group"] == "good" && HF[r["posterior"]]["data_used_in_development"] == "no"]
VAL["heldout.new_data_posteriors"] = string(length(fresh)); VAL["heldout.new_data_median"] = big(median(fresh)); VAL["heldout.candidates"] = string(length(HF))
VAL["heldout.poor_posteriors"] = string(N["heldout"]["low_posteriors"] + N["heldout"]["mixed_posteriors"]); VAL["heldout.worst_factor"] = dec(1 / N["heldout"]["good_min"], 1)
jump = only(r for r in HX if (r["posterior"], r["coordinate"], r["level"]) == ("dogs-dogs_log", "2", "0.05"))
VAL["jump.exact"] = dec(100num(jump["exact"]), 1); VAL["jump.corrected"] = dec(100num(jump["mean_corrected"]), 1); VAL["jump.mse_factor"] = dec(1 / num(jump["gain_mse"]), 1)
VAL["jump.edge"] = dec(100num(jump["density_at_lower_edge"]), 0); row = only(r for r in HO if r["posterior"] == "dogs-dogs_log"); VAL["jump.divergences"] = sep(num(row["divergences"]))
VAL["jump.variance_gain"] = big(num(only(r for r in table("heldout_all.tsv") if (r["posterior"], r["coordinate"], r["functional"]) == ("dogs-dogs_log", "2", "q05"))["vr_guarded"]))
heldout = [join([mono(short(r["posterior"])); r["family"]; r["d"]; cells(r)], " & ") for r in HO]

# ---- the two examples in the figure of credible intervals
const EXAMPLES = ["typical" => ("mesquite-logmesquite_logva", "1"), "hard" => ("bball_drive_event_1-hmm_drive_1", "1")]
Q = table("stan_quantiles.tsv")
for (name, id) in EXAMPLES
    R = [split(l, '\t') for l in eachline(data("fig_$name.tsv"))]          # posterior, coordinate, level, chain, plain, corrected
    @assert all(r -> (r[1], r[2]) == id, R) "the caption of the figure names another posterior than fig_$name.tsv"
    g = [num(r["gain"]) for r in Q if (r["posterior"], r["coordinate"]) == id && r["level"] != "0.50"]; VAL["$name.gain"] = big(sqrt(prod(g)))
    at = Dict((r[3], r[4], k) => String(r[k]) for r in R for k in (5, 6)); chains = unique(r[4] for r in R); levels = ("0.05", "0.50", "0.95")
    open(data("intervals_$name.tsv"), "w") do io
        println(io, "chain\tplain_q05\tplain_q50\tplain_q95\tcorrected_q05\tcorrected_q50\tcorrected_q95")
        for c in chains; println(io, join([c; [at[l, c, k] for k in (5, 6) for l in levels]], '\t')); end
    end
    (lo, hi) = extrema(num(r[5]) for r in R if r[3] != "0.50"); pad = 0.05(hi - lo)       # both panels show the range of the plain intervals
    VAL["$name.xmin"] = @sprintf("%.5g", lo - pad); VAL["$name.xmax"] = @sprintf("%.5g", hi + pad)
end

# ---- the rows of the long tables
scaling = [join([sep(num(r["observations"])); big(num(r["gain_geomean"])); [sci(num(r[k])) for k in ("fisher_divergence", "worst_variance_per_draw", "worst_variance_per_draw_basic", "bound")]], " & ") for r in SC]
ST = table("stan_by_posterior.tsv"); TU = Dict(r["posterior"] => r for r in table("turing_by_posterior.tsv"))
posteriors = [join([mono(short(r["posterior"])); r["d"]; cells(r); haskey(TU, r["posterior"]) ? cells(TU[r["posterior"]]) : fill("--", 5)], " & ") for r in ST]

# ---- statements in the text that are written in words
@assert S["good_worse"] == 3 && S["ends_worse"] == 2 && S["good_median"] > 100
@assert [r["posterior"] for r in ST if r["group"] == "good" && num(r["worse"]) > 0] == ["mcycle_gp-accel_gp"]
@assert [r["posterior"] for r in HO if r["group"] == "good" && num(r["worse"]) > 0] == ["Survey_data-Survey_model"] && N["heldout"]["linear_posteriors"] == 1
SP = table("stein_by_posterior.tsv"); ahead(g) = [r["posterior"] for r in SP if r["group"] == g && num(r["gain_mse_" * r["best_stein_mse"]]) > num(r["gain_mse_squirrel"])]
@assert ahead("good") == ["Survey_data-Survey_model"] && maximum(num(r["gain_mse_" * r["best_stein_mse"]]) for r in SP if r["posterior"] in [ahead("low"); ahead("mixed")]) < 2
@assert count(r -> r["group"] == "low" && r["family"] != "hierarchical", ST) == 1

open(joinpath(DIR, "numbers.tex"), "w") do io
    println(io, "% Written by code/latex_numbers.jl from the files in data/. Do not edit.")
    println(io, "\\makeatletter"); foreach(k -> println(io, "\\@namedef{val@$k}{$(VAL[k])}"), sort!(collect(keys(VAL)))); println(io, "\\makeatother")
    for (n, rows) in ("scalingrows" => scaling, "posteriorrows" => posteriors, "heldoutrows" => heldout); println(io, "\\newcommand{\\$n}{%"); foreach(r -> println(io, "  ", r, " \\\\"), rows); println(io, "}"); end
end
