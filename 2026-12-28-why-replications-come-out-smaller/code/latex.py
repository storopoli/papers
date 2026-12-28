"""Writes ../numbers.tex, with the numbers that ../paper.tex uses, and ../data/figure.tsv, from results.csv,
extra.csv and simulations.csv in ../data."""
import re
from pathlib import Path

import numpy as np
import pandas as pd

HERE = Path(__file__).resolve().parent
DATA = HERE.parent / "data"
KEYS = {
    "Clinical trials": "trials", "Ecology": "ecology", "Genetics": "genetics", "Replication Database": "fred", "SCORE": "score",
    "Observatory": "observatory", "Social and medical sciences, pooled": "pooled", "Psychology (2015)": "psychology",
    "Economics (2016)": "economics", "Social sciences (2018)": "social", "Philosophy (2018)": "philosophy", "Cancer biology (2021)": "cancer",
    "Replication Database, same kind of effect size": "fred_same", "Replication Database, with unsigned effect sizes": "fred_unsigned",
    "Observatory, with unsigned effect sizes": "observatory_unsigned", "SCORE, sizes of Table S6": "score_sizes", "SCORE, new data": "score_new",
    "SCORE, secondary data": "score_secondary", "Observatory, checked by a person": "observatory_checked", "Observatory, extracted by AI": "observatory_ai",
    "Genetics, grouped by paper": "genetics_grouped", "Clinical trials, mean differences": "trials_smd", "Clinical trials, binary outcomes": "trials_binary",
    "Ecology, mean differences": "ecology_smd", "Ecology, ratios and correlations": "ecology_other",
    "Observatory, overlap by plan": "observatory_plan", "Pooled, overlap by plan": "pooled_plan", "Observatory, overlap by pair": "observatory_pair",
    "Pooled, overlap by pair": "pooled_pair", "Observatory, overlap by report": "observatory_report", "Pooled, overlap by report": "pooled_report",
    "Replication Database, signs as coded": "fred_coded", "Pooled, without odds, hazard and risk ratios": "pooled_plain",
}
SIMULATIONS = {"selection only": "sim", "true effects vary from study to study": "sim_vary", "half of the effects vanish": "sim_vanish", "true effects times a random factor": "sim_random",
               "true effects 0.7 times as large": "sim_smaller", "original is the better of two attempts": "sim_better",
               "original is the best of ten attempts": "sim_best",
               "replication planned for the estimate": "sim_planned", "replication planned for three quarters of the estimate": "sim_planned75"}
TITLES = {"pooled": "The last three together", "social": "Social sciences (2018)", "observatory": "Metascience Observatory", "trials": "Clinical trials (Cochrane)",
          "ecology": "Ecology and evolution"}
GROUPS = [("Deliberate replications, unseen", ["genetics", "fred", "score", "observatory", "pooled"]), ("Follow-up studies, unseen", ["trials", "ecology"]),
          ("Replication projects, seen", ["psychology", "economics", "social", "philosophy", "cancer"])]


WORLDS = [("sim", "nothing else"), ("sim_better", "the larger of two attempts is reported"), ("sim_smaller", "true effects $0.7$ times as large"),
          ("sim_random", "true effects times a random factor, mean $0.7$"), ("sim_vanish", "half of the effects vanish"), ("sim_vary", "true effects vary by chance"),
          ("sim_planned", r"replications have $90\%$ power for the estimate"), ("sim_planned75", r"\dots\ for three quarters of the estimate")]


def percent(x, digits=0):
    return f"{100 * x:.{digits}f}"


def share(x):
    """A share in percent that prints 0 or 100 only if it is exactly that."""
    return percent(x, 1) if percent(x) in ("0", "100") and 0 < x < 1 else percent(x)


def interval(low, high, f=percent):
    return f"{f(low)} to {f(high)}"


def two(x):
    return f"{x:.2f}"


def p_value(p):
    return "" if np.isnan(p) else f"{p:.4f}" if p < 0.001 else f"{p:.3f}" if p < 0.2 else f"{p:.2f}"


def is_count(name):
    return name.endswith(("_studies", "_last"))


def thousands(n):
    return f"{int(n):,}".replace(",", "{,}")


r = pd.read_csv(DATA / "results.csv")
extra = pd.read_csv(DATA / "extra.csv").set_index("name")
values = {}
for (name, weight, bar), k in r.groupby(["name", "weight", "bar"]):
    k, key = k.iloc[0], KEYS[name] + ("" if weight == "paper" else ".by_pair")
    if bar == 0.05:
        for c in ("pairs", "papers"):
            values[f"{key}.{c}"] = thousands(k["all_" + c])
        for c in ("success", "smaller", "formula", "low", "high"):
            values[f"{key}.{c}"] = share(k["all_" + c])
        values[f"{key}.above"], values[f"{key}.above_se"] = percent(k.all_above), percent(k.all_above_se)
        values[f"{key}.test_pairs"], values[f"{key}.test_papers"] = thousands(k.test_pairs), thousands(k.test_papers)
        values[f"{key}.p"], values[f"{key}.sign_p"], values[f"{key}.sign_papers"] = p_value(k.test_p), p_value(k.test_exact), str(int(k.test_exact_papers))
    at = "" if bar == 0.05 else f".bar{bar:g}"
    values[f"{key}{at}.clear"], values[f"{key}{at}.clear_papers"] = thousands(k.test_clear), thousands(k.test_clear_papers)
    values[f"{key}{at}.share"] = percent(k.test_share)
    values[f"{key}{at}.interval"] = interval(k.test_low, k.test_high)
    if at:
        values[f"{key}{at}.p"] = p_value(k.test_p)
RATIOS = {"observed_ratio": "ratio", "selection_ratio": "ratio_selection", "mean_factor": "ratio_true"}
for name, k in extra.iterrows():
    k = k.dropna()
    for c in k.index:
        base, bar = re.fullmatch(r"(.*?)(\.bar.*)?", c).groups("")
        if re.search("_(low|high|width.*)$", base):
            continue
        to = f"{KEYS[name]}{bar}." + re.sub("|".join(RATIOS), lambda x: RATIOS[x[0]], base)
        as_percent = re.search(r"share$|capped\d?$|_smaller$|_part$|(ties|shuffled)_success$", base)
        show = p_value if re.search(r"(^|_)p$", base) else percent if as_percent else (lambda x: str(int(x))) if is_count(base) else two
        values.setdefault(to, show(k[c]))
        if base + "_low" + bar in k:
            interval_name = to.removesuffix("share") + "interval" if base.endswith("share") else to + "_interval"
            values.setdefault(interval_name, interval(k[base + "_low" + bar], k[base + "_high" + bar], show))
    for c, show in (("without_one", percent), ("simulated_ratio", two)):
        if c + "_low" in k:
            values[f"{KEYS[name]}.{c}"] = interval(k[c + "_low"], k[c + "_high"], show)
    if "mean_factor_width2" in k:
        values[f"{KEYS[name]}.ratio_true_widths"] = interval(*sorted((k["mean_factor_width0.5"], k.mean_factor_width2)), two)
for name, x in pd.read_csv(DATA / "simulations.csv").set_index("quantity").value.items():
    world, _, c = name.rpartition(", ")
    if world in SIMULATIONS:
        values[f"{SIMULATIONS[world]}.{c}"] = percent(x) if c in ("share", "capped") else two(x)
    elif "usual standard error" in name:
        values["sim.usual_error"] = percent(x)
    elif "worst case" in name:
        values["sim.no_failures"] = percent(x)
    elif name.startswith("odds ratios"):
        values["sim_odds." + name.split()[2]] = percent(x)
    elif name.startswith("probits"):
        values["sim_probits." + name.split()[-2].replace("the", "main")] = two(x)
    elif name.startswith("bars differ"):
        values[f"sim_bars{name.split()[3]}." + c.replace("strictest ", "strict_").replace("mean_factor", "ratio_true")] = percent(x) if c.endswith("share") else two(x)
values["trials.share_precise"] = percent(r[(r.name == "Clinical trials") & (r.weight == "paper") & (r.bar == 0.05)].test_share.iloc[0], 1)

# Holm's correction for the four tests of the plan
main = r[(r.weight == "paper") & (r.bar == 0.05)].set_index("name").test_p[["Genetics", "Replication Database", "SCORE", "Observatory"]].sort_values()
holm = np.minimum(np.maximum.accumulate(main.to_numpy() * np.arange(4, 0, -1)), 1)
values |= {f"{KEYS[n]}.holm": p_value(p) for n, p in zip(main.index, holm)}

names = {v: TITLES.get(v, k) for k, v in KEYS.items()}
shares, tests, sizes, figure, y = [], [], [], [], 0
for title, keys in GROUPS:
    for rows, columns in ((shares, 6), (tests, 10), (sizes, 8)):
        rows.append(rf"\multicolumn{{{columns + 1}}}{{@{{}}l}}{{\itshape {title}}} \\")
    y += 0.6
    for k in keys:
        v = lambda c, key=k: values[f"{key}.{c}"]
        shares.append(rf"\quad {names[k]} & {v('pairs')} & {v('papers')} & {v('success')} & {v('smaller')} & {v('formula')} & {v('low')}--{v('high')} \\")
        few = "" if int(v("clear_papers").replace("{,}", "")) >= 15 else r"\rlap{$^*$}"
        level = lambda b, key=k: values[f"{key}.bar{b}.share"]
        enough = lambda b, key=k: int(values[f"{key}.bar{b}.clear_papers"].replace("{,}", "")) >= 15
        strict = " & ".join(level(b) if enough(b) else "" for b in ("0.01", "0.005", "0.001"))
        tests.append(rf"\quad {names[k]} & {v('test_pairs')} & {v('test_papers')} & {v('clear')} & {v('clear_papers')} & {v('share')}{few} & {v('interval').replace(' to ', '--')} & {v('p') if not few else v('sign_p')}{few} & {strict} \\")
        many = int(v("papers").replace("{,}", "")) >= 50  # with fewer, the density at the bar is hardly known
        w = lambda c, key=k: values.get(f"{key}{c}", "").replace(" to ", "--")
        ratios = [w(c) if many else "" for c in (".ratio_selection", ".ratio_true", ".ratio_true_interval", ".bar0.01.ratio_true")]
        cells = [w(".papers"), w(".ratio"), *ratios, *(w(c) if not few else "" for c in (".factor", ".factor_interval"))]
        sizes.append(rf"\quad {names[k]} & " + " & ".join(cells) + r" \\")
        a = r[(r.name == {b: a for a, b in KEYS.items()}[k]) & (r.weight == "paper") & (r.bar == 0.05)].iloc[0]
        y += 1
        means = extra.loc[a["name"]]
        figure.append([round(y, 2), int(bool(few)), *(100 * a[["all_smaller", "all_low", "all_high", "all_formula", "test_share", "test_low", "test_high"]]),
                       *means[["observed_ratio", "observed_ratio_low", "observed_ratio_high"]],
                       *(means[["selection_ratio", "selection_ratio_low", "selection_ratio_high"]] if many else [np.nan] * 3)])
f = pd.DataFrame(figure, columns=["y", "few", "smaller", "low", "high", "formula", "share", "share_low", "share_high", "ratio", "ratio_low", "ratio_high",
                                  "selection", "selection_low", "selection_high"])
f.to_csv(DATA / "figure.tsv", sep="\t", index=False, float_format="%.4g", na_rep="nan")
values["figure.ticks"] = ",".join(f"{v:g}" for v in f.y)
values["figure.labels"] = ",".join("{" + names[k] + "}" for _, keys in GROUPS for k in keys)
for k, rows in (("shares", shares), ("tests", tests), ("sizes", sizes)):
    values[f"rows.{k}"] = "\n  ".join(rows)
values["rows.simulations"] = "\n  ".join(
    " & ".join([title, *(values[f"{k}.{c}"] for c in ("share", "factor", "observed_ratio", "selection_ratio", "mean_factor"))]) + r" \\" for k, title in WORLDS)

used = set(re.findall(r"\\(?:val|pct)\{([^}#]+)\}", (HERE.parent / "paper.tex").read_text()))
if used - set(values) - {"x"}:
    raise SystemExit(f"paper.tex uses numbers that do not exist: {sorted(used - set(values))}")
with open(HERE.parent / "numbers.tex", "w") as out:
    out.write("% Written by code/latex.py. Do not edit.\n\\makeatletter\n")
    for k in sorted(used & set(values)):
        out.write(f"\\@namedef{{val@{k}}}{{{values[k]}}}\n")
    out.write("\\makeatother\n")
