"""Writes ../numbers.tex and ../data/figure.tsv from ../data/results.csv and ../data/extra.csv."""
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
}
TITLES = {"pooled": "The last three together", "social": "Social sciences (2018)", "observatory": "Metascience Observatory", "trials": "Clinical trials (Cochrane)",
          "ecology": "Ecology and evolution"}
GROUPS = [("Deliberate replications, unseen", ["genetics", "fred", "score", "observatory", "pooled"]), ("Follow-up studies, unseen", ["trials", "ecology"]),
          ("Replication projects, seen", ["psychology", "economics", "social", "philosophy", "cancer"])]


def percent(x, digits=0):
    return f"{100 * x:.{digits}f}"


def p_value(p):
    return "" if np.isnan(p) else f"{p:.4f}" if p < 0.001 else f"{p:.3f}" if p < 0.2 else f"{p:.2f}"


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
            values[f"{key}.{c}"] = percent(k["all_" + c])
        values[f"{key}.above"], values[f"{key}.above_se"] = percent(k.all_above), percent(k.all_above_se)
        values[f"{key}.test_pairs"] = thousands(k.test_pairs)
        values[f"{key}.p"], values[f"{key}.sign_p"], values[f"{key}.sign_papers"] = p_value(k.test_p), p_value(k.test_exact), str(int(k.test_exact_papers))
    at = "" if bar == 0.05 else f".bar{bar:g}"
    values[f"{key}{at}.clear"], values[f"{key}{at}.clear_papers"] = thousands(k.test_clear), thousands(k.test_clear_papers)
    values[f"{key}{at}.share"] = percent(k.test_share)
    values[f"{key}{at}.interval"] = f"{percent(k.test_low)} to {percent(k.test_high)}"
for name, k in extra.iterrows():
    key = KEYS[name]
    values[f"{key}.observed_ratio"] = f"{k.observed_ratio:.2f}"
    if not np.isnan(k.factor):
        values[f"{key}.perfect_ratio"] = f"{k.observed_ratio / k.factor:.2f}"
        values[f"{key}.factor"], values[f"{key}.factor_interval"] = f"{k.factor:.2f}", f"{k.factor_low:.2f} to {k.factor_high:.2f}"
    values[f"{key}.successes"], values[f"{key}.successes_smaller"], values[f"{key}.success_papers"] = (thousands(k[c]) for c in ("all_successes", "all_smaller", "all_success_papers"))
    values[f"{key}.at_most"], values[f"{key}.worst_p"] = percent(k.expected_at_most), p_value(k.worst_p)
    values[f"{key}.without_one"] = f"{percent(k.share_without_one_low)} to {percent(k.share_without_one_high)}" if k.share_without_one_low == k.share_without_one_low else ""
values["trials.share_precise"] = percent(r[(r.name == "Clinical trials") & (r.weight == "paper") & (r.bar == 0.05)].test_share.iloc[0], 1)

# Holm's correction for the four tests of the plan
main = r[(r.weight == "paper") & (r.bar == 0.05)].set_index("name").test_p[["Genetics", "Replication Database", "SCORE", "Observatory"]].sort_values()
holm = np.minimum(np.maximum.accumulate(main.to_numpy() * np.arange(4, 0, -1)), 1)
values |= {f"{KEYS[n]}.holm": p_value(p) for n, p in zip(main.index, holm)}

names = {v: TITLES.get(v, k) for k, v in KEYS.items()}
shares, tests, figure, y = [], [], [], 0
for title, keys in GROUPS:
    for rows, columns in ((shares, 6), (tests, 8)):
        rows.append(rf"\multicolumn{{{columns + 1}}}{{@{{}}l}}{{\itshape {title}}} \\")
    y += 0.6
    for k in keys:
        v = lambda c, key=k: values[f"{key}.{c}"]
        shares.append(rf"\quad {names[k]} & {v('pairs')} & {v('papers')} & {v('success')} & {v('smaller')} & {v('formula')} & {v('low')}--{v('high')} \\")
        few = "" if int(v("clear_papers").replace("{,}", "")) >= 15 else r"$^*$"
        level = lambda b, key=k: values[f"{key}.bar{b}.share"]
        enough = lambda b, key=k: int(values[f"{key}.bar{b}.clear_papers"].replace("{,}", "")) >= 15
        strict = " & ".join(level(b) if enough(b) else "" for b in ("0.01", "0.005", "0.001"))
        tests.append(rf"\quad {names[k]} & {v('clear')} & {v('clear_papers')} & {v('share')}{few} & {v('interval').replace(' to ', '--')} & {v('p') if not few else v('sign_p')}{few} & {strict} \\")
        a = r[(r.name == {b: a for a, b in KEYS.items()}[k]) & (r.weight == "paper") & (r.bar == 0.05)].iloc[0]
        y += 1
        figure.append([round(y, 2), a.all_smaller, a.all_low, a.all_high, a.all_formula, a.test_share, a.test_low, a.test_high, int(bool(few))])
columns = ["y", "smaller", "low", "high", "formula", "share", "share_low", "share_high", "few"]
f = pd.DataFrame(figure, columns=columns)
f[columns[1:-1]] *= 100
f.to_csv(DATA / "figure.tsv", sep="\t", index=False, float_format="%.4g")
values["figure.ticks"] = ",".join(f"{v:g}" for v in f.y)
values["figure.labels"] = ",".join("{" + names[k] + "}" for _, keys in GROUPS for k in keys)
values["rows.shares"], values["rows.tests"] = "\n  ".join(shares), "\n  ".join(tests)

with open(HERE.parent / "numbers.tex", "w") as out:
    out.write("% Written by code/latex.py. Do not edit.\n\\makeatletter\n")
    for k in sorted(values):
        out.write(f"\\@namedef{{val@{k}}}{{{values[k]}}}\n")
    out.write("\\makeatother\n")
