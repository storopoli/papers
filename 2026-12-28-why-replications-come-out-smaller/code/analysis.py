"""Runs the analysis that ANALYSIS.md describes and writes ../data/results.csv.
`python3 analysis.py --counts` prints only the numbers of pairs, never which effect is smaller."""
import sys

COUNTS = "--counts" in sys.argv
sys.argv = [a for a in sys.argv if a != "--counts"]

import numpy as np
import pandas as pd
from scipy.stats import norm

import method as m
import sources as s

BARS = (0.05, 0.01, 0.005, 0.001)


def groups():
    """Name, kind and pairs of every table that is analysed, the main ones first."""
    g, f, c, o = s.genetics(), s.database(), s.score(), s.observatory()
    f_all, o_all = f, o
    f, o = f[f.signed], o[o.signed]  # effect sizes that show the direction, in both studies
    main = pd.concat([f, c, o])
    yield "Genetics", "unseen", g
    yield "Replication Database", "unseen", f
    yield "SCORE", "unseen", c
    yield "Observatory", "unseen", o
    yield "Social and medical sciences, pooled", "unseen, pooled", main
    yield "Clinical trials", "follow-up", (t := s.trials())
    yield "Ecology", "follow-up", (e := s.ecology())
    for name, d in s.projects().groupby("source"):
        yield name, "seen", d
    yield "Cancer biology (2021)", "seen", s.cancer()
    # Checks
    yield "Genetics, grouped by paper", "check", g.assign(paper=g.study)
    yield "Replication Database, same kind of effect size", "check", f[f.same_type]
    yield "Replication Database, with unsigned effect sizes", "check", f_all
    yield "Observatory, with unsigned effect sizes", "check", o_all
    yield "SCORE, sizes of Table S6", "check", s.score_sizes()
    yield "SCORE, new data", "check", c[c.new_data]
    yield "SCORE, secondary data", "check", c[~c.new_data]
    yield "Observatory, checked by a person", "check", o[o.checked]
    yield "Observatory, extracted by AI", "check", o[~o.checked]
    yield "Clinical trials, mean differences", "check", t[t.smd]
    yield "Clinical trials, binary outcomes", "check", t[~t.smd]
    yield "Ecology, mean differences", "check", e[e.smd]
    yield "Ecology, ratios and correlations", "check", e[~e.smd]


def counts():
    for name, kind, d in groups():
        k = m.significant(d)
        u = k[k.sy <= k.sx * (1 + 1e-9)]
        clear = u[(u.y >= u.bar * u.sx) & u.known]
        print(f"{name:48}{kind:16} pairs {len(d):5} original significant {len(k):5} papers {k.paper.nunique():5} | "
              f"replicated {(k.known & (k.y >= m.Z * k.sy)).sum():5} | at least as precise {len(u):5}, papers {u.paper.nunique():5}, "
              f"above the bar {len(clear):4}, papers {clear.paper.nunique():4} | direction unknown {(~k.known).sum():4}")


def main():
    rows = []
    for name, kind, d in groups():
        for weight in ("paper", "pair"):
            a = m.shares(d, by_pair=weight == "pair")
            for p in BARS:
                if name.startswith("Genetics"):  # every paper has its own bar: make it 10, 100 and 1000 times stricter
                    k = m.significant(d)
                    level = 2 * norm.sf(k.bar) * {0.05: 1, 0.01: 0.1, 0.005: 0.01, 0.001: 0.001}[p]
                    t = m.test_successes(k.assign(bar=norm.isf(level / 2)), by_pair=weight == "pair")
                else:
                    t = m.test_successes(d, bar=norm.isf(p / 2), by_pair=weight == "pair")
                row = dict(name=name, kind=kind, weight=weight, bar=p)
                row |= {"all_" + k: v for k, v in a.items()} | {"test_" + k: v for k, v in t.items()}
                rows.append(row)
    r = pd.DataFrame(rows)
    r.to_csv(s.HERE.parent / "data" / "results.csv", index=False, float_format="%.6g")
    pd.set_option("display.width", 250, "display.max_columns", 50, "display.max_rows", 500)
    q = r[r.bar == 0.05]
    print(q[["name", "weight", "all_pairs", "all_papers", "all_success", "all_smaller", "all_formula", "all_low", "all_high", "all_above", "all_above_se"]].round(3).to_string(index=False))
    print(r[["name", "weight", "bar", "test_pairs", "test_clear", "test_clear_papers", "test_share", "test_low", "test_high", "test_p", "test_exact", "test_exact_papers"]].round(4).to_string(index=False))


if __name__ == "__main__":
    counts() if COUNTS else main()
