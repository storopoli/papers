"""Reads every source into the table of pairs that method.py describes. The files come from fetch.sh.
ANALYSIS.md gives the reason for each rule."""
import glob
import re
import warnings
from functools import cache
from pathlib import Path

import numpy as np
import pandas as pd
import rdata
from scipy.stats import norm

warnings.filterwarnings("ignore", module="rdata")
HERE = Path(__file__).resolve().parent
RAW = HERE / "raw"
Z = norm.isf(0.025)


def table(source, paper, x, sx, y, sy, bar=Z, known=True, **extra):
    """Signs the original positive, turns the replication with it, and drops incomplete pairs."""
    d = pd.DataFrame(dict(source=source, paper=np.asarray(paper).astype(str), x=np.asarray(x, float), sx=np.asarray(sx, float),
                          y=np.asarray(y, float), sy=np.asarray(sy, float), bar=bar, known=known, **extra))
    sign = np.where(d.x < 0, -1, 1)
    d["x"], d["y"] = d.x * sign, np.where(d.known, d.y * sign, d.y.abs())
    ok = np.isfinite(d[["x", "sx", "y", "sy"]]).all(axis=1) & (d.sx > 0) & (d.sy > 0) & (d.x > 0)
    return d[ok].reset_index(drop=True)


def fisher(r, n):
    """Fisher's z of a correlation and its standard error."""
    r, n = np.asarray(r, float), np.asarray(n, float)
    ok = (np.abs(r) < 0.999) & (n > 4)
    return np.arctanh(np.where(ok, r, np.nan)), 1 / np.sqrt(np.where(ok, n - 3, np.nan))


def stable(d, se):
    """The transformation of a standardized mean difference whose standard error does not depend on the
    effect (for two groups of equal size)."""
    d, se = np.asarray(d, float), np.asarray(se, float)
    return np.sqrt(8) * np.arcsinh(d / np.sqrt(8)), se / np.sqrt(1 + d**2 / 8)


def by_size(sx, sy, nx, ny):
    """Standard errors whose ratio depends only on the sample sizes: the geometric mean of the two unit
    standard deviations, divided by the root of each sample size."""
    unit = np.sqrt(sx * np.sqrt(nx) * sy * np.sqrt(ny))
    return unit / np.sqrt(nx), unit / np.sqrt(ny)


def doi(s):
    return s.astype(str).str.lower().str.replace(r"^https?://(dx\.)?doi\.org/", "", regex=True).str.strip()


def links(s):
    """The set of DOIs and web addresses in a column, written in one way."""
    return set(doi(s.dropna()).str.replace(r"^https?://(www\.)?", "", regex=True).str.rstrip("/"))


# Deliberate replications, not looked at before the rules were fixed ---------------------------------

def genetics():
    """Palmer and Pe'er (2017): variants found in one sample and tested again in another. The variants
    are nearly independent, so each is its own group. The paper is kept for a check."""
    names = ["bd", "sd", "nd", "fd", "br", "sr", "nr", "fr", "mean", "p", "rsid", "chr", "pos", "var", "tag"]
    parts = []
    for f in sorted(glob.glob(str(RAW / "gwas" / "*_filtered_upbuilt.csv"))):
        x = pd.read_csv(f, sep=r"\s+", header=0).iloc[:, :15]
        x.columns = names
        parts.append(x.assign(paper=Path(f).name.split("_")[0]))
    g = pd.concat(parts)
    g = g[g.paper != "18239089"]  # two of its pairs were seen while checking the format of the file
    for c in ("bd", "sd", "br", "sr", "p"):
        g[c] = pd.to_numeric(g[c], errors="coerce")
    g = g[g.p.between(0, 1, inclusive="neither")]
    return table("Genetics", np.arange(len(g)), g.bd, g.sd, g.br, g.sr, bar=norm.isf(g.p.to_numpy() / 2), study=g.paper.to_numpy())


NUMBER = r"(-?\d*\.?\d+(?:e-?\d+)?)"
UNSIGNED = {"etasq (partial)", "etasq", "partial etasq", "partial eta squared", "r-squared"}
RATIOS = {"or", "odds ratio", "hr", "rr"}  # odds, hazard and risk ratios


def to_r(value, kind, n):
    """Effect size of the Replication Database as a correlation, and whether it has a sign."""
    kind, s = str(kind).lower().strip(), str(value).replace("−", "-").strip()
    if kind == "test statistic":
        if m := re.match(r"\s*t\s*\(\s*([\d.]+)\s*\)\s*=\s*" + NUMBER, s):
            df, x = float(m[1]), float(m[2])
            return x / np.sqrt(x * x + df), True
        if m := re.match(r"\s*F\s*\(\s*1\s*,\s*([\d.]+)\s*\)\s*=\s*" + NUMBER, s):
            df, x = float(m[1]), float(m[2])
            return np.sqrt(x / (x + df)), False
        if m := re.match(r"\s*(?:x2|χ2|chi2|X\^2)\s*\(\s*1\s*(?:,\s*N?\s*=?\s*(\d+))?\s*\)\s*=\s*" + NUMBER, s, re.I):
            n = float(m[1]) if m[1] else n
            return (np.sqrt(min(float(m[2]) / n, 1)) if n else np.nan), False
        if (m := re.match(r"\s*z\s*=\s*" + NUMBER, s, re.I)) and n:
            return float(m[1]) / np.sqrt(n), True
        return np.nan, False
    try:
        x = float(s)
    except ValueError:
        return np.nan, False
    if kind in ("d", "cohen's d", "hedges' g", "dz", "g"):
        return x / np.sqrt(x * x + 4), True
    if kind in ("r", "phi", "partial r", "partial correlation", "semipartial correlation", "beta (std)"):
        return x, True
    if kind in ("or", "odds ratio") and x > 0:
        d = np.log(x) * np.sqrt(3) / np.pi
        return d / np.sqrt(d * d + 4), True
    if kind in UNSIGNED and 0 <= x < 1:
        return np.sqrt(x), False
    if kind.startswith("cohen's f^2") and x >= 0:
        return np.sqrt(x / (1 + x)), False
    return np.nan, False


def direction(ro, so, rr, sr, success):
    """Turns the replication to the original where the database shows the direction. A replication that its
    authors call successful has the direction of the original. Returns r of the replication and `known`."""
    same = np.where(so & sr, np.sign(ro) == np.sign(rr), False) | success
    known = (so & sr) | success
    return np.where(known, np.where(same, 1, -1) * np.sign(ro) * np.abs(rr), np.abs(rr)), known


SEEN = ["Open Science Collaboration (2015)", "Cova", "Camerer, C. F., Dreber, A., Holz", "Camerer, C. F., Dreber, A., Fors"]
SEEN_IDS = r"^(?:osc2015|39xuw$)"  # replications of these projects that the database lists under their own reports
SEEN_REPORTS = {"10.1007/s13164-018-0400-9"}  # Cova et al.
REANALYSES = ["soscisubmission93"]  # the data of the original study, analysed again
# Replications in the Observatory (original, replication) whose report the Replication Database lists under another link
OTHER_LINKS = {("10.1016/j.jesp.2004.07.001", "10.1371/journal.pone.0042510"), ("10.1016/j.jesp.2011.11.012", "10.2307/jj.14491559.18"),
               ("10.1016/j.jesp.2009.05.003", "10.1016/j.jesp.2014.04.014")}


@cache
def fred_file():
    d = pd.read_csv(RAW / "fred.csv", low_memory=False)
    d["orig"] = doi(d.doi_o)
    for a in "or":
        r = [to_r(v, t, n) if pd.isna(k) else (np.nan, False)
             for v, t, n, k in zip(d["es_value_" + a], d["es_type_" + a], d["n_" + a], d["es_not_convertible_" + a])]
        d["r" + a], d["s" + a] = [k[0] for k in r], [k[1] for k in r]
    return d


@cache
def score_file():
    return rdata.read_rds(RAW / "SCORE_replications.rds")


def database():
    """FORRT Replication Database (FReD), without the projects whose results were known, and without SCORE."""
    d = fred_file()
    seen = d.effect_uid.astype(str).str.startswith("score") | d.ref_r.astype(str).apply(lambda r: any(k in r for k in SEEN))
    seen |= d.fred_id.astype(str).str.contains(SEEN_IDS)
    d = d[~seen & ~d.fred_id.isin(REANALYSES) & ~d.orig.isin(set(doi(score_file().doi_study)))]
    y, known = direction(d.ro, d.so, d.rr, d.sr, d.reported_success.eq("successful"))
    x, sx = fisher(d.ro, d.n_o)
    y, sy = fisher(y, d.n_r)
    kind = [d[c].fillna("").str.lower().str.strip() for c in ("es_type_o", "es_type_r")]
    same = (kind[0] == kind[1]).to_numpy()
    coded = np.where(d.so & d.sr, np.arctanh(np.clip(d.rr * np.sign(d.ro), -0.999, 0.999)), np.nan)
    report = doi(d.doi_r).where(d.doi_r.notna(), doi(d.url_r)).to_numpy()
    return table("Replication Database", d.orig, x, sx, y, sy, known=known, signed=(d.so & d.sr).to_numpy(), same_type=same,
                 ratio=(kind[0].isin(RATIOS) | kind[1].isin(RATIOS)).to_numpy(), report=report, coded=coded)


def score():
    """SCORE: correlations with standard errors, from BEAR."""
    d = score_file()
    o, r = (d[d.source == k].set_index("claim_id") for k in ("original", "replication"))
    r = r.loc[o.index]
    o, r = o.astype({"b": float}), r.astype({"b": float})
    (x, sx), (y, sy) = ((np.where(k.b.abs() < 0.999, k.b, np.nan), k.se.astype(float).to_numpy()) for k in (o, r))
    with np.errstate(invalid="ignore"):  # missing standard errors
        sx, sy = sx / (1 - x**2), sy / (1 - y**2)
    return table("SCORE", o.paper_id, np.arctanh(x), sx, np.arctanh(y), sy, new_data=(r.replication_type == "new data").to_numpy())


def score_sizes():
    """SCORE again, with the correlations and sample sizes printed in Table S6 of the paper."""
    d = pd.read_csv(HERE.parent / "data" / "score-table-s6.csv")
    x, sx = fisher(d.r_original, d.n_original)
    y, sy = fisher(d.r_replication, d.n_replication)
    return table("SCORE, sizes of Table S6", d.paper_doi, x, sx, y, sy)


def observatory(overlap="report"):
    """Metascience Observatory: the replications that are in none of the other sources. It has imported parts of
    the Replication Database, and lists some of its replications under another link. `overlap` says what is
    left out: "report", every replication whose report is in the Replication Database; "pair", only pairs that are
    there, by their label or by their numbers; "plan", the rule of the first run, which compared DOIs only."""
    d = pd.read_csv(HERE.parent / "data" / "observatory-2026-11-05.csv", low_memory=False)
    d["orig"], d["repl"] = doi(d.original_url), doi(d.replication_url)
    f = fred_file()
    seen = d.replication_initiative_tag.isin(["RP:CB", "RP:P", "socsci_2026", "SSRP", "ExECON", "XPHIR"]) | d.repl.isin(SEEN_REPORTS)
    out = set(doi(score_file().doi_study)) | set(d[seen].orig)
    known_pairs = set(zip(f.orig, doi(f.doi_r)))
    d = d[~seen & ~d.orig.isin(out) & d.replication_type.ne("conceptual") & np.array([k not in known_pairs for k in zip(d.orig, d.repl)])]
    num = lambda c: pd.to_numeric(d[c], errors="coerce").to_numpy()
    if overlap != "plan":
        d = d[d.replication_initiative_tag.ne("3ie")]  # these analyse the data of the original study again
        d = d[~d.source.astype(str).str.startswith("FORRT FReD")]
        there = f[["ro", "rr", "n_o", "n_r"]].abs().dropna().to_numpy(float)
        here = np.abs(np.column_stack([num("original_es_r"), num("replication_es_r"), num("original_n"), num("replication_n")]))
        d = d[[not np.any(np.all(np.abs(there - k) <= (0.02, 0.02, 1, 1), axis=1)) for k in here]]
        if overlap == "report":
            reports = links(f.doi_r) | links(f.url_r)
            d = d[[not links(pd.Series([k])) & reports for k in d.replication_url] & np.array([k not in OTHER_LINKS for k in zip(d.orig, d.repl)])]
        d = d.drop_duplicates(["orig", "original_es_r", "replication_es_r", "original_n", "replication_n"])
    d = d.drop_duplicates(["orig", "repl", "original_es_r", "replication_es_r", "original_n", "replication_n"])
    ro, rr = num("original_es_r"), num("replication_es_r")
    kind = [d[c].fillna("").str.lower().str.strip() for c in ("original_es_type", "replication_es_type")]
    so, sr = (~k.isin(UNSIGNED | {"test statistic", ""}).to_numpy() for k in kind)
    y, known = direction(ro, so, rr, sr, d.result.eq("success").to_numpy())
    x, sx = fisher(ro, num("original_n"))
    y, sy = fisher(y, num("replication_n"))
    paper = d.orig.where(d.original_url.notna(), "replicated in " + d.repl)
    return table("Observatory", paper, x, sx, y, sy, known=known, signed=so & sr, checked=d.validated.eq("yes").to_numpy(),
                 ratio=(kind[0].isin(RATIOS) | kind[1].isin(RATIOS)).to_numpy(), report=d.repl.to_numpy())


# Follow-up studies from meta-analyses, not looked at before the rules were fixed --------------------

def follow_up(d, rng=None, shuffle=False):
    """The first significant study of a meta-analysis and the next later study in it. Studies of the same year
    are in the order of their names, or in random order if a generator `rng` is given. With `shuffle` the
    years are also permuted among the studies of each meta-analysis."""
    d = d[d.year.notna() & (d.se > 0) & np.isfinite(d.b) & d.studyid.notna() & d.metaid.notna()].copy()
    d["z"] = d.b / d.se
    key = ["dataset", "metaid"]
    d = d.sort_values([*key, "year", "studyid"], kind="stable").drop_duplicates([*key, "studyid"])
    if rng is not None:
        d["draw"] = rng.random(len(d))
        d = d.sort_values([*key, "draw"])
        if shuffle:  # the rows are in random order now, so the sorted years are dealt out at random
            d["year"] = d.sort_values([*key, "year"]).year.to_numpy()
            d["draw"] = rng.random(len(d))
        d = d.sort_values([*key, "year", "draw"])
    first = d[d.z.abs() >= Z].drop_duplicates(key)
    m = first.merge(d, on=key, suffixes=("", "_2"))
    return m[m.year_2 > m.year].drop_duplicates(key)


@cache
def bear():
    small = RAW / "bear.csv"  # reading the R file takes a minute, so the part we need is kept
    if not small.exists():
        d = rdata.read_rds(RAW / "BEAR.rds")
        d[d.dataset.isin(["Cochrane", "CostelloFox", "Yang"])].to_csv(small, index=False)
    d = pd.read_csv(small, low_memory=False, dtype={"metaid": str, "studyid": str})
    for c in ("dataset", "metaid", "studyid", "measure", "effect_scale"):
        d[c] = d[c].astype(object).where(d[c].notna(), None)
    for c in ("b", "se", "year", "ss"):
        d[c] = d[c].astype(float)
    return d


def trials(rng=None, shuffle=False):
    """Cochrane reviews of clinical trials. `own` is the standard error of the original before `by_size`."""
    m = follow_up(bear().query("dataset == 'Cochrane' and ss > 3"), rng, shuffle)
    smd = m.measure.eq("smd").to_numpy()
    (x, sx), (y, sy) = ((np.where(smd, a, b), np.where(smd, sa, sb)) for b, sb in ((m.b, m.se), (m.b_2, m.se_2)) for a, sa in [stable(b, sb)])
    own = sx
    sx, sy = by_size(sx, sy, m.ss.to_numpy(), m.ss_2.to_numpy())
    return table("Clinical trials", m.metaid, x, sx, y, sy, smd=smd, own=own, year=m.year.to_numpy())


def ecology(rng=None, shuffle=False):
    """Meta-analyses in ecology and evolution (Costello and Fox 2022; Yang et al. 2023)."""
    d = bear().query("dataset != 'Cochrane'")
    m = follow_up(d[d.effect_scale.isin(["smd", "fisher_z", "log"]) & d.measure.isin(["smd", "correlation", "response_ratio"])], rng, shuffle)
    m = m[~pd.DataFrame(dict(a=(m.b / m.se).round(3).abs(), b=(m.b_2 / m.se_2).round(3).abs())).duplicated().to_numpy()]
    smd = m.measure.eq("smd").to_numpy()
    (x, sx), (y, sy) = ((np.where(smd, a, b), np.where(smd, sa, sb)) for b, sb in ((m.b, m.se), (m.b_2, m.se_2)) for a, sa in [stable(b, sb)])
    return table("Ecology", m.dataset + " " + m.metaid.astype(str), x, sx, y, sy, smd=smd)


# Projects whose results were known ------------------------------------------------------------------

def projects():
    """Psychology, economics, social sciences and philosophy, from the R package ReplicationSuccess."""
    d = rdata.read_rda(RAW / "RProjects.rda")["RProjects"]
    num = lambda c: d[c].astype(float).to_numpy()
    names = {"Psychology": "Psychology (2015)", "Experimental Economics": "Economics (2016)",
             "Social Sciences": "Social sciences (2018)", "Experimental Philosophy": "Philosophy (2018)"}
    return table(d.project.astype(str).map(names).to_numpy(), d.project.astype(str) + " " + d.study.astype(str), num("fiso"), num("se_fiso"), num("fisr"), num("se_fisr"))


def cancer():
    """Reproducibility Project: Cancer Biology, standardized mean differences."""
    d = pd.read_csv(RAW / "cancer.csv")
    x, sx = stable(d.origES3, d.origSE3)
    y, sy = stable(d.repES3, d.repSE3)
    own = sx
    sx, sy = by_size(sx, sy, d.origN.to_numpy(float), d.repN.to_numpy(float))
    return table("Cancer biology (2021)", d.pID, x, sx, y, sy, own=own)
