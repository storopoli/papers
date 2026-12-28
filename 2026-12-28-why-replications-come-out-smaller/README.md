# How often should a replication come out smaller?

- `paper.tex`, `refs.bib`, `numbers.tex`: the paper. The numbers and tables come from the analysis.
- `code/ANALYSIS.md`: the analysis plan, committed in be867f1 before the two estimates of the pairs in the six unseen
  sources were compared, and the list of later changes.
- `code/`: the analysis in Python.
- `data/`: the data that we may share, and the results.
- `Replications/`: Lean proofs. Its README says what is proved.

To compile the paper elsewhere, for example on arXiv, take `paper.tex`, `refs.bib`, `numbers.tex` and
`data/figure.tsv` (in the folder `data`).

## Running the analysis

It needs Python 3.9 or later with the packages in `code/requirements.txt`. We used Python 3.13, NumPy 2.5, SciPy 1.18,
pandas 3.0 and rdata 1.1. The first run of `analysis.py` reads a large R file and needs 3 GB of memory.

```sh
cd code
./fetch.sh                 # downloads the other sources (20 MB) and checks them
python3 analysis.py        # writes data/results.csv, half a minute (a minute more the first time)
python3 extra.py           # writes data/extra.csv, three minutes
python3 check_method.py    # tests the method on simulated pairs, writes data/simulations.csv, two minutes
python3 latex.py           # writes numbers.tex and data/figure.tsv
```

`git diff --exit-code ../data ../numbers.tex` then shows whether the results are the same.

## Using the method on other pairs

`method.py` has the shares, the range and the test. It takes a table with one row per pair; its first lines describe the
columns. `sources.table` builds this table and turns every pair so that the original is positive:

```python
import method, sources

x, sx = sources.fisher(r_original, n_original)        # correlations
y, sy = sources.fisher(r_replication, n_replication)
pairs = sources.table("my field", paper, x, sx, y, sy)
method.shares(pairs)            # all replications: shares, 1 - R/2 and the range
method.test_successes(pairs)    # successful replications: share, interval and p value
```

Do not use the usual standard error of a standardized mean difference, because it grows with the estimate. If both studies
have the same sample size, almost all successful replications then look smaller even if nothing but selection is at work.
`sources.stable` puts mean differences on a scale where this does not happen. Odds ratios that were turned into
correlations have a similar problem if events are rare, and we know no simple remedy.

Both functions assume that the size of the replication was not planned from the estimate of the original. If it was,
`extra.capped(pairs, 5)` gives the share with a cap, and `extra.means(pairs)` how far selection lowers the mean.

## Data

| File | Source | Licence |
|---|---|---|
| `data/score-table-s6.csv` | Table S6 of Tyner et al. (2026), [accepted manuscript](https://repository.essex.ac.uk/42105/), doi:10.1038/s41586-025-10078-y, read from the PDF and matched to the DOIs of the originals | [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) |
| `data/observatory-2026-11-05.csv` | [Metascience Observatory](https://metascienceobservatory.org/replications-database), version of November 5, 2026, all rows and the columns that we use, `source` cut to 100 characters. It includes rows from the FORRT databases and from other replication projects, named in `source` | [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) |

`fetch.sh` downloads the rest from the original places: the FORRT Replication Database, Palmer and Pe'er
(2017), BEAR, the R package ReplicationSuccess, and the cancer biology data prepared by M. B. Mathur. We do
not store copies, because the licences of some of them are not stated.
