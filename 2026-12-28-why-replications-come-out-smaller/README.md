# How often should a replication come out smaller?

- `paper.tex`, `refs.bib`, `numbers.tex`: the paper. The numbers and tables come from the analysis.
- `code/ANALYSIS.md`: the analysis plan, committed in be867f1 before the data were opened, and the list of
  later changes.
- `code/`: the analysis in Python.
- `data/`: the data that we may share, and the results.
- `Replications/`: Lean proofs. Its README says what is proved.

## Running the analysis

It needs Python 3 with NumPy, SciPy, pandas and rdata.

```sh
cd code
./fetch.sh                 # downloads the other sources (22 MB) and checks them
python3 analysis.py        # writes data/results.csv, about 20 seconds (a minute more the first time)
python3 extra.py           # writes data/extra.csv, about 40 seconds
python3 latex.py           # writes numbers.tex and data/figure.tsv
python3 check_method.py    # tests the method on simulated pairs, about a minute
```

`method.py` has the shares, the range and the test. `sources.py` turns every source into the same table.

## Data

| File | Source | Licence |
|---|---|---|
| `data/score-table-s6.csv` | Table S6 of Tyner et al. (2026), doi:10.1038/s41586-025-10078-y | CC BY 4.0 |
| `data/observatory-2026-11-05.csv` | [Metascience Observatory](https://metascienceobservatory.org/replications-database), version of November 5, 2026, the columns that we use | CC BY 4.0 |

`fetch.sh` downloads the rest from the original places: the FORRT Replication Database, Palmer and Pe'er
(2017), BEAR, the R package ReplicationSuccess, and the cancer biology data prepared by M. B. Mathur. We do
not store copies, because the licences of some of them are not stated.
