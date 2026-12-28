#!/usr/bin/env bash
# Downloads the data that is not stored in ../data into ./raw (22 MB) and checks that it is the version we used.
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p raw/gwas
get() { [[ -f raw/$1 ]] || curl -fsSL --retry 3 -o "raw/$1" "$2"; }

# FORRT Replication Database, version 2026.11.2 (CC BY 4.0)
get fred.csv https://zenodo.org/api/records/24475962/files/fred.csv/content
# Palmer and Pe'er (2017), S1 Dataset (CC BY 4.0)
get genetics.tgz "https://journals.plos.org/plosgenetics/article/file?type=supplementary&id=10.1371/journal.pgen.1006916.s013"
# BEAR, release v3, and its file with the SCORE replications
get BEAR.rds https://github.com/wwiecek/BEAR/releases/download/v3/BEAR.rds
get SCORE_replications.rds https://raw.githubusercontent.com/wwiecek/BEAR/7c85b4c8d473ee09eb781519712dd2435241875a/replications/data/SCORE_replications.rds
# R package ReplicationSuccess (GPL), with four replication projects
get ReplicationSuccess.tar.gz https://cran.r-project.org/src/contrib/ReplicationSuccess_1.3.3.tar.gz
# Reproducibility Project: Cancer Biology, prepared by M. B. Mathur
get cancer.csv "https://raw.githubusercontent.com/mayamathur/rpcb/a1e0c632186a659172009fd949e5c583aa8ea539/Prepped%20data/prepped_outcome_level_data_pw_metrics.csv"

sha256sum --check <<'SUMS'
134b99bb98bb41ff72fdaf43e79dde2097e18f33d0b5d621042c589b81735a40  raw/fred.csv
01f2cff2d0b2024717b13176cfcc8ce277f76fd45ea48f7b2b67357f553f818b  raw/genetics.tgz
dde63b16eed32879eacaa3f406e11ffcfd09cc4d1c6a38fe75e52a457b77565e  raw/BEAR.rds
040270631bb4e28f97b5154020def65d7d5ef516484962727ff745fa0185ad4e  raw/SCORE_replications.rds
a019ec9b209850ba4b91bbef2529961696e53943d320bb2d6cf677abea7986ef  raw/ReplicationSuccess.tar.gz
b4d9d9909f904b68be219fa37df37a3b3d669073d3b09a29b2bb2fdce46af5c4  raw/cancer.csv
SUMS
tar -xzf raw/genetics.tgz -C raw/gwas
tar -xzf raw/ReplicationSuccess.tar.gz -C raw --strip-components=2 ReplicationSuccess/data/RProjects.rda
