#!/usr/bin/env bash
# Downloads the data that is not stored in ../data into ./raw (20 MB) and checks that it is the version we used.
# Needs curl, tar and sha256sum.
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p raw/gwas

# get <name> <SHA-256 sum> <address> [other addresses to try]
get() {
  local name=$1 sum=$2
  shift 2
  if [[ ! -f raw/$name ]]; then
    for url in "$@"; do
      curl -fsSL --retry 3 -o "raw/$name.part" "$url" && break
    done
    mv "raw/$name.part" "raw/$name"
  fi
  if ! sha256sum --check --status <<<"$sum  raw/$name"; then
    echo "raw/$name is not the version that the paper uses. Delete it to download it again." >&2
    echo "If that does not help, $1 now has another version." >&2
    exit 1
  fi
}

# FORRT Replication Database, version 2026.11.2 (CC BY 4.0)
get fred.csv 134b99bb98bb41ff72fdaf43e79dde2097e18f33d0b5d621042c589b81735a40 \
  https://zenodo.org/api/records/24475962/files/fred.csv/content
# Palmer and Pe'er (2017), S1 Dataset (CC BY 4.0)
get genetics.tgz 01f2cff2d0b2024717b13176cfcc8ce277f76fd45ea48f7b2b67357f553f818b \
  "https://journals.plos.org/plosgenetics/article/file?type=supplementary&id=10.1371/journal.pgen.1006916.s013"
# BEAR, release v3, and its file with the SCORE replications
get BEAR.rds dde63b16eed32879eacaa3f406e11ffcfd09cc4d1c6a38fe75e52a457b77565e \
  https://github.com/wwiecek/BEAR/releases/download/v3/BEAR.rds
get SCORE_replications.rds 040270631bb4e28f97b5154020def65d7d5ef516484962727ff745fa0185ad4e \
  https://raw.githubusercontent.com/wwiecek/BEAR/7c85b4c8d473ee09eb781519712dd2435241875a/replications/data/SCORE_replications.rds
# R package ReplicationSuccess 1.3.3 (GPL), with four replication projects. CRAN moves old versions to the archive.
get ReplicationSuccess.tar.gz a019ec9b209850ba4b91bbef2529961696e53943d320bb2d6cf677abea7986ef \
  https://cran.r-project.org/src/contrib/ReplicationSuccess_1.3.3.tar.gz \
  https://cran.r-project.org/src/contrib/Archive/ReplicationSuccess/ReplicationSuccess_1.3.3.tar.gz
# Reproducibility Project: Cancer Biology, prepared by M. B. Mathur
get cancer.csv b4d9d9909f904b68be219fa37df37a3b3d669073d3b09a29b2bb2fdce46af5c4 \
  "https://raw.githubusercontent.com/mayamathur/rpcb/a1e0c632186a659172009fd949e5c583aa8ea539/Prepped%20data/prepped_outcome_level_data_pw_metrics.csv"

tar -xzf raw/genetics.tgz -C raw/gwas
tar -xzf raw/ReplicationSuccess.tar.gz -C raw --strip-components=2 ReplicationSuccess/data/RProjects.rda
