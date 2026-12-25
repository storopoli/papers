#!/usr/bin/env bash
# Clone the dependencies of one Lean project and build Mathlib's cache tool.
# Usage: fetch-lean-deps.sh <project dir> <version, e.g. v4.37.1>
# If the project pins another version, this moves the pin (in the working tree only).
set -euo pipefail

project=${1:?usage: fetch-lean-deps.sh <project dir> <version>}
version=${2:?usage: fetch-lean-deps.sh <project dir> <version>}
cd "$project"

toolchain=leanprover/lean4:$version
if [[ $(<lean-toolchain) != "$toolchain" ]]; then
  echo "::warning file=$project/lean-toolchain::Pinned to $(<lean-toolchain), checked with $toolchain"
  echo "$toolchain" >lean-toolchain
  sed -i -E "s/^rev = \"v4\.[^\"]*\"/rev = \"$version\"/" lakefile.toml
  # Otherwise the update also downloads all of Mathlib's compiled files.
  MATHLIB_NO_CACHE_ON_UPDATE=1 lake update mathlib
fi

lake build mathlib/cache
