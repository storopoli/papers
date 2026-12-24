#!/usr/bin/env bash
# Build one Lean project against a given Lean/Mathlib release and reject any sorry.
# Usage: check-lean.sh <project dir> <version, e.g. v4.37.1>
# If the project pins another version, this moves the pin (in the working tree only).
set -euo pipefail

project=${1:?usage: check-lean.sh <project dir> <version>}
version=${2:?usage: check-lean.sh <project dir> <version>}
scripts=$(cd "$(dirname "$0")" && pwd)
cd "$project"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

toolchain=leanprover/lean4:$version
if [[ $(<lean-toolchain) != "$toolchain" ]]; then
  echo "::warning file=$project/lean-toolchain::Pinned to $(<lean-toolchain), checked with $toolchain"
  echo "$toolchain" >lean-toolchain
  sed -i -E "s/^rev = \"v4\.[^\"]*\"/rev = \"$version\"/" lakefile.toml
  lake update mathlib
fi

# Name every tracked file, so that one the root module forgets to import is still checked.
# Files outside the project's libraries (Axioms.lean) are run on their own afterwards.
modules=() scripts_lean=()
while IFS= read -r file; do
  if grep -qxF "name = \"$(cut -d/ -f1 <<<"${file%.lean}")\"" lakefile.toml; then
    module=${file%.lean}
    modules+=("${module//\//.}")
  else
    scripts_lean+=("$file")
  fi
done < <(git ls-files -- '*.lean')
if [[ ${#modules[@]} -eq 0 ]]; then
  echo "::error file=$project/lakefile.toml::No Lean modules found"
  exit 1
fi

lake exe cache get
lake build "${modules[@]/#/+}" 2>&1 | tee "$tmp/log"
for file in "${scripts_lean[@]}"; do
  lake env lean "$file" 2>&1 | tee -a "$tmp/log"
done

# The warning catches `example`s, which leave nothing behind in the compiled files.
# The compiled files catch a sorry whose warning was switched off.
if grep -E 'declaration uses .?sorry|sorryAx' "$tmp/log"; then
  echo "::error file=$project/lakefile.toml::The build reports a sorry"
  exit 1
fi
{
  echo 'import Lean'
  printf 'import %s\n' "${modules[@]}"
  cat "$scripts/no-sorry.lean"
} >"$tmp/NoSorry.lean"
MODULES="${modules[*]}" lake env lean "$tmp/NoSorry.lean"
