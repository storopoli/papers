#!/usr/bin/env bash
# Compile every tracked Typst document to its own PDF.
# Usage: build-pdfs.sh <outdir>
set -euo pipefail

mkdir -p "${1:?usage: build-pdfs.sh <outdir>}"
outdir=$(cd "$1" && pwd)
repo=$(git rev-parse --show-toplevel)
cd "$repo"

failures=
fail() {
  if [[ ${GITHUB_ACTIONS:-} == true ]]; then echo "::error file=$1::$2"; fi
  failures+="  $1: $2"$'\n'
}

names=$'\n'
while IFS= read -r -d '' src; do
  paper=${src%%/*}
  name=$(sed -E 's/-[0-9a-f]{8}$//' <<<"$paper")
  doc=${src#*/}
  case $doc in
    paper.typ | main.typ | typst/main.typ) ;;
    *) doc=${doc%.typ}; name+=-${doc//\//-} ;;
  esac

  if [[ $names == *$'\n'"$name"$'\n'* ]]; then
    fail "$src" "another source also builds $name.pdf"
    continue
  fi
  names+=$name$'\n'

  echo "$src -> $name.pdf"
  # Embedded fonts only, so the PDFs are the same on every machine.
  typst compile --root "$paper" --ignore-system-fonts "$src" "$outdir/$name.pdf" ||
    fail "$src" "Typst compilation failed"
done < <(git ls-files -z -- '*.typ')

if [[ $names == $'\n' ]]; then
  echo "No tracked .typ files found" >&2
  exit 1
fi
if [[ -n $failures ]]; then
  printf 'Failed:\n%s' "$failures" >&2
  exit 1
fi
