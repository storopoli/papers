#!/usr/bin/env bash
# Compile every tracked Typst document to its own PDF, or only the given one.
# Usage: build-pdfs.sh <outdir> [document.typ]
set -euo pipefail

mkdir -p "${1:?usage: build-pdfs.sh <outdir> [document.typ]}"
outdir=$(cd "$1" && pwd)
only=${2:-} # relative to the root of the repo
repo=$(git rev-parse --show-toplevel)
cd "$repo"

failures=
fail() {
  if [[ ${GITHUB_ACTIONS:-} == true ]]; then echo "::error file=$1::$2"; fi
  failures+="  $1: $2"$'\n'
}

names=$'\n'
found=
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

  # Skip only now, so that the name check above still covers every document.
  if [[ -n $only && $src != "$only" ]]; then continue; fi
  found=1

  echo "$src -> $name.pdf"
  # Embedded fonts only, so the PDFs are the same on every machine.
  typst compile --root "$paper" --ignore-system-fonts "$src" "$outdir/$name.pdf" ||
    fail "$src" "Typst compilation failed"
done < <(git ls-files -z -- '*.typ')

if [[ -n $failures ]]; then
  printf 'Failed:\n%s' "$failures" >&2
  exit 1
fi
if [[ -z $found ]]; then
  echo "No tracked Typst document found${only:+ at $only}" >&2
  exit 1
fi
