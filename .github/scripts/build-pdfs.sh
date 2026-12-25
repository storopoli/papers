#!/usr/bin/env bash
# Compile every tracked LaTeX document to its own PDF, or only the given one.
# A document is a .tex file with a \documentclass, so files that it inputs don't count.
# Usage: build-pdfs.sh <outdir> [document.tex]
# Tectonic compiles them. ENGINE=pdflatex uses latexmk and pdfLaTeX instead, as arXiv does.
set -euo pipefail

mkdir -p "${1:?usage: build-pdfs.sh <outdir> [document.tex]}"
outdir=$(cd "$1" && pwd)
only=${2:-} # relative to the root of the repo
engine=${ENGINE:-tectonic}
repo=$(git rev-parse --show-toplevel)
cd "$repo"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

failures=
fail() {
  if [[ ${GITHUB_ACTIONS:-} == true ]]; then echo "::error file=$1::$2"; fi
  failures+="  $1: $2"$'\n'
}

# Leaves <file>.pdf and <file>.log in the folder $2, for a document $1 = <path>/<file>.tex.
compile() {
  if [[ $engine == tectonic ]]; then
    # It reports every font that it loads as a warning, so show its output only for an error.
    tectonic --keep-logs --outdir "$2" "$1" >"$2/output" 2>&1 || { cat "$2/output" >&2; return 1; }
  else
    # BibTeX finds ../refs.bib only when it runs next to the source, so build in a copy.
    local paper=${1%%/*} dir
    dir=$2/$(dirname "$1")
    cp -R "$paper" "$2/"
    (cd "$dir" && latexmk -pdf -interaction=nonstopmode -halt-on-error -silent "$(basename "$1")") &&
      cp "$dir/$(basename "$1" .tex)".{pdf,log} "$2/"
  fi
}

names=$'\n'
found=
while IFS= read -r -d '' src; do
  paper=${src%%/*}
  name=$(sed -E 's/-[0-9a-f]{8}$//' <<<"$paper")
  doc=${src#*/}
  case $doc in
    paper.tex | main.tex) ;;
    *) doc=${doc%.tex}; name+=-${doc//\//-} ;;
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
  build=$(mktemp -d -p "$tmp")
  if ! compile "$src" "$build"; then
    fail "$src" "LaTeX compilation failed"
    continue
  fi
  file=$build/$(basename "$src" .tex)
  # LaTeX only warns about these, and prints ?? or nothing in the PDF. Its log breaks lines
  # after 79 characters, so join them first.
  problems=$(tr -d '\n' <"$file.log" |
    grep -oP "(Reference|Citation|Label) .{1,80}?(undefined|multiply defined)|Missing character: There is no .{1,60}?!" |
    sort -u || true)
  if [[ -n $problems ]]; then
    while IFS= read -r problem; do fail "$src" "$problem"; done <<<"$problems"
    continue
  fi
  mv "$file.pdf" "$outdir/$name.pdf"
done < <(git grep -lz '^\\documentclass' -- '*.tex')

if [[ -n $failures ]]; then
  printf 'Failed:\n%s' "$failures" >&2
  exit 1
fi
if [[ -z $found ]]; then
  echo "No tracked LaTeX document found${only:+ at $only}" >&2
  exit 1
fi
