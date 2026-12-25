#!/usr/bin/env bash
# Install the latest Tectonic into ~/.local/bin with its own installer.
set -euo pipefail

mkdir -p ~/.local/bin
cd ~/.local/bin
curl -sSfL https://drop-sh.fullyjustified.net | sh
if [[ -n ${GITHUB_PATH:-} ]]; then echo "$PWD" >>"$GITHUB_PATH"; fi
./tectonic --version
