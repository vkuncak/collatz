#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p build

if command -v tectonic >/dev/null 2>&1; then
  TECTONIC_CACHE_DIR="${TECTONIC_CACHE_DIR:-$PWD/build/tectonic-cache}" \
    tectonic --keep-logs --keep-intermediates --outdir build main.tex
elif command -v latexmk >/dev/null 2>&1; then
  latexmk -pdf -interaction=nonstopmode -halt-on-error -outdir=build main.tex
else
  echo "Install Tectonic or a complete TeX Live/MiKTeX distribution with latexmk." >&2
  exit 1
fi

cp build/main.pdf collatz_ordinal_report.pdf
echo "Built research_report/collatz_ordinal_report.pdf"
