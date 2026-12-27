#!/bin/sh
# The bibliography, tables and figure are part of the TeX file.
set -eu
cd "$(dirname "$0")"
mkdir -p build
cp BookHats.tex build/BookHats.tex
cd build
for pass in 1 2 3
do
    pdflatex -no-shell-escape -file-line-error -interaction=nonstopmode -halt-on-error BookHats.tex > "pass-$pass.log" 2>&1 || {
        tail -40 "pass-$pass.log" >&2
        exit 1
    }
done
if grep -E 'LaTeX Warning:|undefined references|Overfull|Rerun to get' pass-3.log
then
    echo 'Inspect the final log for layout or citation issues.' >&2
    exit 1
fi
echo 'Built paper/build/BookHats.pdf'
