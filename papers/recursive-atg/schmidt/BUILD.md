# Building the Schmidt-rank notes

Keep the 26 TeX files and `schmidtnotes.sty` in the same folder. Use pdfLaTeX with AMS-LaTeX, AMS fonts, Latin Modern, booktabs, geometry, xcolor, hyperref and bookmark. A current TeX Live distribution with these packages suffices.

To build the collected volume, run the following command three times in that folder.

~~~sh
pdflatex -halt-on-error -interaction=nonstopmode Schmidt-ranks.tex
~~~

For a single paper, substitute its filename. For example, run this command three times for Note 54.

~~~sh
pdflatex -halt-on-error -interaction=nonstopmode Singlets.tex
~~~

The master file holds the introductory guide and linked contents. Every paper can also run on its own. In the collected volume the local numbering restarts with each paper and page numbers continue. The class is `amsart`, with 11-point type and letter-size pages. All bibliography entries are in the individual TeX files. No shell escape or separate bibliography program is needed.

The computational material for individual papers is available from the [series index](https://github.com/jacobalansussman/mathslop/tree/main/papers/recursive-atg/schmidt). The source archive contains everything needed for typesetting.
