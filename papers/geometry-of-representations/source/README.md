# Reproduce note 1

Run these commands from this directory. The mathematics checks require Python 3.10 or later and only the standard library.

```sh
python3 check.py > actual.json
diff -u results.json actual.json
```

The script enumerates every map on two and four tags. It performs all comparisons using integers in units of the common grid. For each old summary it indexes the possible lists of prefix sums, then finds a separating threshold for each distinct pair. It also checks the two composition laws on all triples and quadruples of partitions of a four-element set.

To rebuild the PDF, install the optional packages listed in requirements.txt and run `python3 paper.py` in this directory. The reference build used CPython 3.12.16. Font and library versions can affect PDF rendering. Finite tests do not certify the general proofs.
