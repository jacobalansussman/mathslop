# Which interactions should a learner measure?

Geometry of Learning · Note 4 · 22 December 2026

This is an AI-assisted research draft with mathematical proofs and reproducible finite tests. The previous note supplied a training family. Here a controller sees scalar loss values, infers the hidden row size, fits a linear measurement, and discovers the supports and their multiplicities. A separate algorithm learns the exact sign score with a weaker interface. A second recursion finds which histories can be merged while preserving every future score in a fixed order.

## Reproduction

From the extracted folder with a fresh Python 3.12 environment, run

~~~sh
python -m pip install -r requirements.txt
for name in fit_checks laboratory precision signs merge transfer
do
    python "$name.py" > "$name.new" || exit 1
    diff -u "$name.json" "$name.new" || exit 1
done
~~~

The reference run used Python 3.12.16. The programs generate their own inputs. They use no remote service, pretrained weights or external datasets. The exact learning checks use SymPy and the Python standard library. The reference JSON contains rational strings and some floating-point display values.

- **learner.py** estimates the arity from noisy readings, fits a sparse linear unit by rational linear programming, verifies its dual certificate and recovers the distinct supports by recursive count tests. It is a module, with no standalone test output.
- **fit_checks.py** regenerates the learned weights and independently checks the signed residuals and dual constraints for each hit count at sizes 3 through 10.
- **laboratory.py** provides a separate implementation of the original loss and runs the 128-task experiment. The controller is passed the dimension and a loss callback. It generates clean calibration data from the specified family. The hidden task generator includes empty lists and repeated rows.
- **precision.py** checks the parity contrast using direct summation and a separate factorial expansion. The asymptotic precision theorem follows from the analytic argument in the paper.
- **signs.py** runs the sign-only algorithm on every simple system over four indices, weighted examples and eight hidden triples at increasing sizes. Its queries use exact signs and scores.
- **merge.py** checks the learned widths and full histograms by exhaustive comparison on 36 tasks, then evaluates a structured 48-coordinate task and a pair ordering example.
- **transfer.py** withholds the sensor formulas in a separate experiment with known arity and bounded calibration error. It checks the certified predictions for 3,072 groups.

## Build the paper

Run the following with a standard TeX Live installation. The ZIP already includes the three vector figures, so figure generation is optional there.

~~~sh
python figures.py
pdflatex -interaction=nonstopmode -halt-on-error Interactions.tex
pdflatex -interaction=nonstopmode -halt-on-error Interactions.tex
~~~

## Scope

The fitted component is a linear readout. The experiment supplies the measurement menu, calibration protocol, recursive search and merge test. The results are specific to the stated task and observation models. The precision lower bound is for one fixed slice after normalization and uses exponentially many parity rows. The minimal state claim concerns exact score preservation at a fixed coordinate order. No general neural prover, complexity-class collapse, formal proof-assistant verification or priority claim is made.
