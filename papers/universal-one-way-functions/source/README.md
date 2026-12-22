# Symmetry in a universal one-way function

This is a mathematical experiment. It has no recommended cryptographic parameters.

Run the exact forward checks from this directory with Python 3.10 or newer.

```sh
python3 check.py > actual.json
diff -u results.json actual.json
```

The tests use only the Python standard library. They enumerate two-state programs, compare forward output counts on all four-bit inputs, cover an adaptive loop and check the full separating families for two and four tags. They also verify the moment example, the time allocations at six input lengths and the assembly of the output on selected inputs. The large-input table measures the schedule alone. It does not run all the programs at those lengths.

## Files

- `catalogue.py` defines the finite instruction set, recursive state refinement, ordered enumeration, time allocation, forward simulator and examples from Theorem 4.
- `check.py` produces `results.json`. Counts are integers and the two reported minimum distances are exact binary fractions.
- `paper.py` typesets the seven-page note. It reads `results.json` from this directory. To rebuild, install the optional requirements and run `python3 paper.py`. The PDF will appear in this directory. The checked build used CPython 3.12.16.

The forward interface uses a bytes object containing one byte equal to 0 or 1 per input bit. It is designed to show the mathematical definition directly. The asymptotic implementation argument in the note uses a streaming row generator. This small reference program instead materializes the row pool at each size. Run it on modest examples.

For example, the following tests the output length.

```python
from catalogue import forward

bits = bytes([0, 1, 0, 0]) * 64
assert len(forward(bits)) == len(bits)
```

The finite tests do not test one-wayness, prove the general results or demonstrate a practical cryptographic primitive.
