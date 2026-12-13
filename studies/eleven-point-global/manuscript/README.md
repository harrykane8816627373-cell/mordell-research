# The Sharp Eleven-Point Bound for Mordell's Distance Product

Fengcan Jiang · 12 December 2026 · Version 1 · Preprint

[Paper](mordell-n11-proof.pdf) · [LaTeX source](mordell-n11-proof.tex) · [Verification archive](mordell-n11-certificates.zip) · [Proof in Chinese](../README.md)

The computer-assisted proof gives the maximum of the product of the 55 squared pairwise distances among eleven planar points with total squared radius eleven. The maximizing set is unique up to rotation and permutation, with three inner points, eight outer points, seven distinct radii and one reflection axis. The manuscript includes the analytic reductions and describes the integer and interval verifiers. Independent review is pending.

## Citation

Jiang, F. (2026). *The Sharp Eleven-Point Bound for Mordell's Distance Product* (Version 1) [Preprint]. Zenodo. [https://doi.org/10.5281/zenodo.25128607](https://doi.org/10.5281/zenodo.25128607)

## Build

Run `latexmk -pdf mordell-n11-proof.tex` in this directory. The figure is drawn from the coordinates inside the source.

## Verify

Extract the archive and run the two commands below from its root. The same commands work at the repository root. Verification requires the Python 3.10+ standard library and a C++20 compiler supporting signed 128-bit integers. Set `CXX` to a compatible compiler path to override the default `g++`.

```sh
python -B -S -O studies/eleven-point-global/verify.py
python -B -S -O studies/eleven-point-global/audit.py
```

The first command verifies the local root, covers 15 domains with 216,889 nodes, bounds the comparison curve and certifies the endpoint curvature. The second checks 23,595 triples of rational polynomial values and the corresponding Bernstein representations. Both passed on a fresh extraction of this archive.

## SHA-256

|File|Digest|
|---|---|
|PDF|`ce3b463b659ee9293832a99fed22f6e0f439666fa34fb69a9682d81cd6e9541b`|
|LaTeX|`f100ed4cfae1a61a9c694dfcbc8d4c84321086712b2d13f3e9a0123830c3a060`|
|Verification archive|`3dc7070f1f38a4c8951d5d413a70520ac2064d1df87df48a2abb6f705ae6049b`|
