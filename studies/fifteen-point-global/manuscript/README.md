# The Sharp Fifteen-Point Bound for Mordell's Distance Product

Fengcan Jiang (Xi'an Jiaotong University) · 19 December 2026 · Version 1 · Preprint · Independent review pending

[Paper](mordell-n15-proof.pdf) · [Source](mordell-n15-proof.tex) · [Verification archive](mordell-n15-certificates.zip) · [Chinese proof](../README.md)

For fifteen planar points with total squared radius fifteen, the preprint determines the unique maximizing orbit of the product of the 105 squared distances. The maximizing set consists of four inner points and eleven outer points on nine distinct radii, with a single reflection axis, and rigorously separates two close $4+11$ stationary branches (logarithmic gap $\approx 4.8766\times 10^{-9}$).

## Citation

Jiang, F. (2026). *The Sharp Fifteen-Point Bound for Mordell's Distance Product* (Version 1) [Preprint]. Zenodo. [https://doi.org/10.5281/zenodo.25393453](https://doi.org/10.5281/zenodo.25393453)

Zenodo published version 1 on 19 December 2026. Cite the fixed-version DOI above to identify the exact files listed below (concept DOI: [10.5281/zenodo.25393452](https://doi.org/10.5281/zenodo.25393452)).

## Build

Run `latexmk -pdf mordell-n15-proof.tex` in this directory. The source contains its own TikZ diagram and references.

## Replay

Run the following from the extracted archive root or the repository root.

```sh
python -B -S -O studies/fifteen-point-global/verify.py
python -B -S -O studies/fifteen-point-global/audit.py
```

Use Python 3.11 or newer. The first check compiles the included C++20 verifier
in a temporary directory. Use g++ with signed 128-bit integer support or set
CXX to the path to an equivalent compiler. The two checks require only the
Python standard library. No network access is required.

The first run checks the 29-coordinate root and separation from the archived
unstable branch, covering inequalities on 15 pair domains (563,213 nodes), a
degree-100 polynomial force error bound ($< 2^{-237}$), 1,000 torque intervals,
192 curvature intervals and endpoint uniqueness. The second run checks 34,374
exact rational interpolation triples and Bernstein rounding bounds. The verifier
regenerates its trees from scratch and does not rely on the stored report.

## SHA-256

|File|Digest|
|---|---|
|mordell-n15-proof.pdf|`53d19cf525e4ee3b465505e53881797d2f05d33717e7c156b10c4207622c3b7a`|
|mordell-n15-proof.tex|`fcd39e70210932c1959ee643738ab2bf48c70869928936f5993f16704b5fa15b`|
|mordell-n15-certificates.zip|`d9a00f423ff5d593bea75d9639c4d21745733ff6d455da2f4367690baafe72fd`|
