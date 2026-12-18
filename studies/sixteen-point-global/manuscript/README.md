# The Sharp Sixteen-Point Bound for Mordell's Distance Product

Fengcan Jiang (Xi'an Jiaotong University) · 19 December 2026 · Version 1 · Preprint · Independent review pending

[Paper](mordell-n16-proof.pdf) · [Source](mordell-n16-proof.tex) · [Verification archive](mordell-n16-certificates.zip) · [Chinese proof](../README.md)

For sixteen planar points with total squared radius sixteen, the preprint determines the unique maximizing orbit of the product of the 120 squared distances. The maximizing set consists of five inner points and eleven outer points on nine distinct radii, with a single reflection axis whose two axial points lie on opposite sides of the origin, beating the unstable same-side stationary branch by a logarithmic gap of approximately $2.905\times 10^{-12}$.

## Citation

Jiang, F. (2026). *The Sharp Sixteen-Point Bound for Mordell's Distance Product* (Version 1) [Preprint]. Zenodo. [https://doi.org/10.5281/zenodo.25393491](https://doi.org/10.5281/zenodo.25393491)

Zenodo published version 1 on 19 December 2026. Cite the fixed-version DOI above to identify the exact files listed below (concept DOI: [10.5281/zenodo.25393490](https://doi.org/10.5281/zenodo.25393490)).

## Build

Run `latexmk -pdf mordell-n16-proof.tex` in this directory. The source contains its own TikZ diagram and references.

## Replay

Run the following from the extracted archive root or the repository root.

```sh
python -B -S -O studies/sixteen-point-global/verify.py
python -B -S -O studies/sixteen-point-global/audit.py
```

Use Python 3.11 or newer. The first check compiles the included C++20 verifier
in a temporary directory. Use g++ with signed 128-bit integer support or set
CXX to the path to an equivalent compiler. The two checks require only the
Python standard library. No network access is required.

The first run checks both 31-coordinate stationary roots (opposite-side
maximizer and unstable same-side rival), covering inequalities on 12 pair
domains (507,762 nodes), a degree-100 polynomial force error bound ($< 2^{-266}$),
1,000 torque intervals, 192 curvature intervals and endpoint uniqueness. The
second run checks 27,756 exact rational interpolation triples and Bernstein
rounding bounds. The verifier regenerates its trees from scratch and does not
rely on the stored report.

## SHA-256

|File|Digest|
|---|---|
|mordell-n16-proof.pdf|`98fd79e21e722bdea633083ea1c169f4bd67ce632c0be78f9a0f1c3c0cdf42ca`|
|mordell-n16-proof.tex|`012b4b1509d20e8fa0c8ec74a56aae972375d193f1b4bfa740c2b4f7dbc64ad0`|
|mordell-n16-certificates.zip|`ab43cb980ecc652efbd72924353dccda4a724d7150134ca06e8cb6e2ffe36672`|
