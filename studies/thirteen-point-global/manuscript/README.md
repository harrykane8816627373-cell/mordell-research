# The Sharp Thirteen-Point Bound for Mordell's Distance Product

Fengcan Jiang · 13 December 2026 · Version 1 · Preprint · Independent review pending

[Paper](mordell-n13-proof.pdf) · [Source](mordell-n13-proof.tex) · [Verification archive](mordell-n13-certificates.zip) · [Chinese proof](../README.md)

For thirteen planar points with total squared radius thirteen, the preprint gives a unique maximizing orbit of the product of the 78 squared distances. The maximizing set consists of four inner points and nine outer points on seven distinct radii. It has a single reflection axis.

## Citation

Jiang, F. (2026). *The Sharp Thirteen-Point Bound for Mordell's Distance Product* (Version 1) [Preprint]. Zenodo. [https://doi.org/10.5281/zenodo.25140902](https://doi.org/10.5281/zenodo.25140902)

The manuscript is dated 12 December 2026. Zenodo published version 1 on 13 December 2026. Cite the version above to identify the exact files listed below.

## Build

Run `latexmk -pdf mordell-n13-proof.tex` in this directory. The source contains its own diagram and references.

## Replay

Run the following from the extracted archive root or the repository root.

```sh
python -B -S -O studies/thirteen-point-global/verify.py
python -B -S -O studies/thirteen-point-global/audit.py
```

Use Python 3.10 or newer. The first check compiles the included C++20 verifier
in a temporary directory. Use g++ with signed 128-bit integer support or set
CXX to the path to an equivalent compiler. The two checks require only the
Python standard library. No network access is required.

The first run checks the 25-coordinate root, covering inequalities on 15 pair
domains (332,727 nodes), a polynomial force error bound, 1,000 torque intervals,
128 curvature intervals and local uniqueness at the endpoint. The second run
checks the endpoint inertia over the rationals and 28,260 interpolation triples.
The verifier regenerates its trees. It does not rely on the stored report.

## SHA-256

|File|Digest|
|---|---|
|mordell-n13-proof.pdf|`69b894c30e2dd9d4d1a7e511f7ee2e5dd52427fddf51fcc283b9b68c06850b7c`|
|mordell-n13-proof.tex|`b8b06095d9552e9a03373f86c1c424c6581be70a0cdba9f878e49911bf8746f3`|
|mordell-n13-certificates.zip|`f3f897d11fcfd4f0d4767bd51cd3271a2bb84da1d2225f50581f06cf3ba2defc`|
