# The Sharp Fourteen-Point Bound for Mordell's Distance Product

Fengcan Jiang (Xi'an Jiaotong University) · 19 December 2026 · Version 1 · Preprint · Independent review pending

[Paper](mordell-n14-proof.pdf) · [Source](mordell-n14-proof.tex) · [Verification archive](mordell-n14-certificates.zip) · [Chinese proof](../README.md)

For fourteen planar points with total squared radius fourteen, the preprint determines the unique maximizing orbit of the product of the 91 squared distances. The maximizing set consists of four inner points and ten outer points on five distinct radii, with orthogonal symmetry group $D_2$.

## Citation

Jiang, F. (2026). *The Sharp Fourteen-Point Bound for Mordell's Distance Product* (Version 1) [Preprint]. Zenodo. [https://doi.org/10.5281/zenodo.25393356](https://doi.org/10.5281/zenodo.25393356)

Zenodo published version 1 on 19 December 2026. Cite the fixed-version DOI above to identify the exact files listed below (concept DOI: [10.5281/zenodo.25393355](https://doi.org/10.5281/zenodo.25393355)).

## Build

Run `latexmk -pdf mordell-n14-proof.tex` in this directory. The source contains its own TikZ diagram and references.

## Replay

Run the following from the extracted archive root or the repository root.

```sh
python -B -S -O studies/fourteen-point-global/verify.py
python -B -S -O studies/fourteen-point-global/audit.py
```

Use Python 3.11 or newer. The first check compiles the included C++20 verifier
in a temporary directory. Use g++ with signed 128-bit integer support or set
CXX to the path to an equivalent compiler. The two checks require only the
Python standard library. No network access is required.

The first run checks the 27-coordinate root and its $D_2$ symmetries, covering
inequalities on 12 pair domains (349,800 nodes), a degree-100 polynomial force
error bound ($< 2^{-130}$), 1,000 torque intervals, 256 curvature intervals and
endpoint uniqueness. The second run checks 23,610 exact rational interpolation
triples and Bernstein rounding bounds. The verifier regenerates its trees from
scratch and does not rely on the stored report.

## SHA-256

|File|Digest|
|---|---|
|mordell-n14-proof.pdf|`01ceb6257ad46fc991937f939976b1473ce5d97f28e21fbf30966e520ff63175`|
|mordell-n14-proof.tex|`5e8f4f3b9ce988742fccbb7a56fffbc64dad3c87efdcbd1f8809c3efb6e348d0`|
|mordell-n14-certificates.zip|`36f18a252ab254f0f57792a86d27e8d3a7b8e73a42e6a3b6333833cc42004626`|
