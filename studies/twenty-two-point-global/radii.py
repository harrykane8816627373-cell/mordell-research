"""Optional high precision solver. The proof checks the resulting box separately."""

import json
from pathlib import Path
import mpmath as mp


def radial(a, b, c):
    w = [a**7, -(b**7), c**7]
    return [
        4 - mp.mpf("10.5") * r**2 + 7 * sum(w[i] / (w[i] - w[j]) for j in range(3) if i != j)
        for i, r in enumerate([a, b, c])
    ]


if __name__ == "__main__":
    mp.mp.dps = 125
    radii = mp.findroot(radial, [0.61854, 1.1544, 1.19484])
    rows = [mp.nstr(q, 110) for q in radii]
    Path("radii-generated.json").write_bytes((json.dumps(rows, indent=2) + "\n").encode())
