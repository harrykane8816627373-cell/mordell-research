"""Independent pointwise cross-check of each cleared polynomial and its Bernstein net.

The grid is used only to test the implementation. Global acceptance uses verify.py.
"""

from itertools import product
from fractions import Fraction as F
from pathlib import Path
from math import comb, lcm
import json
import kernels
from kernels import need


def apply_grid(values, dims, bernstein):
    # Use one more distinct point than the upper degree on each axis.
    scale = 1
    for axis, n in enumerate(dims):
        den = n**n
        scale *= den
        rows = []
        for t in range(n + 1):
            if bernstein:
                rows.append([comb(n, k) * t**k * (n - t) ** (n - k) for k in range(n + 1)])
            else:
                rows.append([t**k * n ** (n - k) for k in range(n + 1)])
        new = {}
        for tail in product(*(range(k + 1) for i, k in enumerate(dims) if i != axis)):
            indices = [tail[:axis] + (j,) + tail[axis:] for j in range(n + 1)]
            g = [values.get(j, 0) for j in indices]
            for j, row in zip(indices, rows):
                new[j] = sum(v * w for v, w in zip(row, g))
        values = new
    return values, scale


def direct(key, pair):
    # Reconstruct h*d from the scalar definition with no polynomial routines.
    data = json.loads((Path(__file__).parent / (key + ".json")).read_text(), parse_float=F)
    x = data["x"]
    Q = data["Q"]
    a, b, cls, lo, hi = pair
    eta = F(dict(cut=-20000, five=-1000, rad=2400, angle=680, mix=770)[key], 10**6)
    lam = F(dict(cut=0, five=0, rad=95, angle=120, mix=140)[key], 1000)
    m = 4 if key in ("angle","mix") else 5
    n = 6 + m
    size = 2 * (m - 1)

    def basis(g, i):
        t = F(2 * i - n, n)
        lo, hi = data["dom"][g]
        r = (lo * (1 - t) + hi * (1 + t)) / 2
        V = [F(1), t, 2 * t * t - 1, 4 * t**3 - 3 * t, 8 * t**4 - 8 * t * t + 1]
        H = [F(0)] * (2 * m)
        H[m * g : m * g + m] = V[:m]
        return r, H

    def term(row, H):
        return sum(u * v for u, v in zip(row, H))

    def ward(r, g):
        return [r * r - 1, r, r**3, r**4 - F(27, 14) * r * r, r**5 - F(26, 14) * r**3, 1 - {"cut": F(9,2), "five": F(5)}.get(key,F(4)) / 15 - g]

    def gram(M, u, v):
        return sum(
            M[i] * v[j] * u[k]
            for i, (k, j) in enumerate(product(range(size), repeat=2))
            if v[j] and u[k]
        )

    coeffs = []
    for block in Q:
        coeffs.append(
            [
                block[i][j] + (F(1, 50000000) if i == j else 0)
                for i, j in product(range(size), repeat=2)
            ]
        )
    angles = []
    D = {"cut": 15, "rad": 17}.get(key,16)
    for t in range(D + 1):
        c = F(lo) + (F(hi) - F(lo)) * F(t, D)
        # Re((cos theta + i sin theta)^k) by the binomial formula
        angles.append(
            [
                sum(comb(k, 2 * j) * c ** (k - 2 * j) * (c * c - 1) ** j for j in range(k // 2 + 1))
                for k in range(D)
            ]
        )
    for i, j in product(range(n + 1), repeat=2):
        r, H = basis(a, i)
        s, K = basis(b, j)
        u = H[: m - 1] + H[m:-1]
        v = K[: m - 1] + K[m:-1]
        L = [-gram(M, u, v) for M in coeffs]
        L[0] += (F("47.58224312350") + eta) / 105 + (F(1, 2) + x[1]) * (r * r + s * s - 2)
        L[0] -= sum(gram(M, u, u) + gram(M, v, v) for M in coeffs) / 28
        p = 2
        G = ward(r, a)
        J = ward(s, b)
        for h, k in enumerate([0, 1, 1, 2, 3] + ([0] if key != "cut" else [])):
            ar, bs = term(x[p : p + 2 * m], H), term(x[p : p + 2 * m], K)
            L[k] += ar * J[h] + bs * G[h]
            L[0] += (ar * G[h] + bs * J[h]) / 14
            p += 2 * m
        ar, bs = term(x[p : p + 2 * m], H), term(x[p : p + 2 * m], K)
        L[0] -= (ar * r * r + bs * s * s) / 2
        p += 2 * m
        if key == "cut":
            L[0] += x[p] * (F(3, 140) - 2 * G[-1] * J[-1] - (G[-1] ** 2 + J[-1] ** 2) / 14)
        else:
            L[0] += x[p] * (G[-1] + J[-1])
        for k, T in enumerate(angles):
            mix = s - F("1.133") - F(".033") * T[4]
            if a == 1:
                cost = (1 - T[11]) * (F(3, 20000) if key == "rad" else F(3, 2000))
            elif b == 0:
                cost = 0 if key == "angle" else ((r - F(".467")) ** 2 + (s - F(".467")) ** 2) / 3
                cost += F({"cut": 0, "five": 0, "angle": 9, "rad": 1, "mix": 8}[key], 1000) * (1 - T[4])
            else:
                cost = mix**2 / 4 if key != "angle" else 0
                if key == "mix":
                    cost += (F(".004") * T[4] + F(".000032")) / 4
            t = r * s * T[1]
            d = r * r + s * s - 2 * t
            yield (i, j, k), d * (term(L, T) - lam * cost) + ar * (r * r - t) + bs * (s * s - t), d


def check(item):
    key, pair = item
    polys = kernels.build(key, *pair)
    dims = {"cut": [11,11,15], "rad": [11,11,17], "five": [11,11,16]}.get(key, [10,10,16])
    tests = []
    for poly in polys:
        scale = lcm(*(F(z).denominator for z in poly.values()))
        ints = {k: int(z * scale) for k, z in poly.items() if z}
        need(all(all(i <= d for i, d in zip(k, dims)) for k in ints), "degree bound")
        grid, den = apply_grid(ints, dims, False)
        net = kernels.net(poly, dims)
        approx, den1 = apply_grid(
            dict(zip(product(*(range(d + 1) for d in dims)), net)), dims, True
        )
        need(den == den1, "denominator")
        need(
            all(0 <= x * kernels.S - approx[k] * scale < scale * den for k, x in grid.items()),
            "Bernstein transform",
        )
        tests.append((grid, scale * den))
    count = 0
    for k, y, d in direct(key, pair):
        for (grid, scale), expected in zip(tests, (y, d, d * d)):
            need(F(grid[k], scale) == expected, "direct grid identity " + str((key, pair, k)))
        count += 1
    return count


if __name__ == "__main__":
    from concurrent.futures import ProcessPoolExecutor

    work = [(k, e) for k in ("cut", "five", "rad", "angle", "mix") for e in kernels.jobs(k)]
    with ProcessPoolExecutor(max_workers=6) as pool:
        counts = list(pool.map(check, work))
    print("PASS", sum(counts), "exact grid triples on", len(counts), "domains")
