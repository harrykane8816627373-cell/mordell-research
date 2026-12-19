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
    a, b, lo, hi = pair
    eta, lam = map(F, kernels.PARAM[key][:2])
    m = int(data.get("H", data["deg"] + 1)) + 1
    n = m + 6
    groups = len(data["dom"])
    pdeg = data["deg"]
    size = groups * (pdeg + 1)

    def basis(g, i):
        t = F(2 * i - n, n)
        lo, hi = data["dom"][g]
        r = (lo * (1 - t) + hi * (1 + t)) / 2
        V = [F(1), t, 2 * t * t - 1, 4 * t**3 - 3 * t, 8 * t**4 - 8 * t * t + 1]
        V.extend([16 * t**5 - 20 * t**3 + 5 * t, 32 * t**6 - 48 * t**4 + 18 * t**2 - 1])
        H = [F(0)] * (groups * m)
        H[m * g : m * g + m] = V[:m]
        return r, H

    def term(row, H):
        return sum(u * v for u, v in zip(row, H))

    def ward(r, g):
        num = F(7) if key == "count" else F(data["pop"])
        return [
            r * r - 1,
            r,
            r**3,
            r**4 - F(35, 18) * r * r,
            r**5 - F(34, 18) * r**3,
            int(g == 0) - num / 19,
            int(g == 2) - F(1, 19),
        ]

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
    D = len(Q)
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
        u, v = ([x for j, x in enumerate(row) if j % m <= pdeg] for row in (H, K))
        L = [-gram(M, u, v) for M in coeffs]
        L[0] += (F("70.03586529715") + eta) / 171 + (F(1, 2) + x[1]) * (r * r + s * s - 2)
        L[0] -= sum(gram(M, u, u) + gram(M, v, v) for M in coeffs) / 36
        p = 2
        G = ward(r, a)
        J = ward(s, b)
        for h, k in enumerate([0, 1, 1, 2, 3] + ([0] * (groups - 1) if key != "count" else [])):
            ar, bs = term(x[p : p + groups * m], H), term(x[p : p + groups * m], K)
            L[k] += ar * J[h] + bs * G[h]
            L[0] += (ar * G[h] + bs * J[h]) / 18
            p += groups * m
        ar, bs = term(x[p : p + groups * m], H), term(x[p : p + groups * m], K)
        L[0] -= (ar * r * r + bs * s * s) / 2
        p += groups * m
        if key == "count":
            L[0] += x[p] * (F(1, 171) - 2 * G[5] * J[5] - (G[5] ** 2 + J[5] ** 2) / 18)
            p += 1
        else:
            for h in range(5, 4 + groups):
                L[0] += x[p] * (G[h] + J[h])
                p += 1
        need(p == len(x), "all coefficients")
        for k, T in enumerate(angles):
            cost = 0
            if key in ("radial", "radius", "angles"):
                if b == 2:
                    cost = s * s / 18
                elif a != b:
                    cost = (s - F("1.1777") - F(".02266") * T[6]) ** 2 / 6
                elif b == 0:
                    cost = ((r - F(".62584")) ** 2 + (s - F(".62584")) ** 2) / 5
                    cost += (1 - T[6]) / F(500 if key == "angles" else 1000)
                else:
                    cost = (1 - T[12]) / F(2000 if key == "angles" else 5000)
            t = r * s * T[1]
            d = r * r + s * s - 2 * t
            yield (i, j, k), d * (term(L, T) - lam * cost) + ar * (r * r - t) + bs * (s * s - t), d


def check(item):
    key, pair = item
    polys = kernels.build(key, *pair)
    _, h, k = kernels.PARAM[key][4]
    dims = [h + 7, h + 7, k + 1]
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

    work = [(k, e) for k in kernels.PARAM for e in kernels.jobs(k)]
    with ProcessPoolExecutor(max_workers=6) as pool:
        counts = list(pool.map(check, work))
    print("PASS", sum(counts), "rational grid points on", len(counts), "domains")
