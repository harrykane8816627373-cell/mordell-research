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
    # Rational denominators of the tensor grid are 10,10,12.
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
    eta = {"ex": F(-1, 100), "rad": F(345, 100000), "angle": F(151, 100000), "t2": F(1, 1000)}[key]
    lam = {"ex": F(0), "rad": F(23, 100), "angle": F(95, 1000), "t2": F(1, 5)}[key]

    def basis(g, i):
        t = F(i - 5, 5)
        lo, hi = data["dom"][g]
        r = (lo * (1 - t) + hi * (1 + t)) / 2
        V = [1, t, 2 * t * t - 1, 4 * t**3 - 3 * t]
        H = [F(0)] * 8
        H[4 * g : 4 * g + 4] = V
        return r, H

    def term(row, H):
        return sum(u * v for u, v in zip(row, H))

    def ward(r, g):
        return [r * r - 1, r, r**3, r**4 - F(19, 10) * r * r, r**5 - F(9, 5) * r**3, F(8, 11) - g]

    def gram(M, u, v):
        return sum(
            M[i] * v[j] * u[k]
            for i, (k, j) in enumerate(product(range(6), repeat=2))
            if v[j] and u[k]
        )

    coeffs = []
    for block in Q:
        coeffs.append(
            [
                block[i][j] + (F(1, 200000000) if i == j else 0)
                for i, j in product(range(6), repeat=2)
            ]
        )
    angles = []
    for t in range(13):
        c = F(lo) + (F(hi) - F(lo)) * F(t, 12)
        # Re((cos theta + i sin theta)^k) by the binomial formula
        angles.append(
            [
                sum(comb(k, 2 * j) * c ** (k - 2 * j) * (c * c - 1) ** j for j in range(k // 2 + 1))
                for k in range(12)
            ]
        )
    for i, j in product(range(11), repeat=2):
        r, H = basis(a, i)
        s, K = basis(b, j)
        u = H[:3] + H[4:7]
        v = K[:3] + K[4:7]
        L = [-gram(M, u, v) for M in coeffs]
        L[0] += (F("28.7906758481") + eta) / 55 + (F(1, 2) + x[1]) * (r * r + s * s - 2)
        L[0] -= sum(gram(M, u, u) + gram(M, v, v) for M in coeffs) / 20
        p = 2
        G = ward(r, a)
        J = ward(s, b)
        for h, k in enumerate([0, 1, 1, 2, 3] + ([0] if key != "ex" else [])):
            ar, bs = term(x[p : p + 8], H), term(x[p : p + 8], K)
            L[k] += ar * J[h] + bs * G[h]
            L[0] += (ar * G[h] + bs * J[h]) / 10
            p += 8
        ar, bs = term(x[p : p + 8], H), term(x[p : p + 8], K)
        L[0] -= (ar * r * r + bs * s * s) / 2
        p += 8
        if key == "ex":
            L[0] += x[p] * (F(1, 55) - 2 * G[-1] * J[-1] - (G[-1] ** 2 + J[-1] ** 2) / 10)
        else:
            L[0] += x[p] * (G[-1] + J[-1])
            if cls:
                for k in range(1, 4):
                    m = x[p + 4 * k - 3 : p + 4 * k + 1]
                    L[0] += (term(m, H[4:]) + term(m, K[4:])) * ((k == cls) - 2 * (cls == 4))
        for k, T in enumerate(angles):
            mix = s - F("1.138") - F(".041") * T[3]
            if a == 1:
                cost = (1 - T[8]) * (F(1, 5000) if key == "rad" else F(1, 256))
            elif b == 0:
                cost = 0 if key == "angle" else ((r - F(".458")) ** 2 + (s - F(".458")) ** 2) / 2
                cost += F({"ex": 0, "angle": 20, "rad": 2, "t2": 16}[key], 1000) * (1 - T[3])
            else:
                cost = mix**2 / 3 if key != "angle" else 0
                if key == "t2":
                    cost += (F(".016") * T[3] + F(".000288")) / 3
            t = r * s * T[1]
            d = r * r + s * s - 2 * t
            yield (i, j, k), d * (term(L, T) - lam * cost) + ar * (r * r - t) + bs * (s * s - t), d


def check(item):
    key, pair = item
    polys = kernels.build(key, *pair)
    dims = [10, 10, 12]
    tests = []
    for poly in polys:
        scale = lcm(*(F(z).denominator for z in poly.values()))
        ints = {k: int(z * scale) for k, z in poly.items() if z}
        need(all(all(i <= d for i, d in zip(k, dims)) for k in ints), "degree bound")
        grid, den = apply_grid(ints, dims, False)
        net = kernels.net(poly, dims)
        approx, den1 = apply_grid(
            dict(zip(product(range(11), range(11), range(13)), net)), dims, True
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

    work = [(k, e) for k in ("ex", "rad", "angle", "t2") for e in kernels.jobs(k)]
    with ProcessPoolExecutor(max_workers=6) as pool:
        counts = list(pool.map(check, work))
    print("PASS", sum(counts), "exact grid triples on", len(counts), "domains")
