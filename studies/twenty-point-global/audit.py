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
    eta, lam = map(F, kernels.PARAM[key][:2])
    m = int(data.get("H", data["deg"] + 1)) + 1
    n = m + 6
    groups = len(data["dom"])
    pdeg = data["deg"]
    pop = data["pop"]
    sizes = (pop, 19 - pop)
    degrees = [pdeg] * groups
    if groups >= 3 and key not in ("off6", "off7", "r7"):
        degrees[2:] = [1] if groups == 3 else [0, 1]
    size = sum(degrees) + groups
    if cls:
        lo, hi = 0, 1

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
        num = F(7) if key == "cnt" else F(data["pop"])
        return [
            r * r - 1,
            r,
            r**3,
            r**4 - F(37, 19) * r * r,
            r**5 - F(36, 19) * r**3,
            int(g == 0) - num / 20,
            int(g == 2) - F(1, 20),
            int(g == 3) - F(1, 20),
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
        u, v = ([x for j, x in enumerate(row) if j % m <= degrees[j // m]] for row in (H, K))
        L = [-gram(M, u, v) for M in coeffs]
        L[0] += (F("76.156508644568") + eta) / 190 + (F(1, 2) + x[1]) * (r * r + s * s - 2)
        L[0] -= sum(gram(M, u, u) + gram(M, v, v) for M in coeffs) / 38
        p = 2
        G = ward(r, a)
        J = ward(s, b)
        for h, k in enumerate([0, 1, 1, 2, 3] + ([0] * (groups - 1) if key != "cnt" else [])):
            ar, bs = term(x[p : p + groups * m], H), term(x[p : p + groups * m], K)
            L[k] += ar * J[h] + bs * G[h]
            L[0] += (ar * G[h] + bs * J[h]) / 19
            p += groups * m
        ar, bs = term(x[p : p + groups * m], H), term(x[p : p + groups * m], K)
        L[0] -= (ar * r * r + bs * s * s) / 2
        p += groups * m
        if key == "cnt":
            L[0] += x[p] * (F(4, 190) - 2 * G[5] * J[5] - (G[5] ** 2 + J[5] ** 2) / 19)
            p += 1
        else:
            for h in range(5, 4 + groups):
                L[0] += x[p] * (G[h] + J[h])
                p += 1
        torque = F(0)
        if key.startswith("cyc"):
            for side, group in enumerate(sizes):
                steps = group // 2
                y = [x[k : k + m] for k in range(p, p + m * (steps - 1), m)]
                p += m * (steps - 1)
                if side == a == b:
                    y.append([-(1 if group % 2 else 2) * sum(column) for column in zip(*y)])
                    L[0] += term(y[cls - 1], [s + t for s, t in zip(H[a * m :], K[a * m :])])
                    torque = 0 if 2 * cls == group else x[-8 + a * ((pop - 1) // 2) + cls - 1]
            p += 8
        need(p == len(x), "all coefficients")
        if pop in (6, 7):
            R, S, dR, wi, wo, lin, shift = map(
                F,
                [
                    (".609", "1.1687", ".0275", ".46", "1.575", ".00294", ".000024696"),
                    (".6498", "1.1915", ".0127", ".51", "1.68", ".002832", ".0000292404"),
                ][pop - 6],
            )
        for k, T in enumerate(angles):
            quadratic = cost = F(0)
            if key[:3] in ("ina", "ang"):
                if a == b == int(key.startswith("ang")):
                    npoints = sizes[b]
                    quadratic = -lam / npoints
                    cost = -F(npoints - 2, 3 * npoints**2) * F("3.141592653589793") ** 2
            elif data["stage"] in (3, 9):
                if b == 2:
                    cost = s * s / 19
                elif a != b:
                    cost = (s - S - dR * T[pop]) ** 2 / pop
                    if key.startswith("cyc"):
                        cost += (lin * T[pop] + shift) / pop
                else:
                    if b == 0:
                        cost = ((r - R) ** 2 + (s - R) ** 2) / (pop - 1)
                    if data["stage"] == 3:
                        cost += [F(".0008"), F(".00015")][b] * (1 - T[sizes[b]])
                    else:
                        quadratic = -lam * [wi, wo][b] / sizes[b]
            t = r * s * T[1]
            d = r * r + s * s - 2 * t
            yield (i, j, k), d * (term(L, T) - lam * cost) + ar * (r * r - t) + bs * (
                s * s - t
            ), d, torque * d, quadratic * d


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
    for k, y, d, linear, quadratic in direct(key, pair):
        for (grid, scale), expected in zip(tests, (y, d, d * d, linear, quadratic)):
            need(F(grid[k], scale) == expected, "direct grid identity " + str((key, pair, k)))
        count += 1
    return count, (arc_check(key, pair, polys) if pair[2] else 0)


def arc_check(key, pair, polys):
    # Evaluate every angular net at a full tensor grid, independently of
    # the Fourier transform and the midpoint-based Taylor expansion.
    import phase as ph
    from math import factorial

    a, _, step, seg, _ = pair
    raw = list(map(int, kernels.task(key, pair).split()))
    dims = raw[:3]
    indices = list(product(*(range(d + 1) for d in dims)))
    grids = [apply_grid(dict(zip(indices, raw[3 + t :: 3])), dims, True) for t in range(3)]
    rows = []
    for P in polys:
        scale = lcm(*(F(v).denominator for v in P.values()))
        p = {k: int(v * scale) for k, v in P.items() if v}
        d = max((k[2] for k in p), default=0)
        r = [
            apply_grid({(i, j): v for (i, j, l), v in p.items() if l == k}, dims[:2], False)
            for k in range(d + 1)
        ]
        rows.append((r, scale * r[0][1]))
    pop = kernels.PARAM[key][3]
    unit = ph.unit((pop, 19 - pop)[a])
    for t in range(dims[2] + 1):
        h = (
            F(2, 25)
            if step == -1
            else (
                (F(8, 150) if a == 0 else F(219, 4000))
                if pop == 6
                else (F(365, 6000) if a == 0 else F(238, 4000))
            )
        )
        angle = h * (seg - 1 + F(2 * t, dims[2]))
        # Direct Taylor for exp(i*angle) including degree 110.
        need(abs(angle) ** 111 * 10**70 < factorial(111), "direct tail")

        def part(start):
            r = sum(angle**j * (-1) ** (j // 2) / factorial(j) for j in range(start, 111, 2))
            err = ph.S // 10**70 + 1
            return ph.num(r.numerator) / r.denominator + ph.I(-err, err)

        u = ph.C(part(0), part(1))
        if step == -1:
            u = -u
        for _ in range(step):
            u = u * unit
        for i, j in product(range(dims[0] + 1), range(dims[1] + 1)):

            def evaluate(item):
                r, d = item
                v = ph.zero
                for z, _ in reversed(r):
                    v = v * u.a + z[i, j]
                return v / d

            p, d, q, l, v2 = map(evaluate, rows)
            p += (
                l * angle.numerator / angle.denominator
                + v2 * angle.numerator**2 / angle.denominator**2
            )
            for z, (net, den) in zip((p, d, q), grids):
                difference = z * kernels.S - ph.num(net[i, j, t]) / den
                need(0 < difference.lo <= difference.hi < 4 * ph.S, "arc transform")
    return len(indices)


if __name__ == "__main__":
    from concurrent.futures import ProcessPoolExecutor

    work = [(k, e) for k in kernels.PARAM for e in kernels.jobs(k)]
    with ProcessPoolExecutor(max_workers=6) as pool:
        counts = list(pool.map(check, work))
    print(
        "PASS",
        sum(x for x, _ in counts),
        "rational grid values and",
        sum(y for _, y in counts),
        "angle grid values on",
        len(counts),
        "domains",
    )
