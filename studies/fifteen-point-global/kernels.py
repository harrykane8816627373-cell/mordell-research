"""Rational polynomial constructor. All decimals read exactly. No optimizer needed."""

from fractions import Fraction as F
from itertools import product
from pathlib import Path
from math import comb, lcm
import json, sys

HERE = Path(__file__).resolve().parent
B = F("47.58224312350")
S = 1 << 42


def need(condition, what):
    if not condition:
        raise ArithmeticError(what)


class P(dict):
    def __add__(self, q):
        out = P(self)
        if not isinstance(q, P):
            q = P({(0, 0, 0): q})
        for k, v in q.items():
            out[k] = out.get(k, 0) + v
        return out

    __radd__ = __add__

    def __neg__(self):
        return self * (-1)

    def __sub__(self, q):
        return self + (-q)

    def __rsub__(self, q):
        return (-self) + q

    def __mul__(self, q):
        if not isinstance(q, P):
            return P({k: v * q for k, v in self.items()})
        out = P()
        for (a, b, c), v in self.items():
            for (i, j, k), w in q.items():
                t = (a + i, b + j, c + k)
                out[t] = out.get(t, 0) + v * w
        return out

    __rmul__ = __mul__

    def __truediv__(self, d):
        return self * F(1, d)

    def __pow__(self, n):
        if n == 0:
            return P({(0, 0, 0): F(1)})
        if n == 1:
            return self
        p = self ** (n // 2)
        return p * p if n % 2 == 0 else p * p * self


def cheb(t, n):
    f = [t**0, t]
    for i in range(2, n + 1):
        f.append(2 * t * f[-1] - f[-2])
    return f


def positive(Q):
    need(all(len(r) == len(Q) for r in Q) and Q == list(map(list, zip(*Q))), "symmetric")
    while Q:
        need(Q[0][0] > 0, "LDL pivot")
        Q = [[x - r[0] * y / Q[0][0] for x, y in zip(r[1:], Q[0][1:])] for r in Q[1:]]


def boxvar(i, dom):
    return dom[0] + P({tuple(int(i == j) for j in range(3)): dom[1] - dom[0]})


def build(name, a, b, cls, clo, chi):
    spec = json.loads((HERE / (name + ".json")).read_text(), parse_float=F, parse_int=F)
    spec["deg"] = int(spec["deg"])
    spec["K"] = int(spec["K"])
    K = spec["K"]
    deg = spec["deg"]
    Q = spec["Q"]
    pop = spec["pop"]
    dom = spec["dom"]
    stage = spec.get("stage", 1)
    amount, lam, typ = PARAM[name]
    need(pop == {"cut": -1, "five": 5}.get(name, 4), "population")
    need(spec.get("lam", 0) == F(lam) and stage == typ, "penalty")
    wanted = (
        [[0, F(".8")], [F(".8"), F("1.37")]]
        if name in ("rad", "cut", "five")
        else [[F(".30"), F(".65")], [F(".93"), F("1.34")]]
    )
    need(dom == wanted, "domain")
    need(len(Q) == K + 1 and K == {"cut": 14, "rad": 16}.get(name, 15), "harmonics")
    need(deg == (2 if name in ("angle", "mix") else 3), "radial degree")
    for A in Q:
        need(len(A) == 2 * (deg + 1), "block dimension")
        for i in range(len(A)):
            A[i][i] += F(1, 50000000)
        positive(A)
    x = iter(spec["x"])
    next(x)
    r = boxvar(0, dom[a])
    s = boxvar(1, dom[b])
    c = boxvar(2, (F(clo), F(chi)))
    u = r * r
    v = s * s
    t = r * s * c
    d = u + v - 2 * t
    T = cheb(c, K)

    def basis(z, i, m):
        L, H = dom[i]
        return [p * (i == j) for j in range(2) for p in cheb((2 * z - L - H) / (H - L), m)]

    H, I = basis(r, a, deg + 1), basis(s, b, deg + 1)
    U, V = basis(r, a, deg), basis(s, b, deg)
    W = (B + F(amount)) / 105 + (F(1, 2) + next(x)) * (u + v - 2)
    ca = (F(7, 10) if pop < 0 else 1 - pop / 15) - a
    cb = (F(7, 10) if pop < 0 else 1 - pop / 15) - b
    rows = [
        (0, u - 1, v - 1),
        (1, r, s),
        (1, r * u, s * v),
        (2, u * (u - F(27, 14)), v * (v - F(27, 14))),
        (3, r * u * (u - F(26, 14)), s * v * (v - F(26, 14))),
    ]
    if pop > 0:
        rows.append((0, ca, cb))
    for k, f, g in rows:
        for h, i in zip(H, I):
            W += next(x) * ((f * T[k] + g / 14) * i + (g * T[k] + f / 14) * h)
    force = sum(next(x) * ((u - t - u * d / 2) * h + (v - t - v * d / 2) * i) for h, i in zip(H, I))
    if pop > 0:
        W += next(x) * (ca + cb)
    if pop == -1:
        z = next(x)
        need(z >= 0, "count multiplier")
        W -= z * (2 * ca * cb + (ca**2 + cb**2) / 14 - F(9, 420))
    need(next(x, None) is None, "parameter count")
    for k, A in enumerate(Q):
        H0 = P()
        for i, row in enumerate(A):
            for j, q in enumerate(row):
                if q:
                    H0 += q * U[i] * V[j]
                    W -= q * (U[i] * U[j] + V[i] * V[j]) / 28
        W -= H0 * T[k]
    ir = (r - F(".467")) ** 2 + (s - F(".467")) ** 2
    mix = (s - F("1.133") - F(".033") * T[4]) ** 2
    if stage == 1:
        cost = [ir / 3 + F(".001") * (1 - T[4]), mix / 4, F(".00015") * (1 - T[11])]
    if stage == 3:
        cost = [F(".009") * (1 - T[4]), 0, (1 - T[11]) * F(".0015")]
    if stage == 4:
        cost = [
            ir / 3 + F(".008") * (1 - T[4]),
            (mix + F(".004") * T[4] + F(".000032")) / 4,
            (1 - T[11]) * F(".0015"),
        ]
    return (W - F(lam) * cost[a + b]) * d + force, d, d * d


def net(p, n):
    # Apply the monomial-to-Bernstein change of basis one variable at a time.
    need(all(isinstance(v, (int, F)) for v in p.values()), "rational coefficients")
    L = lcm(*(F(v).denominator for v in p.values()))
    A = {k: int(v * L) for k, v in p.items() if v}
    for j, m in enumerate(n):
        q = lcm(*(comb(m, t) for t in range(m + 1)))
        L *= q
        D = {}
        for k, v in A.items():
            t = k[j]
            v *= q // comb(m, t)
            for i in range(t, m + 1):
                h = k[:j] + (i,) + k[j + 1 :]
                D[h] = D.get(h, 0) + v * comb(i, t)
        A = D
    return [A.get(k, 0) * S // L for k in product(*(range(i + 1) for i in n))]


def task(name, entry):
    pol = build(name, *entry)
    n = [max(k[i] for p in pol for k, v in p.items() if v) for i in range(3)]
    data = [net(p, n) for p in pol]
    return " ".join(map(str, [*n, *[v for row in zip(*data) for v in row]])) + "\n"


PARAM = {
    "cut": ("-.02", "0", 1),
    "five": ("-.001", "0", 1),
    "rad": (".0024", ".095", 1),
    "angle": (".00068", ".12", 3),
    "mix": (".00077", ".14", 4),
}


def jobs(name):
    return [(0, 0, 0, -1, 1), (0, 1, 0, -1, 1), (1, 1, 0, -1, 1)]
