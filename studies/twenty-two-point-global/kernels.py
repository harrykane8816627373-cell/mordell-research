"""Rational polynomial constructor. All decimals read exactly. No optimizer needed."""

from fractions import Fraction as F
from itertools import product
from pathlib import Path
from math import comb, lcm
import json

HERE = Path(__file__).resolve().parent
B = F("89.08592167541")
S = 1 << 42
PI_LO = F("3.141592653589793")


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
    need(all(spec[k] == int(spec[k]) for k in ("deg", "K")), "integer degrees")
    spec["deg"] = int(spec["deg"])
    spec["K"] = int(spec["K"])
    K = spec["K"]
    deg = spec["deg"]
    Q = spec["Q"]
    pop = spec["pop"]
    dom = spec["dom"]
    stage = spec.get("stage", 1)
    amount, lam, typ, count, dims, bands = PARAM[name]
    need(pop == count, "population")
    need(spec.get("lam", 0) == F(lam) and stage == typ, "penalty")
    need(dom == [[F(x), F(y)] for x, y in bands], "domain")
    nd = len(dom)
    hdeg = spec.get("H", deg + 1)
    need(len(Q) == K + 1 and (deg, hdeg, K) == dims, "polynomial degrees")
    mask = list(range(nd * (deg + 1)))
    if nd >= 3:
        mask = [
            i
            for i in mask
            if i < 2 * (deg + 1) or i % (deg + 1) <= (1 if nd == 3 or i // (deg + 1) == 3 else 0)
        ]
    for A in Q:
        need(len(A) == len(mask), "block dimension")
        for i in range(len(A)):
            A[i][i] += F(1, 50000000)
        positive(A)
    x = iter(spec["x"])
    next(x)
    r = boxvar(0, dom[a])
    s = boxvar(1, dom[b])
    c = P({(0, 0, 1): F(1)}) if cls else boxvar(2, (F(clo), F(chi)))
    u = r * r
    v = s * s
    t = r * s * c
    d = u + v - 2 * t
    T = cheb(c, K)

    def basis(z, i, m):
        L, H = dom[i]
        return [p * (i == j) for j in range(nd) for p in cheb((2 * z - L - H) / (H - L), m)]

    H, I = basis(r, a, int(hdeg)), basis(s, b, int(hdeg))
    U, V = basis(r, a, deg), basis(s, b, deg)
    U, V = ([L[i] for i in mask] for L in (U, V))
    W = (B + F(amount)) / 231 + (F(1, 2) + next(x)) * (u + v - 2)
    center = F(17, 2) if pop == -1 else pop
    ca, cb = (int(tag == 0) - center / 22 for tag in (a, b))
    da, db = (int(tag == 2) - F(1, 22) for tag in (a, b))
    rows = [
        (0, u - 1, v - 1),
        (1, r, s),
        (1, r * u, s * v),
        (2, u * (u - F(41, 21)), v * (v - F(41, 21))),
        (3, r * u * (u - F(40, 21)), s * v * (v - F(40, 21))),
    ]
    if pop > 0:
        rows.append((0, ca, cb))
    if nd >= 3:
        rows.append((0, da, db))
    if nd == 4:
        ea, eb = (int(tag == 3) - F(1, 22) for tag in (a, b))
        rows.append((0, ea, eb))
    for k, f, g in rows:
        for h, i in zip(H, I):
            W += next(x) * ((f * T[k] + g / 21) * i + (g * T[k] + f / 21) * h)
    force = sum(next(x) * ((u - t - u * d / 2) * h + (v - t - v * d / 2) * i) for h, i in zip(H, I))
    if pop > 0:
        W += next(x) * (ca + cb)
    if nd >= 3:
        W += next(x) * (da + db)
    if nd == 4:
        W += next(x) * (ea + eb)
    if pop == -1:
        z = next(x)
        need(z >= 0, "count multiplier")
        W -= z * (2 * ca * cb + (ca**2 + cb**2) / 21 - F(49, 924))
    sizes = (count, 21 - count)
    linear = quadratic = d * 0
    if stage == 9:
        for side, m in enumerate(sizes):
            for step in range(1, m // 2):
                sign = int(cls == step) - (1 if m % 2 else 2) * int(cls == m // 2)
                for l in range(int(hdeg) + 1):
                    q = next(x)
                    ix = side * (int(hdeg) + 1) + l
                    if a == b == side:
                        W += q * sign * (H[ix] + I[ix])
        torques = [next(x) for _ in range(9)]
        if cls:
            need(a == b and 1 <= cls <= sizes[a] // 2 and chi == 0, "class domain")
            linear = d * (0 if 2 * cls == sizes[a] else torques[cls - 1 + a * ((count - 1) // 2)])
    need(next(x, None) is None, "parameter count")
    for k, A in enumerate(Q):
        H0 = P()
        for i, row in enumerate(A):
            for j, q in enumerate(row):
                if q:
                    H0 += q * U[i] * V[j]
                    W -= q * (U[i] * U[j] + V[i] * V[j]) / 42
        W -= H0 * T[k]
    if stage == 9:
        need(count == 7, "middle group size")
        A, D, H0, wi, wo = map(F, (".6181", "1.17482", ".0202", ".485", "1.65"))
        ir = ((r - A) ** 2 + (s - A) ** 2) / (count - 1)
        mix = (s - D - H0 * T[count]) ** 2 / count
    if name in ANG:
        side = ANG[name]
        need(spec["side"] == side and (cls == -1) == (a == b == side), "variance group")
        m = sizes[side]
        cost = -(PI_LO**2) * (m - 2) / (3 * m * m) if cls else 0
        if cls:
            quadratic = -F(lam) * d / m
    elif stage == 1:
        cost = 0
    elif stage == 9:
        if b == 2:
            cost = v / 21
        elif cls:
            cost = ir if a == 0 else 0
            quadratic = -F(lam) * d * (wi, wo)[a] / sizes[a]
        else:
            need(a == 0 and b == 1, "cross edge")
            cost = mix
    else:
        raise ArithmeticError("penalty")
    polys = ((W - F(lam) * cost) * d + force, d, d * d)
    return polys if not cls else (*polys, linear, quadratic)


def transform(p, n):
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
    return A, L


def net(p, n):
    A, L = transform(p, n)
    return [A.get(k, 0) * S // L for k in product(*(range(i + 1) for i in n))]


def task(name, entry):
    pol = build(name, *entry)
    n = [max(k[i] for p in pol for k, v in p.items() if v) for i in range(3)]
    if entry[2]:
        import arcs

        n[2] = 23
        a, _, step, seg, _ = entry
        data = [
            arcs.net(p, n, PARAM[name][3], a, step, seg, pol[3:] if i == 0 else ())
            for i, p in enumerate(pol[:3])
        ]
    else:
        data = [net(p, n) for p in pol]
    return " ".join(map(str, [*n, *[v for row in zip(*data) for v in row]])) + "\n"


ANG = {"inner": 0, "outer": 1}
WIDE = [(0, ".82"), (".82", "1.39")]
MID = [(".37", ".82"), (".95", "1.39"), (0, ".14")]
TIGHT = [(".48", ".82"), ("1.01", "1.39"), (0, ".14")]
PARAM = {
    "count": ("-.009", "0", 1, -1, (3, 5, 20), WIDE),
    "six": ("-.009", "0", 1, 6, (3, 5, 19), WIDE),
    "seven": ("-.009", "0", 1, 7, (3, 6, 20), WIDE),
    "ten": ("-.012", "0", 1, 10, (3, 6, 20), WIDE),
    "eleven": ("-.03", "0", 1, 11, (3, 5, 19), WIDE),
    "nineHole": ("-.002", "0", 1, 9, (3, 6, 20), [(".17", ".82"), WIDE[1]]),
    "nine": ("-.006", "0", 1, 8, (3, 6, 19), [(".266", ".82"), WIDE[1], (0, ".17")]),
    "center": ("-.004", "0", 1, 8, (3, 6, 20), [(".14", ".82"), WIDE[1]]),
    "middle": (
        "-.008",
        "0",
        1,
        6,
        (2, 5, 20),
        [(".296", ".82"), WIDE[1], (0, ".14"), (".296", ".37")],
    ),
    "split": ("-.003", "0", 1, 7, (3, 5, 19), [MID[0], WIDE[1], MID[2], (".82", ".95")]),
    "floorI": ("-.008", "0", 1, 6, (2, 5, 19), MID + [(".37", ".486")]),
    "floorO": ("-.0025", "0", 1, 7, (2, 5, 19), MID + [(".95", "1.01")]),
    "inner": (".016", ".25", 1, 7, (2, 5, 19), TIGHT),
    "outer": (".011", ".54", 1, 7, (2, 5, 19), TIGHT),
    "cycle": (".004", ".28", 9, 7, (2, 6, 19), TIGHT),
}


def jobs(name):
    _, _, stage, pop, _, bands = PARAM[name]
    pairs = [(i, j) for i in range(len(bands)) for j in range(i, len(bands)) if i < 2 or i < j]
    if stage == 9:
        import arcs

        return [(a, b, 0, -1, 1) for a, b in pairs if a != b] + [
            (a, a, step, seg, 0)
            for a, m in enumerate((pop, 21 - pop))
            for step in range(1, m // 2 + 1)
            for seg in arcs.segments(pop, a)[1]
        ]
    if name in ANG:
        a = ANG[name]
        pairs.remove((a, a))
        return [(i, j, 0, -1, 1) for i, j in pairs] + [(a, a, -1, j, 0) for j in range(1, 40, 2)]
    if name in ("ten", "eleven"):
        return [(a, b, 0, lo, lo + 1) for a, b in pairs for lo in (-1, 0)]
    return [(a, b, 0, -1, 1) for a, b in pairs]
