"""Rational polynomial constructor. All decimals read exactly. No optimizer needed."""

from fractions import Fraction as F
from itertools import product
from pathlib import Path
from math import comb, lcm
import json, sys

HERE = Path(__file__).resolve().parent
B = F("64.035234577510")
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
    need(all(spec[k] == int(spec[k]) for k in ("deg","K")), "integer degrees")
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
    hdeg = spec.get("H", deg+1)
    need(len(Q) == K+1 and (deg, hdeg, K) == dims, "polynomial degrees")
    for A in Q:
        need(len(A) == nd * (deg + 1), "block dimension")
        for i in range(len(A)):
            A[i][i] += F(1, 50000000)
        positive(A)
    x = iter(spec["x"])
    next(x)
    r = boxvar(0, dom[a])
    s = boxvar(1, dom[b])
    c = P({(0,0,1): F(1)}) if cls else boxvar(2, (F(clo), F(chi)))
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
    W = (B + F(amount)) / 153 + (F(1, 2) + next(x)) * (u + v - 2)
    center = F(13, 2) if pop == -1 else pop
    ca, cb = (int(tag == 0) - center/18 for tag in (a, b))
    da, db = (int(tag == 2) - F(1,18) for tag in (a, b))
    rows = [
        (0, u - 1, v - 1),
        (1, r, s),
        (1, r * u, s * v),
        (2, u * (u - F(33, 17)), v * (v - F(33, 17))),
        (3, r * u * (u - F(32, 17)), s * v * (v - F(32, 17))),
    ]
    if pop > 0:
        rows.append((0, ca, cb))
    if nd == 3:
        rows.append((0, da, db))
    for k, f, g in rows:
        for h, i in zip(H, I):
            W += next(x) * ((f * T[k] + g / 17) * i + (g * T[k] + f / 17) * h)
    force = sum(next(x) * ((u - t - u * d / 2) * h + (v - t - v * d / 2) * i) for h, i in zip(H, I))
    if pop > 0:
        W += next(x) * (ca + cb)
    if nd == 3:
        W += next(x) * (da + db)
    if pop == -1:
        z = next(x)
        need(z >= 0, "count multiplier")
        W -= z * (2 * ca * cb + (ca**2 + cb**2) / 17 - F(9, 612))
    linear = d * 0
    quadratic = d * 0
    if name == "cycle":
        for side, count in [(0,3),(1,5)]:
            for step in range(1,count):
                sign = int(cls == step) - (2 if side == 0 else 1)*int(cls == count)
                for l in range(int(hdeg)+1):
                    q = next(x)
                    ix = side*(int(hdeg)+1)+l
                    if a == b == side:
                        W += q * sign * (H[ix] + I[ix])
        torques = [next(x) for _ in range(7)]
        if cls:
            need(a == b and chi == 0, "class domain")
            linear = d * (0 if a == 0 and cls == 3 else torques[cls-1+2*a])
    need(next(x, None) is None, "parameter count")
    for k, A in enumerate(Q):
        H0 = P()
        for i, row in enumerate(A):
            for j, q in enumerate(row):
                if q:
                    H0 += q * U[i] * V[j]
                    W -= q * (U[i] * U[j] + V[i] * V[j]) / 34
        W -= H0 * T[k]
    ir = (r - F(".644"))**2 + (s - F(".644"))**2
    mix = (s - F("1.1875") - F(".019") * T[6])**2
    if name == "outer":
        need(spec["aa"] == 0 and spec["bb"] == 1, "variance weight")
        need((cls == -1) == (a == b == 1), "only outer pairs use the variance")
        cost = -3*PI_LO**2/121 if cls else 0
        if cls:
            quadratic = -F(lam)*d/11
    elif stage == 1:
        cost = 0
    elif stage == 6:
        cost = 1 - T[6] if b == 0 else 0
    elif stage == 8:
        cost = v/17 if b == 2 else [ir/5, mix/6, 0][a+b]
    elif stage == 3:
        if b == 2:
            cost = v / 17
        else:
            cost = [ir / 5 + F(".0008") * (1 - T[6]), mix / 6, F(".00015") * (1 - T[11])][a+b]
    elif stage == 9:
        if b == 2:
            cost = v / 17
        elif cls:
            cost = ir / 5 if a == 0 else 0
            quadratic = -F(lam)*d*(F(".48")/6 if a == 0 else F("1.55")/11)
        else:
            need(a == 0 and b == 1, "cross edge")
            cost = (mix + F(".00527") * T[6] + F(".000080631")) / 6
    else:
        raise ArithmeticError("unknown penalty")
    polys = ((W - F(lam) * cost) * d + force, d, d*d)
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
        data = [arcs.net(p, n, a, step, seg, pol[3:] if i == 0 else ())
                for i,p in enumerate(pol[:3])]
    else:
        data = [net(p, n) for p in pol]
    return " ".join(map(str, [*n, *[v for row in zip(*data) for v in row]])) + "\n"


WIDE = [(0,".8"), (".8","1.38")]
HOLE = [(".242",".8"), (".8","1.38")]
MID = [(".345",".8"), (".8","1.38"), (0,".14")]
BAND = [(".48",".8"), (1,"1.38"), (0,".14")]
PARAM = {
    "count": ("-.003", "0", 1, -1, (3,4,16), WIDE),
    "sixhole": ("-.01", "0", 1, 6, (3,5,17), HOLE),
    "sixcore": ("-.001", "0", 1, 5, (2,6,17), HOLE+[(0,".242")]),
    "hole": ("-.005", "0", 1, 7, (3,4,17), HOLE),
    "offset": ("-.003", "0", 1, 6, (2,6,16), HOLE+[(".14",".242")]),
    "radial": (".00955", ".41", 3, 6, (2,6,18), MID),
    "inner": (".01025", ".002", 6, 6, (2,6,18), BAND),
    "outer": (".01135", ".46", 1, 6, (2,5,17), BAND),
    "radius": (".0079", ".49", 8, 6, (2,6,18), BAND),
    "cycle": (".0045", ".25", 9, 6, (2,5,17), [(".515",".773"),("1.039","1.336"),(0,".13")]),
}


def jobs(name):
    if name == "cycle":
        import arcs
        return [(0,1,0,-1,1), (0,2,0,-1,1), (1,2,0,-1,1)] + [
            (a,a,step,seg,0) for a in range(2)
            for step in range(1,(4 if a == 0 else 6)) for seg in arcs.segments(a)[1]]
    if name == "outer":
        return [(i,j,0,-1,1) for i,j in [(0,0),(0,1),(0,2),(1,2)]] + [
            (1,1,-1,j,0) for j in range(1,40,2)]
    pairs = [(0,0), (0,1), (1,1)]
    if len(PARAM[name][-1]) == 3:
        pairs += [(0,2), (1,2)]
    return [(a, b, 0, -1, 1) for a, b in pairs]
