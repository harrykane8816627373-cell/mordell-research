"""Interval validation of the symmetric root and the transverse quartic bound."""

import sys, math, json
from fractions import Fraction as F
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "validated-maxima"))
from dyadic import Ball as I, SCALE as S
from kernels import need, B as baseline


def num(x):
    return I.integer(x)


def root(i):
    a = math.isqrt(i * S * S)
    return I(a, a + 1)


zero = num(0)
one = num(1)


class C:
    __slots__ = ("a", "b")

    def __init__(self, a=zero, b=zero):
        self.a = a
        self.b = b

    def __add__(self, z):
        return C(self.a + z.a, self.b + z.b)

    def __neg__(self):
        return C(-self.a, -self.b)

    def __sub__(self, z):
        return C(self.a - z.a, self.b - z.b)

    def __mul__(self, z):
        if not isinstance(z, C):
            return C(self.a * z, self.b * z)
        return C(self.a * z.a - self.b * z.b, self.b * z.a + self.a * z.b)

    def conj(self):
        return C(self.a, -self.b)

    def norm(self):
        return self.a.square() + self.b.square()

    def inv(self):
        return self.conj() * (1 / self.norm())

    def size(self):
        return self.a.magnitude() + self.b.magnitude()


ix = range(22)
edge = [(i, j) for i in ix for j in range(i)]


def sqrt_ball(x):
    need(x.lo >= 0, "nonnegative radicand")
    return I(math.isqrt(x.lo * S), math.isqrt(x.hi * S) + 1)


from functools import lru_cache


@lru_cache(None)
def unit(n):
    if n == 14:
        return omega
    need(n == 7, "order")

    def sign(x):
        c = I(x)
        a, b = one, c
        total = one + 2 * c
        for _ in range(2, n // 2 + 1):
            a, b = b, 2 * c * b - a
            total += 2 * b
        need(total.lo > 0 or total.hi < 0, "cosine bisection")
        return total.lo > 0

    lo, hi = [v * S // 100 for v in (62, 63)]
    need(not sign(lo) and sign(hi), "cosine bracket")
    while hi - lo > 2**30:
        mid = (lo + hi) // 2
        if sign(mid):
            hi = mid
        else:
            lo = mid
    c = I(lo, hi)
    return C(c, sqrt_ball(one - c.square()))


omega7 = unit(7)
omega = -C(one)
for _ in range(4):
    omega = omega * omega7


def power(x, k):
    p = one
    for _ in range(k):
        p = p * x
    return p


def radial(r):
    # Ri = 4 - 10.5 ri^2 + 7 sum wi/(wi-wj), wi = (+,-,+) ri^7.
    w = [power(t, 7) * s for t, s in zip(r, [1, -1, 1])]
    h = [[zero] * 3 for i in range(3)]
    f = []
    for i in range(3):
        v = num(4) - num(21) / 2 * r[i].square()
        h[i][i] = -21 * r[i]
        for j in range(3):
            if i == j:
                continue
            gap = w[i] - w[j]
            v += 7 * w[i] / gap
            q = 49 * w[i] * w[j] / gap.square()
            h[i][i] -= q / r[i]
            h[i][j] = q / r[j]
        f.append(v)
    return f, h


def symmetric_root():
    t = json.loads((HERE / "radii.json").read_text())
    need(len(t) == 3 and S == 2**384, "input dimensions")
    centers = [num(F(v).numerator) / F(v).denominator for v in t]
    h = S >> 300
    box = [I(x.lo - h, x.hi + h) for x in centers]
    for r, q in zip(box, [61854, 115439, 119485]):
        need((100000 * r - q).magnitude() < S, "radii")
    f = radial(centers)[0]
    M = radial(box)[1]
    for i in range(3):
        need(f[i].magnitude() < h, "fixed point residual")
        need(
            sum((v / 21 + int(i == j)).magnitude() for j, v in enumerate(M[i])) * 10 < 9 * S,
            "contraction bound",
        )
    a, b, c = box
    z = []
    for p in [[a] * 7, [c, b] * 7]:
        unit = C(one)
        for r in p:
            z.append(unit * r)
            unit = unit * (omega7 if len(p) == 7 else omega)
    z.append(C())
    prod = one
    for i, j in edge:
        prod *= (z[i] - z[j]).norm()
    D = (
        7**21
        * power(a * b * c, 56)
        * power(
            (power(a, 7) + power(b, 7)) * (power(b, 7) + power(c, 7)) * (power(c, 7) - power(a, 7)),
            14,
        )
    )
    L = "489242524978967748068785693108177456589.08268667306710274988316199496090957757116870727"
    U = "489242524978967748068785693108177456589.08268667306710274988316199496090957757116870728"
    for val in [D, prod]:
        need(F(L) * S < val.lo <= val.hi < F(U) * S, "product interval")
    term = total = F(1)
    for j in range(1, 181):
        term = term * baseline / j
        total += term
    need(
        0 < baseline < 90 and total + term * baseline / 181 / (1 - baseline / 182) < F(L),
        "baseline",
    )
    return z, [L, U]


def matrix(z, groups):
    # -Hessian/2 plus 15 times the projector onto the rotation directions
    M = [[num(21 * int(i == j)) / 2 for j in range(44)] for i in range(44)]
    d = {}
    for i, j in edge:
        y = z[i] - z[j]
        d[i, j] = y.norm()
        inv = y.inv()
        a = inv * inv
        for i0, j0, sign in [(i, i, 1), (j, j, 1), (i, j, -1), (j, i, -1)]:
            M[i0][j0] += sign * a.a
            M[i0 + 22][j0 + 22] -= sign * a.a
            M[i0 + 22][j0] -= sign * a.b
            M[i0][j0 + 22] -= sign * a.b
    for g in groups:
        t = [-y.b for y in g] + [y.a for y in g]
        mass = sum(y.norm() for y in g)
        for i in range(44):
            if not t[i].magnitude():
                continue
            for j in range(44):
                if t[j].magnitude():
                    M[i][j] += 15 * t[i] * t[j] / mass
    return M, d


A = 1 << 56


def lower(M):
    # Floor midpoints; subtract a row sum bound on the symmetric error.
    T = [[((v.lo + v.hi) * A) // (2 * S) for v in r] for r in M]
    for i, r in enumerate(M):
        T[i][i] -= sum(((v.hi - v.lo) * A) // (2 * S) + 2 for v in r)
    need(T == list(map(list, zip(*T))), "matrix symmetry")
    return T


def eliminate(M):
    """Fraction-free symmetric elimination with positive leading minors."""
    prev = 1
    for j, row in enumerate(M):
        pivot = row[j]
        need(pivot > 0, f"matrix pivot {j}")
        for r in M[j + 1 :]:
            y = r[j]
            for k in range(j + 1, len(M)):
                r[k], rem = divmod(r[k] * pivot - row[k] * y, prev)
                need(rem == 0, "exact division")
        prev = pivot


def weight(d, factor):
    """Upper bound (scaled by A) for 2 integral s^3/(d * |edge(s)|^2)."""
    step, square = (F(".184"), F(".034")) if factor == 45 else (F(".241"), F(".058"))
    D = F(d, S)
    r = F(math.isqrt(d * 10**16 // S), 10**8)
    need(r > F(".51") and r * r <= D, "lower length")
    total = 0
    for i in range(128):
        t, q = F(i, 128), F(i + 1, 128)
        reverse = (r - step * q) ** 2
        chord = (1 - q) * D + t * F(4, 21) - square * q * (1 - t)
        x = A * (q**4 - t**4) / (2 * D * max(reverse, chord))
        total += x.numerator // x.denominator + 1
    return total


def rounded_ldl(M):
    # Use only the lower triangle. Round the Schur complement down entrywise
    # and subtract a row sum error bound to obtain a Loewner lower bound.
    for k in range(len(M)):
        pivot = M[k][k]
        need(pivot > 0, f"quartic Schur pivot {k}")
        nz = [i for i in range(k + 1, len(M)) if M[i][k]]
        for idx, i in enumerate(nz):
            row = M[i]
            x = -row[k]
            for j in nz[: idx + 1]:
                row[j] += (x * M[j][k]) // pivot
            row[i] -= len(nz)


def fourth(B, distances, factor_bound):
    # m_ab = v_a v_b, a>=b. Prove factor_bound * (v' B v) * ||v||^2 >=
    # sum(weight_e * ||L_e v||^4); B and weights are scaled by A.
    def idx(i, j):
        i, j = max(i, j), min(i, j)
        return i * (i + 1) // 2 + j

    M = [[0] * 990 for _ in range(990)]
    for k in range(44):
        for i in range(44):
            row = M[idx(i, k)]
            for j in range(44):
                row[idx(j, k)] += 10 * factor_bound * B[i][j]

    for (i, j), d in distances.items():
        w = weight(d, factor_bound)
        x = [(i, 1), (j, -1)]
        y = [(i + 22, 1), (j + 22, -1)]

        def product(a, b):
            return [(idx(r, s), c * f) for r, c in a for s, f in b]

        xx, yy, xy = product(x, x), product(y, y), product(x, y)
        for factor, terms in [(3, xx + yy), (7, xx + [(a, -b) for a, b in yy]), (28, xy)]:
            for a, c in terms:
                for b, f in terms:
                    M[a][b] -= factor * w * c * f
    need(M == list(map(list, zip(*M))), "quartic symmetry")
    rounded_ldl(M)


def reference(j, row):
    # u = tan(t/2) with t the angle between the groups.
    u = num(113 * (2 * j + 1)) / (1000 * 512)
    rho = C(one, u) * C(one, -u).inv()
    a, c, b, y = [num(x) / 10**13 for x in row]
    p = [C(a)] * 7 + [C(c, y), C(b, -y)] * 7 + [C()]
    w = []
    for first, factor, n in [(rho, omega7, 7), (C(one), omega, 14)]:
        for _ in range(n):
            w.append(first)
            first = first * factor
    w.append(C(one))
    z = [r * v for r, v in zip(p, w)]
    G = [w[:7] + [C()] * 15, [C()] * 7 + w[7:21] + [C()]]
    H, d = matrix(z, G)
    rot = C(one)
    for _ in range(7):
        rot = rot * rho
    alt = rot.a * 2020 / 100000
    base = num(117482) / 100000
    err = 7 * (
        (a - num(61810) / 100000).square()
        + (c - base - alt).square()
        + (b - base + alt).square()
        + 2 * y.square()
    )
    need(err.hi * 10**6 < 15**2 * S, "reference profile")
    return z, G, lower(H), d, u


def scan(z0, L):
    rows = json.loads((HERE / "references.json").read_text())
    need(
        len(rows) == 256
        and all(len(row) == 4 and all(type(x) is int for x in row) for row in rows),
        "full mesh",
    )
    T = reference(127, rows[127])[2]
    least = {e: 10 * S for e in edge}
    far = 0
    for j, row in enumerate(rows):
        z, G, H, d, u = reference(j, row)
        eliminate(
            [[H[h][k] - ((3 * A) // 5 + 1 if h == k else 0) for k in range(44)] for h in range(44)]
        )
        eliminate([[100 * H[h][k] - 67 * T[h][k] for k in range(44)] for h in range(44)])
        f = [v * (-num(21) / 2) for v in z]
        prod = one
        for e in edge:
            i, k = e
            least[e] = min(least[e], d[e].lo)
            prod *= d[e]
            v = (z[i] - z[k]) * (1 / d[e])
            f[i] = f[i] + v
            f[k] = f[k] - v
        # Orthogonal projection onto the two group rotation normals.
        for g, n in zip(G, [7, 14]):
            tau = sum((v * w.conj()).b for v, w in zip(f, g)) / n
            need(tau.magnitude() * 1000 < 10 * S, "torque")
            f = [v - w * C(zero, tau) for v, w in zip(f, g)]
        need(sum(v.norm() for v in f).hi * 10**16 < S, "projected force")
        if u.hi * 1000 < 18 * S:
            need(
                sum((v - w).norm() for v, w in zip(z, z0)).hi * 10**6 < 64**2 * S, "near references"
            )
        else:
            q = sum(v.norm() for v in z)
            upper = prod * L.denominator / L.numerator - 1 - num(21) / 2 * (q - 22)
            need(upper.hi * 10000 < -4 * S, "far references")
            far += 1
    print("Reference tests passed, far cells:", far, flush=True)
    fourth(T, least, 21)
    return far


def validate():
    z, interval = symmetric_root()
    H, d = matrix(z, [z])
    T = lower(H)
    eliminate([[T[i][j] - (A // 10 + 1 if i == j else 0) for j in range(44)] for i in range(44)])
    far = scan(z, F(interval[0]))
    fourth(T, {k: v.lo for k, v in d.items()}, 45)
    return interval, far


if __name__ == "__main__":
    print(validate())
