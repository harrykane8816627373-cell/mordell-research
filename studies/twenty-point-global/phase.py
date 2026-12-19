"""Integer-only validation of the one-parameter comparison curve."""

import sys, json, math
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "validated-maxima"))
from dyadic import Ball as I, SCALE as S
from kernels import need


def num(x):
    return I.integer(x)


def root(i):
    a = math.isqrt(i * S * S)
    return I(a, a + 1)


zero = num(0)
one = num(1)
p = num(203) / 10000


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


ix = range(20)
edge = [(i, j) for i in ix for j in range(i)]


def sqrt_ball(x):
    need(x.lo >= 0, "nonnegative radicand")
    return I(math.isqrt(x.lo * S), math.isqrt(x.hi * S) + 1)


from functools import lru_cache


@lru_cache(None)
def unit(n):
    if n == 6:
        return C(one / 2, root(3) / 2)
    if n == 12:
        return C(root(3) / 2, one / 2)
    need(n in (7, 13), "odd order")

    def sign(x):
        c = I(x)
        a, b = one, c
        total = one + 2 * c
        for _ in range(2, n // 2 + 1):
            a, b = b, 2 * c * b - a
            total += 2 * b
        need(total.lo > 0 or total.hi < 0, "cosine bisection")
        return total.lo > 0

    lo, hi = [v * S // 100 for v in ((62, 63) if n == 7 else (88, 89))]
    need(not sign(lo) and sign(hi), "cosine bracket")
    while hi - lo > 2**30:
        mid = (lo + hi) // 2
        if sign(mid):
            hi = mid
        else:
            lo = mid
    c = I(lo, hi)
    return C(c, sqrt_ball(one - c.square()))


def bases(N):
    u = []
    for n in (N, 19 - N):
        v = unit(12) if n == 6 else C(one)
        for j in range(n):
            u.append(v)
            v = v * unit(n)
    u.append(C(one))
    return u, [z * C(zero, p if i < N else -p) for i, z in enumerate(u)]


def read_curve(N):
    raw = json.loads((HERE / f"path{N}.json").read_text())
    q = [[C(I.dyadic(a, 280), I.dyadic(b, 280)) for a, b in r] for r in raw["Q"]]
    tau = [[I.dyadic(z, 280) for z in r] for r in raw["T"]]
    need(
        len(q) == len(tau) == 101
        and all(len(r) == 20 for r in q)
        and all(len(r) == 2 for r in tau),
        "series dimensions",
    )
    # Enforce the gauge by construction, including at nonzero phases.
    for row in q:
        for start, stop in [(0, N), (N, 19)]:
            row[stop - 1].b = -sum(z.b for z in row[start : stop - 1])
    return q, tau


def series(q, tau, N):
    u, v = bases(N)
    n = len(q)
    # D_ij = U_i q_i - U_j q_j, where U_i=(1-ipx)w_i.
    Z = [
        [u[i] * row[i] + (v[i] * q[k - 1][i] if k else C()) for i in ix] for k, row in enumerate(q)
    ]
    Z.append([v[i] * q[-1][i] for i in ix])
    f = [
        [q[k][i].conj() * (-num(19) / 2) + C(zero, tau[k][i >= N] if i < 19 else zero) for i in ix]
        for k in range(n)
    ]
    tail = 0
    for i, j in edge:
        D = [r[i] - r[j] for r in Z]
        # Formal inverse through degree 100, then check every coefficient of D * inv - 1.
        a = D[0].inv()
        inv = [a]
        for k in range(1, n):
            inv.append(-a * sum((D[l] * inv[k - l] for l in range(1, k + 1)), C()))
        err = 0
        for k in range(2 * n):
            coeff = sum((D[k - l] * inv[l] for l in range(max(0, k - n), min(n - 1, k) + 1)), C())
            err += (coeff - (C(one) if k == 0 else C())).size()
        # |D| > .54 is verified separately on the full interval.
        for z, sign in [(i, 1), (j, -1)]:
            tail += 2 * err + (v[z] * inv[-1]).size()
            for k in range(n):
                t = u[z] * inv[k] + (v[z] * inv[k - 1] if k else C())
                f[k][z] = f[k][z] + t * sign
    error = tail + sum(z.size() for r in f for z in r)
    print("force residual < 2^", error.bit_length() - 384, flush=True)
    need(error * 10**53 < S, "total residual")
    need(
        sum(k * z.size() for k, r in enumerate(q) for z in r) < S, "derivative of local coordinates"
    )
    need(
        sum(z.size() for z in q[0]) + sum(z.size() for r in q[1:] for z in r) < 22 * S,
        "total position size",
    )
    # Supremum over x in [0,1] by interval Horner evaluation on 1000 subintervals.
    t = [r[0] for r in tau]
    need(t[0].magnitude() == 0, "torque vanishes at 0")
    for k in range(1000):
        X = I((k * S) // 1000, -(-(k + 1) * S // 1000))
        y = zero
        for coef in t[:0:-1]:
            y = y * X + coef
        if N == 7:
            need(y.magnitude() * 10**7 < S, "small rival torque")
        elif k < 600:
            need(y.hi * 10**11 < -38 * S, "negative torque")
        else:
            need(y.hi * 10**12 < 10 * S, "upper torque")
    return error.bit_length() - 384


def evaluate(q, x):
    r = [C() for i in ix]
    for row in reversed(q):
        r = [z + xj * x for z, xj in zip(row, r)]
    return r


def world(q, x, N):
    u = bases(N)[0]
    rho = C(one, p * x) * C(one, -p * x).inv()
    w = [z * rho if i < N else z for i, z in enumerate(u)]
    r = evaluate(q, x)
    return w, r, [a * b for a, b in zip(w, r)], rho


def template(w, r, N):
    a, b, h, e = [(609000, 1168700, 27500, 5600), (649800, 1191500, 12700, 5900)][N - 6]
    err = zero
    for i in ix:
        y = C(num(a) / 10**6) if i != 19 else C()
        if N <= i < 19:
            g = w[i] * w[0].conj()
            f = C(one)
            for _ in range(N):
                f = f * g
            y = C((num(b) + f.a * h) / 10**6, f.b * b * e / 10**12)
        err += (y - r[i]).norm()
    return err.hi


def matrix(z, groups):
    # -Hessian/2 plus 15 times the projector onto the gauges
    M = [[num(19 * int(i == j)) / 2 for j in range(40)] for i in range(40)]
    d = {}
    for i, j in edge:
        y = z[i] - z[j]
        d[i, j] = y.norm()
        inv = y.inv()
        a = inv * inv
        for i0, j0, sign in [(i, i, 1), (j, j, 1), (i, j, -1), (j, i, -1)]:
            M[i0][j0] += sign * a.a
            M[i0 + 20][j0 + 20] -= sign * a.a
            M[i0 + 20][j0] -= sign * a.b
            M[i0][j0 + 20] -= sign * a.b
    for g in groups:
        t = [-y.b for y in g] + [y.a for y in g]
        mass = sum(y.norm() for y in g)
        for i in range(40):
            if not t[i].magnitude():
                continue
            for j in range(40):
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


def curvature(z, w, N):
    G = [w[:N] + [C()] * (20 - N), [C()] * N + w[N:19] + [C()]]
    H, d = matrix(z, G)
    return lower(H), d


def weight(d):
    """Upper bound (scaled by A) for 2 integral s^3/(d * |edge(s)|^2)."""
    from fractions import Fraction as F

    D = F(d, S)
    r = F(math.isqrt(d * 10**16 // S), 10**8)
    need(r > F(".54") and r * r <= D, "lower length")
    total = 0
    for i in range(128):
        t, q = F(i, 128), F(i + 1, 128)
        reverse = (r - F(".305") * q) ** 2
        chord = (1 - q) * D + t * F(4, 19) - F(".093") * q * (1 - t)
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


def fourth(B, distances):
    # m_ab = v_a v_b, a>=b. Prove 19 * (v' B v) * ||v||^2 >=
    # sum(weight_e * ||L_e v||^4); B and weights are scaled by A.
    def idx(i, j):
        i, j = max(i, j), min(i, j)
        return i * (i + 1) // 2 + j

    M = [[0] * 820 for _ in range(820)]
    for k in range(40):
        for i in range(40):
            row = M[idx(i, k)]
            for j in range(40):
                row[idx(j, k)] += 190 * B[i][j]

    for (i, j), d in distances.items():
        w = weight(d)
        x = [(i, 1), (j, -1)]
        y = [(i + 20, 1), (j + 20, -1)]

        def product(a, b):
            return [(idx(r, s), c * f) for r, c in a for s, f in b]

        xx, yy, xy = product(x, x), product(y, y), product(x, y)
        for factor, terms in [(3, xx + yy), (7, xx + [(a, -b) for a, b in yy]), (28, xy)]:
            for a, c in terms:
                for b, f in terms:
                    M[a][b] -= factor * w * c * f
    need(M == list(map(list, zip(*M))), "quartic symmetry")
    rounded_ldl(M)


def scan(q, N, parts=192):
    err = 0
    w, _, z, _ = world(q, one / 2, N)
    B = curvature(z, w, N)[0]
    distances = {e: 10 * S for e in edge}
    for k in range(parts):
        x = I(k * S // parts, -(-(k + 1) * S // parts))
        w, r, z, rho = world(q, x, N)
        a = sum(y.a for y in r[:N])
        need(a.lo * 10 > 36 * S and a.hi < 5 * S, "inner sum")
        err = max(err, template(w, r, N))
        T, d = curvature(z, w, N)
        eliminate([[T[i][j] - (A // 4 if i == j else 0) for j in range(40)] for i in range(40)])
        eliminate([[100 * T[i][j] - 89 * B[i][j] for j in range(40)] for i in range(40)])
        for e in edge:
            distances[e] = min(distances[e], d[e].lo)
    val = math.isqrt(err * 10**12 // S) + 1
    print("template upper", N, val, flush=True)
    need(val <= [8200, 6000][N - 6], "template accuracy")
    fourth(B, distances)
    return val


if __name__ == "__main__":
    N = int(sys.argv[1])
    q, t = read_curve(N)
    print(series(q, t, N) if len(sys.argv) > 2 else scan(q, N))
