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
p = num(29) / 1000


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


ix = range(17)
edge = [(i, j) for i in ix for j in range(i)]


def sqrt_ball(x):
    need(x.lo >= 0, "nonnegative radicand")
    return I(math.isqrt(x.lo * S), math.isqrt(x.hi * S) + 1)


# The largest nontrivial cosine is the zero in [.84, .85].
def cos11():
    def sign(n):
        # S^5 times (1+2 sum_{k=1}^5 T_k(n/S))
        a, b = S*S, n
        total = S + 2*b
        for _ in range(2, 6):
            a, b = b, 2*n*b - a
            total = total*S + 2*b
            a *= S*S
        return total

    lo, hi = (84*S)//100, (85*S)//100
    need(sign(lo)<0<sign(hi), "11th root bracket")
    while hi - lo > 1:
        v = (lo+hi)//2
        if sign(v)>0:
            hi = v
        else:
            lo = v
    return I(lo, hi)


c = cos11()
omega = C(c, sqrt_ball(one - c.square()))
c5 = (root(5) - one) / 4
omega5 = C(c5, sqrt_ball(one - c5.square()))
u = [C(-one)]
for j in range(4):
    u.append(u[-1] * omega5)
u.append(C(one))
for j in range(10):
    u.append(u[-1] * omega)
u.append(C(one))
v = [z * C(zero, p if i < 5 else -p) for i, z in enumerate(u)]


def read_curve():
    raw = json.loads((HERE / "path.json").read_text())
    q = [[C(I.dyadic(a, 280), I.dyadic(b, 280)) for a, b in r] for r in raw["Q"]]
    tau = [[I.dyadic(z, 280) for z in r] for r in raw["T"]]
    need(
        len(q) == len(tau) == 101 and all(len(r) == 17 for r in q) and all(len(r) == 2 for r in tau),
        "series dimensions",
    )
    # Enforce the gauge by construction, including at nonzero phases.
    for row in q:
        for start, stop in [(0, 5), (5, 16)]:
            row[stop - 1].b = -sum(z.b for z in row[start : stop - 1])
    return q, tau


def series(q, tau):
    n = len(q)
    # D_ij = U_i q_i - U_j q_j, where U_i=(1-ipx)w_i.
    Z = [
        [u[i] * row[i] + (v[i] * q[k - 1][i] if k else C()) for i in ix] for k, row in enumerate(q)
    ]
    Z.append([v[i] * q[-1][i] for i in ix])
    f = [[q[k][i].conj() * (-num(8)) + C(zero, tau[k][i >= 5] if i < 16 else zero) for i in ix] for k in range(n)]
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
        # |D| >= .59 is verified separately on the full interval.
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
        sum(z.size() for z in q[0]) + sum(z.size() for r in q[1:] for z in r) < 18 * S,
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
        if k < 600:
            need(y.hi * 10000000 < -S, "negative torque")
        else:
            need(y.hi * 10**9 < 6*S, "upper torque")
    return error.bit_length() - 384


def evaluate(q, x):
    r = [C() for i in ix]
    for row in reversed(q):
        r = [z + xj * x for z, xj in zip(row, r)]
    return r


def world(q, x):
    rho = C(one, p * x) * C(one, -p * x).inv()
    w = [z * rho if i < 5 else z for i, z in enumerate(u)]
    r = evaluate(q, x)
    return w, r, [a * b for a, b in zip(w, r)], rho


def template(w, r, rho):
    # Coordinates relative to the regular polygons
    err = zero
    for i in ix:
        y = C(num(617) / 1000) if i != 16 else C()
        if 5 <= i < 16:
            g = w[i] * rho.conj()
            h = -(g * g * g * g * g)
            y = C(num(1171) / 1000 + h.a * 335 / 10000, h.b * 16394 / 1000000)
        err += (y - r[i]).norm()
    return err.hi


def matrix(z, groups):
    # -Hessian/2 plus 15 times the projector onto the gauges
    M = [[num(8 * int(i == j)) for j in range(34)] for i in range(34)]
    d = {}
    for i, j in edge:
        y = z[i] - z[j]
        d[i, j] = y.norm()
        inv = y.inv()
        a = inv * inv
        for i0, j0, sign in [(i, i, 1), (j, j, 1), (i, j, -1), (j, i, -1)]:
            M[i0][j0] += sign * a.a
            M[i0 + 17][j0 + 17] -= sign * a.a
            M[i0 + 17][j0] -= sign * a.b
            M[i0][j0 + 17] -= sign * a.b
    for g in groups:
        t = [-y.b for y in g] + [y.a for y in g]
        mass = sum(y.norm() for y in g)
        for i in range(34):
            if not t[i].magnitude():
                continue
            for j in range(34):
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


def eliminate(M, inverse=False):
    """Fraction-free Gauss-Jordan. Positive pivots are leading principal minors."""
    n = len(M)
    prev = 1
    T = [r[:] + ([int(i == j) for j in range(n)] if inverse else []) for i, r in enumerate(M)]
    for j in range(n):
        row = T[j]
        piv = row[j]
        need(piv > 0, "positive pivot " + str(j))
        for i, r in enumerate(T):
            if i == j or (i < j and not inverse):
                continue
            y = r[j]
            for l in range(j + 1, len(r)):
                val = r[l] * piv - row[l] * y
                r[l] = val // prev
                need(r[l] * prev == val, "exact division")
        prev = piv
    if inverse:
        V = [r[n:] for r in T]
        need(V == list(map(list, zip(*V))), "inverse symmetry")
        need(
            all(
                sum(a * b for a, b in zip(r, s)) == prev * int(i == j)
                for i, r in enumerate(M)
                for j, s in enumerate(V)
            ),
            "inverse product",
        )
        return V, prev


def curvature(z, w):
    G = [w[:5] + [C()] * 12, [C()] * 5 + w[5:16] + [C()]]
    H, d = matrix(z, G)
    # T / A is a uniform lower bound on H over the interval.
    T = lower(H)
    for i in range(34):
        T[i][i] -= A // 4
    eliminate(T)
    for i in range(34):
        T[i][i] += A // 4
    V, det = eliminate(T, True)
    W = [[0] * 17 for i in ix]
    for i, j in edge:
        D = d[i, j].lo
        need(D * 10000 > 3481 * S, "minimum distance")

        def diff(a, b):
            return V[i + a][i + b] + V[j + a][j + b] - V[i + a][j + b] - V[j + a][i + b]

        a, b, c = diff(0, 0), diff(0, 17), diff(17, 17)
        # Round up A times the largest eigenvalue of the compressed inverse
        # divided by d_ij^2, with d_ij the squared distance.
        l = a + c + math.isqrt((a - c) ** 2 + 4 * b * b) + 1
        coef = (l * A * A * S * S) // (2 * det * D * D) + 1
        W[i][i] += coef
        W[j][j] += coef
        W[i][j] -= coef
        W[j][i] -= coef
    eliminate([[70 * A * int(i == j) - W[i][j] for j in ix] for i in ix])


def scan(q, N):
    err = 0
    for k in range(N):
        x = I(k * S // N, -(-(k + 1) * S // N))
        w, r, z, rho = world(q, x)
        a = sum(y.a for y in r[:5])
        need(a.lo * 10 > 30 * S and a.hi * 10 < 32 * S, "inner sum")
        err = max(err, template(w, r, rho))
        curvature(z, w)
    print(
        "template error below",
        math.isqrt(err * 10**12 // S) + 1,
        "millionths on",
        N,
        "intervals",
        flush=True,
    )
    need(err * 10**6 < 23**2 * S, "template error < .023")
    return math.isqrt(err * 10**12 // S) + 1


if __name__ == "__main__":
    q, tau = read_curve()
    if "force" in sys.argv:
        series(q, tau)
    if sys.argv[-1].isdigit():
        scan(q, int(sys.argv[-1]))
