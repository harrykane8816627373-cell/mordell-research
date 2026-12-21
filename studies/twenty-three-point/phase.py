"""Integer-only validation of the one-parameter comparison curve."""

import sys, json, math
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "validated-maxima"))
from dyadic import Ball as I, SCALE as S
from fractions import Fraction as F
from hashlib import sha256
import subprocess


def need(test, msg):
    if not test:
        raise ArithmeticError(msg)


need(sha256((HERE.parent/"validated-maxima"/"dyadic.py").read_bytes()).hexdigest() ==
     "94ab5e20011cf2742566e7aaf0af71c41e7fc4254e2320dfb4b3af97fcf07ccc", "arithmetic")
B = F("95.828120004")


def num(x):
    return I.integer(x)


def root(i):
    a = math.isqrt(i * S * S)
    return I(a, a + 1)


zero = num(0)
one = num(1)
p = num(281) / 10000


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


ix = range(23)
edge = [(i, j) for i in ix for j in range(i)]


def sqrt_ball(x):
    need(x.lo >= 0, "nonnegative radicand")
    return I(math.isqrt(x.lo * S), math.isqrt(x.hi * S) + 1)


from functools import lru_cache


@lru_cache(None)
def unit(n):
    if n == 8:
        return C(root(2)/2, root(2)/2)
    if n == 14:
        v = -C(one)
        for _ in range(4):
            v = v * unit(7)
        return v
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


def bases(N):
    need(N == 8, "inner size")
    u = []
    for n in (N, 22-N):
        v = C(one)
        for j in range(n):
            u.append(v)
            v = v * unit(n)
    u.append(C(one))
    return u, [z * C(zero, p if i < N else -p) for i, z in enumerate(u)]


def read_curve(N):
    raw = json.loads((HERE / "path.json").read_text())
    q = [[C(I.dyadic(a, 280), I.dyadic(b, 280)) for a, b in r] for r in raw["Q"]]
    tau = [[I.dyadic(z, 280) for z in r] for r in raw["T"]]
    need(
        len(q) == len(tau) == 77
        and all(len(r) == 23 for r in q)
        and all(len(r) == 2 for r in tau),
        "series dimensions",
    )
    # Enforce the gauge by construction, including at nonzero phases.
    for row in q:
        for start, stop in [(0, N), (N, 22)]:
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
        [q[k][i].conj() * (-num(22) / 2) + C(zero, tau[k][i >= N] if i < 22 else zero) for i in ix]
        for k in range(n)
    ]
    tail = 0
    for i, j in edge:
        D = [r[i] - r[j] for r in Z]
        # Formal inverse through degree 76, then check every coefficient of D * inv - 1.
        a = D[0].inv()
        inv = [a]
        for k in range(1, n):
            inv.append(-a * sum((D[l] * inv[k - l] for l in range(1, k + 1)), C()))
        err = 0
        for k in range(2 * n):
            coeff = sum((D[k - l] * inv[l] for l in range(max(0, k - n), min(n - 1, k) + 1)), C())
            err += (coeff - (C(one) if k == 0 else C())).size()
        # |D| > .48 is verified separately on the full interval.
        for z, sign in [(i, 1), (j, -1)]:
            tail += 3 * err + (v[z] * inv[-1]).size()
            for k in range(n):
                t = u[z] * inv[k] + (v[z] * inv[k - 1] if k else C())
                f[k][z] = f[k][z] + t * sign
    error = tail + sum(z.size() for r in f for z in r)
    print("force residual < 2^", error.bit_length() - 384, flush=True)
    need(error * 10**38 < S, "total residual")
    need(
        sum(k * z.size() for k, r in enumerate(q) for z in r) < S, "derivative of local coordinates"
    )
    need(
        sum(z.size() for z in q[0]) + sum(z.size() for r in q[1:] for z in r) < 36 * S,
        "total position size",
    )
    # Supremum over x in [0,1] by interval Horner evaluation on 4000 subintervals.
    t = [r[0] for r in tau]
    need(t[0].magnitude() == 0, "torque vanishes at 0")
    for k in range(4000):
        X = I((k * S) // 4000, -(-(k + 1) * S // 4000))
        y = zero
        for coef in t[:0:-1]:
            y = y * X + coef
        if k < 2400:
            need(y.hi * 10**9 < -6 * S, "negative torque")
        else:
            need(y.hi * 10**10 < 1 * S, "upper torque")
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
    a, b, h, e = 639900, 1186940, 9860, 2340
    err = zero
    for i in ix:
        y = C(num(a) / 10**6) if i != 22 else C()
        if N <= i < 22:
            g = w[i] * w[0].conj()
            f = C(one)
            for _ in range(N):
                f = f * g
            y = C((num(b) + f.a * h) / 10**6, f.b * b * e / 10**12)
        err += (y - r[i]).norm()
    return err.hi


def matrix(z, groups):
    # -Hessian/2 plus 15 times the projector onto the gauges
    M = [[num(22 * int(i == j)) / 2 for j in range(46)] for i in range(46)]
    d = {}
    for i, j in edge:
        y = z[i] - z[j]
        d[i, j] = y.norm()
        inv = y.inv()
        a = inv * inv
        for i0, j0, sign in [(i, i, 1), (j, j, 1), (i, j, -1), (j, i, -1)]:
            M[i0][j0] += sign * a.a
            M[i0 + 23][j0 + 23] -= sign * a.a
            M[i0 + 23][j0] -= sign * a.b
            M[i0][j0 + 23] -= sign * a.b
    for g in groups:
        t = [-y.b for y in g] + [y.a for y in g]
        mass = sum(y.norm() for y in g)
        for i in range(46):
            if not t[i].magnitude():
                continue
            for j in range(46):
                if t[j].magnitude():
                    M[i][j] += 15 * t[i] * t[j] / mass
    return M, d


A = 1 << 41


def lower(M):
    # Floor midpoints; subtract a row sum bound on the symmetric error.
    T = [[((v.lo + v.hi) * A) // (2 * S) for v in r] for r in M]
    for i, r in enumerate(M):
        T[i][i] -= sum(((v.hi - v.lo) * A) // (2 * S) + 2 for v in r)
    need(T == list(map(list, zip(*T))), "matrix symmetry")
    return T


def eliminate(M):
    """Rounded Schur lower bounds with a row-sum penalty at each pivot."""
    for k in range(len(M)):
        pivot = M[k][k]
        need(pivot > 0, f"nonpositive pivot {k}")
        for i in range(k+1, len(M)):
            row = M[i]
            for j in range(k+1, i+1):
                row[j] -= row[k]*M[j][k] // pivot
            row[i] -= len(M)


def curvature(z, w, N):
    G = [w[:N] + [C()] * (23 - N), [C()] * N + w[N:22] + [C()]]
    H, d = matrix(z, G)
    return lower(H), d
def weight(d):
    """Upper bound (scaled by A) for 2 integral s^3/(d * |edge(s)|^2)."""
    from fractions import Fraction as F

    D = F(d, S)
    r = F(math.isqrt(d * 10**16 // S), 10**8)
    need(r > F(".48") and r * r <= D, "lower length")
    total = 0
    for i in range(128):
        t, q = F(i, 128), F(i + 1, 128)
        reverse = (r - F(".149") * q) ** 2
        chord = (1 - q) * D + t * F(4, 22) - F(".0221") * q * (1 - t)
        x = A * (q**4 - t**4) / (2 * D * max(reverse, chord))
        total += x.numerator // x.denominator + 1
    return total


def fourth(B, distances, exe):
    # m_ab = v_a v_b, a>=b. Prove 77 * (v' B v) * ||v||^2 >=
    # sum(weight_e * ||L_e v||^4); B and weights are scaled by A.
    def idx(i, j):
        i, j = max(i, j), min(i, j)
        return i * (i + 1) // 2 + j

    M = [[0] * 1081 for _ in range(1081)]
    for k in range(46):
        for i in range(46):
            row = M[idx(i, k)]
            for j in range(46):
                row[idx(j, k)] += 770 * B[i][j]

    for (i, j), d in distances.items():
        w = weight(d)
        x = [(i, 1), (j, -1)]
        y = [(i + 23, 1), (j + 23, -1)]

        def product(a, b):
            return [(idx(r, s), c * f) for r, c in a for s, f in b]

        xx, yy, xy = product(x, x), product(y, y), product(x, y)
        for factor, terms in [(3, xx + yy), (7, xx + [(a, -b) for a, b in yy]), (28, xy)]:
            for a, c in terms:
                for b, f in terms:
                    M[a][b] -= factor * w * c * f
    need(M == list(map(list, zip(*M))), "quartic symmetry")
    src = "\n".join(" ".join(map(str,row[:i+1])) for i,row in enumerate(M))+"\n"
    result = subprocess.run([exe], input=src, text=True, capture_output=True, check=True)
    words = result.stdout.split()
    need(words[:2] == ["PASS","1081"] and int(words[2]) > 0, "quartic")
    return int(words[2])


def scan(q, panel, exe, parts=80):
    # Bound curvature by linear interpolation from the endpoints.
    need(0 <= panel < 4 and parts % 4 == 0 and parts >= 80, "phase panels")
    for i in ix:
        for order, limit in enumerate((1210,7,4)):
            total = sum((1,k,k*(k-1))[order]*row[i].size() for k,row in enumerate(q))
            need(total*1000 < S*limit, "coordinate series bound")
    w, _, z, _ = world(q, (2*panel+1)*one/8, 8)
    ref = curvature(z, w, 8)[0]
    distances = {e:10*S for e in edge}
    err = 0
    end = (panel+1)*(parts//4)
    for k in range(panel*(parts//4), end+1):
        x = I(k*S//parts, -(-min(k+1,end)*S//parts))
        w, r, z, _ = world(q, x, 8)
        a = sum(y.a for y in r[:8])
        need(5*S < a.lo <= a.hi < 6*S, "inner sum")
        err = max(err, template(w, r, 8))
        for i,j in edge:
            distances[i,j] = min(distances[i,j],(z[i]-z[j]).norm().lo)
        w, _, z, _ = world(q, k*one/parts, 8)
        T, _ = curvature(z, w, 8)
        for i in range(46):
            T[i][i] -= A//500+1
        eliminate([[T[i][j]-(A//4 if i==j else 0) for j in range(46)] for i in range(46)])
        eliminate([[100*T[i][j]-87*ref[i][j] for j in range(46)] for i in range(46)])
    val = math.isqrt(err*10**12//S)+1
    need(val <= 2100, "template error")
    pivot = fourth(ref, distances, exe)
    return dict(panel=panel, segments=parts//4, template_error_millionths=val,
                min_length_millionths=math.isqrt(min(distances.values())*10**12//S),
                min_quartic_pivot=pivot)


def exp_bounds(x):
    term = total = F(1)
    for j in range(1,221):
        term = term*x/j
        total += term
    need(0 < x < 96, "exp argument")
    return total, total+term*x/221/(1-x/222)


def candidate(q):
    # Exact symmetries of the approximation in local coordinates.
    for group in (q[0][:8],q[0][8:22]):
        n = len(group)
        for i,v in enumerate(group):
            need((v-group[(i+n//2)%n]).size()==0 and
                 (v-group[-i].conj()).size()==0, "half turn and conjugation")
    need(q[0][22].size()==0, "center")
    w, r, z, _ = world(q, zero, 8)
    f = [p*(-11) for p in z]
    for i,j in edge:
        v = z[i]-z[j]
        need(100*v.norm().lo > 23*S, "lower length at peak")
        t = v.inv().conj()
        f[i] = f[i]+t
        f[j] = f[j]-t
    need(sum(v.size() for v in f)*10**80 < S, "peak force")
    need((sum(v.norm() for v in z)-23).magnitude()*10**80 < S, "mass")
    H = lower(matrix(z,[z])[0])
    for i in range(46):
        H[i][i] -= (4*A)//10**7+1
    eliminate(H)
    # Interval for the exact maximum on a section. The proof gives distance < 10^-73.
    err = S//10**73+1
    exact = [C(v.a+I(-err,err),v.b+I(-err,err)) for v in z]
    D = one
    for i,j in edge:
        D *= (exact[i]-exact[j]).norm()
    L = D.lo*10**24//S
    need(D.hi*10**24 < (L+1)*S and D.lo*10**24 > L*S, "product")
    need(D.lo > S*exp_bounds(B)[1] and D.hi < S*exp_bounds(B+F(2,10**10))[0],
         "log interval")
    classes = [[0,4],[1,3,5,7],[2,6],[8,15],[9,14,16,21],[10,13,17,20],
               [11,12,18,19],[22]]
    need(sorted(sum(classes,[])) == list(ix), "radius orbits")
    radii = [sqrt_ball(v.norm()) for v in exact]
    need(all(v.lo*10**12//S == v.hi*10**12//S for v in radii), "radius floors")
    for i,j in edge:
        if not any(i in group and j in group for group in classes):
            need(radii[i].hi < radii[j].lo or radii[j].hi < radii[i].lo, "distinct radii")
    need(all(639*S < 1000*v.lo <= 1000*v.hi < 641*S for v in radii[:8]),"inner shell")
    need(all(1177*S < 1000*v.lo <= 1000*v.hi < 1197*S for v in radii[8:22]),"outer shell")
    return {"floor_delta_times_10^24":str(L), "classes":classes,
            "radius_floors_times_10^12":[radii[c[0]].lo*10**12//S for c in classes]}
