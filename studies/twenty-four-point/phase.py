"""Integer-only validation of the 24-point reference configuration."""

import sys, json, math
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "validated-maxima"))
from dyadic import Ball as I, SCALE as S
from fractions import Fraction as F
from hashlib import sha256


def need(test, msg):
    if not test:
        raise ArithmeticError(msg)


need(sha256((HERE.parent/"validated-maxima"/"dyadic.py").read_bytes()).hexdigest() ==
     "94ab5e20011cf2742566e7aaf0af71c41e7fc4254e2320dfb4b3af97fcf07ccc", "arithmetic")
B = F("102.8614185806")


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


ix = range(24)
edge = [(i, j) for i in ix for j in range(i)]


def sqrt_ball(x):
    need(x.lo >= 0, "nonnegative radicand")
    return I(math.isqrt(x.lo * S), math.isqrt(x.hi * S) + 1)


from functools import lru_cache


@lru_cache(None)
def unit(n):
    if n == 2:
        return -C(one)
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


def matrix(z, groups):
    # -Hessian/2 plus 15 times the projector onto the gauges
    M = [[num(23 * int(i == j)) / 2 for j in range(48)] for i in range(48)]
    d = {}
    for i, j in edge:
        y = z[i] - z[j]
        d[i, j] = y.norm()
        inv = y.inv()
        a = inv * inv
        for i0, j0, sign in [(i, i, 1), (j, j, 1), (i, j, -1), (j, i, -1)]:
            M[i0][j0] += sign * a.a
            M[i0 + 24][j0 + 24] -= sign * a.a
            M[i0 + 24][j0] -= sign * a.b
            M[i0][j0 + 24] -= sign * a.b
    for g in groups:
        t = [-y.b for y in g] + [y.a for y in g]
        mass = sum(y.norm() for y in g)
        for i in range(48):
            if not t[i].magnitude():
                continue
            for j in range(48):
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


def exp_bounds(x):
    term = total = F(1)
    for j in range(1,221):
        term = term*x/j
        total += term
    need(0 < x < 103, "exp argument")
    return total, total+term*x/221/(1-x/222)


def peak():
    raw = json.loads((HERE/"peak.json").read_bytes())
    z = [C(I.dyadic(a,300), I.dyadic(b,300)) for a,b in raw]
    need(len(z) == 24 and z[0].a.lo > 0 and z[22].a.lo > 0, "peak order")
    for group in (z[:8], z[8:22], z[22:]):
        n = len(group)
        for i,v in enumerate(group):
            need((v+group[(i+n//2)%n]).size() == 0 and
                 (v-group[-i].conj()).size() == 0, "half turn and reflection")
    f = [v*(-num(23)/2) for v in z]
    for i,j in edge:
        v = z[i]-z[j]
        need(5*v.norm().lo > S, "peak distance")
        t = v.inv().conj()
        f[i] = f[i]+t
        f[j] = f[j]-t
    need(sum(v.size() for v in f)*10**86 < S, "force residual")
    need((sum(v.norm() for v in z)-24).magnitude()*10**86 < S, "mass")
    H = lower(matrix(z,[z])[0])
    for i in range(48):
        H[i][i] -= (3*A)//100+1
    eliminate(H)
    err = S//10**82+1
    exact = [C(v.a+I(-err,err),v.b+I(-err,err)) for v in z]
    D = one
    for i,j in edge:
        D *= (exact[i]-exact[j]).norm()
    L = D.lo*10**30//S
    need(L*S < D.lo*10**30 <= D.hi*10**30 < (L+1)*S, "product interval")
    need(D.lo > S*exp_bounds(B)[1] and D.hi < S*exp_bounds(B+F(2,10**11))[0], "log interval")
    classes = [[0,4],[1,3,5,7],[2,6],[8,15],[9,14,16,21],[10,13,17,20],
               [11,12,18,19],[22,23]]
    need(sorted(sum(classes,[])) == list(ix), "radius orbits")
    radii = [sqrt_ball(v.norm()) for v in exact]
    need(all(v.lo*10**12//S == v.hi*10**12//S for v in radii), "radii")
    for i,j in edge:
        if not any(i in group and j in group for group in classes):
            need(radii[i].hi < radii[j].lo or radii[j].hi < radii[i].lo, "different radii")
    need(all(radii[22].hi < v.lo for v in radii[:22]), "innermost pair")
    return {"floor_product_times_10^30":str(L), "classes":classes,
            "radius_floors_times_10^12":[radii[c[0]].lo*10**12//S for c in classes]}


if __name__ == "__main__":
    print(peak())


def mesh_input():
    def round_nearest(t):
        a = (t.lo*2**49 + S//2)//S
        need(a == (t.hi*2**49 + S//2)//S, "unique rounding")
        return a
    data = []
    for n in (8,14,2):
        w = C(one)
        for i in range(n):
            data.extend((round_nearest(w.a), round_nearest(w.b)))
            w = w*unit(n)
    for x,y in json.loads((HERE/"peak.json").read_bytes()):
        data.extend(round_nearest(I.dyadic(t,300)) for t in (x,y))
    return " ".join(map(str,data))+"\n"
