"""Integer-only validation of the 25-point phase rays and orientation of the certified root."""

import sys, math
from pathlib import Path
from functools import lru_cache

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "validated-maxima"))
from dyadic import Ball as I, SCALE as S
from hashlib import sha256


def need(test, msg):
    if not test:
        raise ArithmeticError(msg)


need(sha256((HERE.parent/"validated-maxima"/"dyadic.py").read_bytes()).hexdigest() ==
     "94ab5e20011cf2742566e7aaf0af71c41e7fc4254e2320dfb4b3af97fcf07ccc", "arithmetic")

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


def sqrt_ball(x):
    need(x.lo >= 0, "nonnegative radicand")
    return I(math.isqrt(x.lo * S), math.isqrt(x.hi * S) + 1)


@lru_cache(None)
def unit(n):
    if n == 3:
        return C(-one/2,root(3)/2)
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


def inputs():
    import balls
    def fix(t):
        a = (t.lo*2**49 + S//2)//S
        need(a == (t.hi*2**49 + S//2)//S, "unique rounding")
        return a

    data = []
    for n in (8,14,3):
        w = C(one)
        for i in range(n):
            data.extend((fix(w.a), fix(w.b)))
            w = w*unit(n)
    # Rational half-angle parameter. No inverse trigonometric evaluation.
    t = -num(796790325807)/10**12
    r = C((one-t*t)/(one+t*t),2*t/(one+t*t))
    order = [9,24,10,5,20,4,6,2,12,7,14,21,1,8,11,16,19,15,17,0,23,3,13,18,22]
    need(sorted(order)==list(range(25)), "permutation")
    root = balls.candidate()
    for j in order:
        q = C(root[2*j],root[2*j+1])*r
        data.extend((fix(q.a),fix(q.b)))
    return " ".join(map(str,data))+"\n"


if __name__ == "__main__":
    print(inputs(),end="")
