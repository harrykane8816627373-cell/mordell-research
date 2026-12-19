"""Rigorous Bernstein nets on pairs of specified cyclic separation."""

from fractions import Fraction as F
from math import comb, factorial, lcm
from functools import lru_cache
from kernels import need, S, P
import phase as ph


# A segment uses delta = (j + 2x - 1) h. Its midpoint is j*h.
def segments(pop, a):
    width = [(".32", ".219"), (".365", ".238")][pop - 6][a]
    m = 6 if a == 0 else 4
    return F(width) / m, range(1 - m, m, 2)


def trig(t):
    # Taylor through order 39 for exp(it) on |t| <= .3.
    need(abs(t) <= F(3, 10) and abs(t) ** 40 / factorial(40) < F(1, 10**60), "angle series")
    E = ph.I(-1, 1) * (ph.S // 10**60 + 1)

    def part(j):
        q = sum(t**i * (-1) ** (i // 2) / factorial(i) for i in range(j, 40, 2))
        return ph.num(q.numerator) / q.denominator + E

    return ph.C(part(0), part(1))


@lru_cache(None)
def base(n):
    # Bernstein coefficients of (2x-1)^l at common degree n.
    return [
        [
            sum(
                (-1) ** (l - j) * comb(l, j) * comb(n - l, i - j)
                for j in range(max(0, i - n + l), min(i, l) + 1)
            )
            for l in range(n + 1)
        ]
        for i in range(n + 1)
    ]


@lru_cache(None)
def table(pop, a, step, j, n, K):
    if step == -1:
        # y = pi - theta.  We cover 0 <= y <= 3.2, c = -cos(y).
        need(a in (0, 1) and j in range(1, 40, 2), "variance domain")
        h = F(2, 25)
        w = trig(j * h / 16)
        for _ in range(4):
            w = w * w
        w = -w
    else:
        h, choices = segments(pop, a)
        need(j in choices and 1 <= step <= ((pop, 19 - pop)[a] // 2), "arc domain")
        ref = ph.unit((pop, 19 - pop)[a])
        w = trig(j * h / 2)
        w = w * w
        for _ in range(step):
            w = w * ref
    g = ph.C(ph.one)
    out = {}
    for k in range(K + 1):
        # Taylor coefficients for cos(k*(theta_step + delta)) in y=2x-1.
        co = []
        z = g
        for l in range(n + 1):
            co.append(z.a)
            z = ph.C(-z.b, z.a) * (k * h.numerator) * (ph.one / (h.denominator * (l + 1)))
        for angular in (0, 1, 2):
            if angular and k > 1:
                continue
            m = n - angular
            err = (k * h) ** (m + 1) / factorial(m + 1)
            row = co[: m + 1] + [ph.zero] * angular
            for _ in range(angular):
                err *= (abs(j) + 1) * h
                row = [
                    (b + c * j) * h.numerator / h.denominator
                    for b, c in zip([ph.zero] + row[:n], row)
                ]
            v = []
            for i, weights in enumerate(base(n)):
                value = sum(u * t for u, t in zip(row, weights)) / comb(n, i)
                v.append(value.lo)
                need(value.hi - value.lo < ph.S // 10**44, "arc coefficient precision")
            out[k, angular] = v, err + F(1, 10**44)
        g = g * w
    return out


def fourier(poly):
    # cos(theta)^k by the binomial theorem. No floating-point transforms.
    p = P()
    for (i, j, k), v in poly.items():
        if v:
            for l in range(k + 1):
                t = (i, j, abs(k - 2 * l))
                p[t] = p.get(t, 0) + F(v) * comb(k, l) / 2**k
    return p


def net(poly, n, pop, a, step, seg, extra=()):
    from kernels import transform

    terms = [fourier(poly)]
    terms.extend(fourier(t) for t in extra)
    parts = [transform(p, n[:2]) for p in terms]
    L = lcm(*(d for _, d in parts))
    T = table(pop, a, step, seg, n[2], 20)
    data = {}
    for h, (p, d) in enumerate(parts):
        for (i, j, k), val in p.items():
            if val:
                w = val * (L // d)
                v, err = T[k, h]
                data.setdefault((i, j), []).append((w, v, err))
    ans = []
    for i in range(n[0] + 1):
        for j in range(n[1] + 1):
            row = data.get((i, j), [])
            # Absolute error over this radial Bernstein coefficient, all x.
            err = sum((abs(w) * e for w, _, e in row), F(0))
            need(err * S < L, "Taylor remainder")
            for u in range(n[2] + 1):
                ans.append(sum(w * v[u] for w, v, _ in row) * S // (L * ph.S) - 1)
    return ans
