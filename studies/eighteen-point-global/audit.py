"""Independent pointwise cross-check of each cleared polynomial and its Bernstein net.

The grid is used only to test the implementation. Global acceptance uses verify.py.
"""

from itertools import product
from fractions import Fraction as F
from pathlib import Path
from math import comb, lcm
import json
import kernels
from kernels import need


def apply_grid(values, dims, bernstein):
    # Use one more distinct point than the upper degree on each axis.
    scale = 1
    for axis, n in enumerate(dims):
        den = n**n
        scale *= den
        rows = []
        for t in range(n + 1):
            if bernstein:
                rows.append([comb(n, k) * t**k * (n - t) ** (n - k) for k in range(n + 1)])
            else:
                rows.append([t**k * n ** (n - k) for k in range(n + 1)])
        new = {}
        for tail in product(*(range(k + 1) for i, k in enumerate(dims) if i != axis)):
            indices = [tail[:axis] + (j,) + tail[axis:] for j in range(n + 1)]
            g = [values.get(j, 0) for j in indices]
            for j, row in zip(indices, rows):
                new[j] = sum(v * w for v, w in zip(row, g))
        values = new
    return values, scale


def direct(key, pair):
    # Reconstruct h*d from the scalar definition with no polynomial routines.
    data = json.loads((Path(__file__).parent / (key + ".json")).read_text(), parse_float=F)
    x = data["x"]
    Q = data["Q"]
    a, b, cls, lo, hi = pair
    eta, lam = map(F, kernels.PARAM[key][:2])
    m = int(data.get("H", data["deg"]+1))+1
    n = m + 6
    groups = len(data["dom"])
    pdeg = data["deg"]
    size = groups * (pdeg + 1)
    if cls:
        lo, hi = 0, 1

    def basis(g, i):
        t = F(2 * i - n, n)
        lo, hi = data["dom"][g]
        r = (lo * (1 - t) + hi * (1 + t)) / 2
        V = [F(1), t, 2 * t * t - 1, 4 * t**3 - 3 * t, 8 * t**4 - 8 * t * t + 1]
        V.extend([16*t**5-20*t**3+5*t, 32*t**6-48*t**4+18*t**2-1])
        H = [F(0)] * (groups * m)
        H[m * g : m * g + m] = V[:m]
        return r, H

    def term(row, H):
        return sum(u * v for u, v in zip(row, H))

    def ward(r, g):
        num = F(13,2) if key=="count" else F(data["pop"])
        return [r*r-1, r, r**3, r**4-F(33,17)*r*r, r**5-F(32,17)*r**3,
                int(g==0)-num/18, int(g==2)-F(1,18)]

    def gram(M, u, v):
        return sum(
            M[i] * v[j] * u[k]
            for i, (k, j) in enumerate(product(range(size), repeat=2))
            if v[j] and u[k]
        )

    coeffs = []
    for block in Q:
        coeffs.append(
            [
                block[i][j] + (F(1, 50000000) if i == j else 0)
                for i, j in product(range(size), repeat=2)
            ]
        )
    angles = []
    D = len(Q)
    for t in range(D + 1):
        c = F(lo) + (F(hi) - F(lo)) * F(t, D)
        # Re((cos theta + i sin theta)^k) by the binomial formula
        angles.append(
            [
                sum(comb(k, 2 * j) * c ** (k - 2 * j) * (c * c - 1) ** j for j in range(k // 2 + 1))
                for k in range(D)
            ]
        )
    for i, j in product(range(n + 1), repeat=2):
        r, H = basis(a, i)
        s, K = basis(b, j)
        u, v = ([x for j,x in enumerate(row) if j%m<=pdeg] for row in (H,K))
        L = [-gram(M, u, v) for M in coeffs]
        L[0] += (F("64.035234577510") + eta) / 153 + (F(1, 2) + x[1]) * (r * r + s * s - 2)
        L[0] -= sum(gram(M, u, u) + gram(M, v, v) for M in coeffs) / 34
        p = 2
        G = ward(r, a)
        J = ward(s, b)
        for h, k in enumerate([0, 1, 1, 2, 3] + ([0]*(groups-1) if key != "count" else [])):
            ar, bs = term(x[p : p + groups * m], H), term(x[p : p + groups * m], K)
            L[k] += ar * J[h] + bs * G[h]
            L[0] += (ar * G[h] + bs * J[h]) / 17
            p += groups * m
        ar, bs = term(x[p : p + groups * m], H), term(x[p : p + groups * m], K)
        L[0] -= (ar * r * r + bs * s * s) / 2
        p += groups * m
        if key == "count":
            L[0] += x[p] * (F(9,612) - 2*G[5]*J[5] - (G[5]**2+J[5]**2)/17)
            p += 1
        else:
            for h in range(5,4+groups):
                L[0] += x[p]*(G[h]+J[h])
                p += 1
        torque = F(0)
        if key == "cycle":
            for side,steps in ((0,3),(1,5)):
                y = [x[k:k+m] for k in range(p,p+m*(steps-1),m)]
                p += m*(steps-1)
                if side == a == b:
                    y.append([-(2 if a==0 else 1)*sum(column) for column in zip(*y)])
                    L[0] += term(y[cls-1], [s+t for s,t in zip(H[a*m:],K[a*m:])])
                    torque = 0 if (a,cls)==(0,3) else x[-7+2*a+cls-1]
            p += 7
        need(p==len(x), "all coefficients")
        for k, T in enumerate(angles):
            mix = s - F("1.1875") - F(".019") * T[6]
            quadratic = F(0)
            cost = F(0)
            if key == "inner":
                cost = 1-T[6] if a == b == 0 else 0
            elif key == "outer":
                if a == b == 1:
                    quadratic = -lam/11
                    cost = -F(3,121)*F("3.141592653589793")**2
            elif key in ("radial","radius","cycle"):
                if b == 2:
                    cost = s*s/17
                elif a != b:
                    cost = mix**2/6
                    if key == "cycle":
                        cost += (F(".00527")*T[6]+F(".000080631"))/6
                else:
                    if b == 0:
                        cost = ((r-F(".644"))**2+(s-F(".644"))**2)/5
                    if key == "radial":
                        cost += [F(".0008"),F(".00015")][b]*(1-T[[6,11][b]])
                    if key == "cycle":
                        quadratic = -lam*[F(2,25),F(31,220)][b]
            t = r * s * T[1]
            d = r * r + s * s - 2 * t
            yield (i, j, k), d * (term(L, T) - lam * cost) + ar * (r * r - t) + bs * (s * s - t), d, torque*d, quadratic*d


def check(item):
    key, pair = item
    polys = kernels.build(key, *pair)
    _,h,k = kernels.PARAM[key][4]
    dims = [h+7,h+7,k+1]
    tests = []
    for poly in polys:
        scale = lcm(*(F(z).denominator for z in poly.values()))
        ints = {k: int(z * scale) for k, z in poly.items() if z}
        need(all(all(i <= d for i, d in zip(k, dims)) for k in ints), "degree bound")
        grid, den = apply_grid(ints, dims, False)
        net = kernels.net(poly, dims)
        approx, den1 = apply_grid(
            dict(zip(product(*(range(d + 1) for d in dims)), net)), dims, True
        )
        need(den == den1, "denominator")
        need(
            all(0 <= x * kernels.S - approx[k] * scale < scale * den for k, x in grid.items()),
            "Bernstein transform",
        )
        tests.append((grid, scale * den))
    count = 0
    for k, y, d, linear, quadratic in direct(key, pair):
        for (grid, scale), expected in zip(tests, (y, d, d*d, linear, quadratic)):
            need(F(grid[k], scale) == expected, "direct grid identity " + str((key, pair, k)))
        count += 1
    return count, (arc_check(key,pair,polys) if pair[2] else 0)


def arc_check(key, pair, polys):
    # Evaluate every angular net at a full tensor grid, independently of
    # the Fourier transform and the midpoint-based Taylor expansion.
    import phase as ph
    from math import factorial
    a, _, step, seg, _ = pair
    raw = list(map(int,kernels.task(key,pair).split()))
    dims = raw[:3]
    indices = list(product(*(range(d+1) for d in dims)))
    grids = [apply_grid(dict(zip(indices,raw[3+t::3])),dims,True) for t in range(3)]
    rows = []
    for P in polys:
        scale = lcm(*(F(v).denominator for v in P.values()))
        p = {k:int(v*scale) for k,v in P.items() if v}
        d = max((k[2] for k in p), default=0)
        r = [apply_grid({(i,j):v for (i,j,l),v in p.items() if l==k},dims[:2],False)
             for k in range(d+1)]
        rows.append((r,scale*r[0][1]))
    unit = ph.omega6 if a==0 else ph.omega
    for t in range(dims[2]+1):
        h = F(2,25) if step == -1 else (F(17,200) if a==0 else F(9,160))
        angle = h*(seg-1+F(2*t,dims[2]))
        # Direct Taylor for exp(i*angle) including degree 110.
        need(abs(angle)**111*10**70 < factorial(111), "direct tail")
        def part(start):
            r = sum(angle**j*(-1)**(j//2)/factorial(j) for j in range(start,111,2))
            err = ph.S//10**70+1
            return ph.num(r.numerator)/r.denominator+ph.I(-err,err)
        u = ph.C(part(0),part(1))
        if step == -1:
            u = -u
        for _ in range(step):
            u = u*unit
        for i,j in product(range(dims[0]+1),range(dims[1]+1)):
            def evaluate(item):
                r,d = item
                v = ph.zero
                for z,_ in reversed(r):
                    v = v*u.a+z[i,j]
                return v/d
            p,d,q,l,v2 = map(evaluate,rows)
            p += l*angle.numerator/angle.denominator + v2*angle.numerator**2/angle.denominator**2
            for z,(net,den) in zip((p,d,q),grids):
                difference = z*kernels.S-ph.num(net[i,j,t])/den
                need(0 < difference.lo <= difference.hi < 4*ph.S, "arc transform")
    return len(indices)


if __name__ == "__main__":
    from concurrent.futures import ProcessPoolExecutor

    work = [(k, e) for k in kernels.PARAM for e in kernels.jobs(k)]
    with ProcessPoolExecutor(max_workers=6) as pool:
        counts = list(pool.map(check, work))
    print("PASS", sum(x for x,_ in counts), "rational grid values and", sum(y for _,y in counts), "angle grid values on", len(counts), "domains")
