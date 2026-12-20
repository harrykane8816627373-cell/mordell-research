"""Exhaustive two-variable tests. All cells are closed, with integer endpoints / d."""
from collections import Counter
from math import comb


def need(ok, message):
    if not ok:
        raise ArithmeticError(message)


def cover(test, initial, limit=24):
    # Coordinates (i,j,d) denote [i,i+1]/d times [j,j+1]/d.
    stack = [initial]
    stats = Counter()
    kept = []
    while stack:
        i, j, d = stack.pop()
        rule = test(i, j, d)
        if rule:
            stats[rule] += 1
        elif d == 1 << limit:
            kept.append((i, j))
            stats["kept"] += 1
        else:
            stats["split"] += 1
            stack.extend((2*i+a, 2*j+b, 2*d) for a in (0, 1) for b in (0, 1))
    need(sum(stats.values()) == 1 + 4*stats["split"], "incomplete tree")
    return dict(sorted(stats.items())), kept


def noncollinear(k):
    """At k=8 exclude all k>=8 by the necessary pair test, monotone in k.
    At 4..7 exclude three *distinct* t_i by their divided differences.
    """
    def test(i, j, d):
        # t1 <= 1/2 <= t3, t2 = 3/2-t1-t3. Truncate only to [0,1].
        t = [(i, i+1), (max(0, 3*d//2-i-j-2), min(d, 3*d//2-i-j)), (j, j+1)]
        if t[0][0] > t[1][1] or t[1][0] > t[2][1]:
            return "order"
        if 2*sum(max(0, 2*a-d, d-2*b)**2 for a, b in t) > 3*d*d:
            return "sphere"
        if k == 8:
            # Upper bounds for 1/[t(1-t)] - 4k^2/(k+1+4kt).
            bounds = []
            for a, b in t:
                m = min(a*(d-a), b*(d-b))
                if not m:
                    continue
                h = (k+1)*d + 4*k*b
                num, den = d*d*h - 4*k*k*d*m, m*h
                if any(num*q + p*den < 0 for p, q in bounds):
                    return "pair"
                bounds.append((num, den))
            return None
        for l, r in ((0, 1), (1, 2), (0, 2)):
            (a, b), (c, e) = t[l], t[r]
            A, B, C, E = [(k+1)*d + 4*k*u for u in (a, b, c, e)]
            # 4k*s*(1-t)*sum D(s)^i D(t)^(k-1-i) - D(s)^k.
            # Divide by D(s)^k: the positive summand is
            # 4k * (s/D(s)) * (1-t) * sum (D(t)/D(s))^i.
            def series(x, y):
                return sum(x**h * y**(k-1-h) for h in range(k))

            if (4*k*a*(d-e)*series(C, B) > d*A*B**(k-1)
                    or 4*k*b*(d-c)*series(E, A) < d*B*A**(k-1)):
                return "divided_difference"
        return None

    stats, kept = cover(test, (0, 1, 2))
    need(not kept, f"unresolved noncollinear cells k={k}")
    return stats


def repeated(k):
    """Descartes on (0,1/2), (1/2,1) for the singleton parameter s."""
    def multiply(f, g):
        out = [0]*(len(f)+len(g)-1)
        for i, a in enumerate(f):
            for j, b in enumerate(g):
                out[i+j] += a*b
        return out

    def term(x, y):
        # x,y are numerators over 4(1+X). Return x(1-y)D(y)^k, cleared.
        a, b = (4*(k+1)+4*k*v for v in y)
        return multiply(multiply(x, [4-v for v in y]),
                        [comb(k, i)*a**(k-i)*b**i for i in range(k+1)])

    signs = []
    for side in (0, 1):
        x = [2*side, 2*side+2]
        y = [3-side, 2-side]
        coeff = [a-b for a, b in zip(term(x, y), term(y, x))]
        seq = [v > 0 for v in coeff if v]
        need(sum(a != b for a, b in zip(seq, seq[1:])) == 1, "Descartes")
        signs.append("".join("+" if v > 0 else "-" if v else "0" for v in coeff))
    return signs


def collinear(k, depth=18):
    """Cover x=a/c, y=b/c. The retained hull is checked separately."""
    n = 3*k+1

    def test(i, j, d):
        if i > j+1 or 3*(i+1) < d:
            return "order"
        X, Y, L = i**k, j**k, d**k
        if 3*X > L:
            return "phase"
        if not i or not j:
            return None
        H, K = (i+1)**k, (j+1)**k
        # p=X/(X+Y), q=X/(1-X), s=Y/(1+Y) with X=x^k,Y=y^k.
        # Numerator/denominator pairs. Clip p,q at their necessary cap 1/2.
        pl, ph = (X, X+K), ((1, 2) if H >= Y else (H, H+Y))
        ql, qh = (X, L-X), ((1, 2) if 3*H >= L else (H, L-H))
        sl, sh = (Y, L+Y), (K, L+K)

        def beyond(a, b, c, e, p, q):
            # a/b > c + 2k*(p-q) if e=1; reverse strict test if e=-1.
            return e*((a-b*c)*p[1]*q[1]-2*k*b*(p[0]*q[1]-p[1]*q[0])) > 0

        if (beyond(3*n*i*i, d*d+i*i+(j+1)**2, k+1, 1, ph, ql)
                or beyond(3*n*(i+1)**2, d*d+(i+1)**2+j*j, k+1, -1, pl, qh)):
            return "inner_force"
        if (beyond(3*n*d*d, d*d+(i+1)**2+(j+1)**2, 5*k+1, 1, qh, sl)
                or beyond(3*n*d*d, d*d+i*i+j*j, 5*k+1, -1, ql, sh)):
            return "outer_force"

        # AB >= C(A+B) is monotone in the form 1/C >= 1/A+1/B.
        def variance(z):
            a, b = z
            return a*(b-a), b*b

        a, b = variance(ph)
        c, e = variance(sh)
        f, g = X*L, (L-X)**2
        if a*c*g < f*(a*e+c*b):
            return "phase"
        a, b = variance(pl)
        c, e = variance(sl)
        if k*k*(a*e+c*b)*(d*d+i*i+(j+1)**2) > 3*n*(j+1)**2*b*e:
            return "middle_curvature"
        return None

    stats, kept = cover(test, (0, 0, 1), depth)
    need(bool(kept) == (k >= 6), f"unexpected survivor count k={k}")
    hull = [[min(v), max(v)+1] for v in zip(*kept)]
    return stats, hull
