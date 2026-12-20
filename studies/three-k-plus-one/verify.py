"""Replay without third-party packages: python -B -S -O studies/three-k-plus-one/verify.py"""
from argparse import ArgumentParser
from fractions import Fraction
from hashlib import sha256
from importlib.util import module_from_spec, spec_from_file_location
import json
from math import isqrt, prod
from pathlib import Path
import sys

from cover import collinear, need, noncollinear, repeated

HERE = Path(__file__).resolve().parent
SOURCES = {
    "validated-maxima/dyadic.py":
        "94ab5e20011cf2742566e7aaf0af71c41e7fc4254e2320dfb4b3af97fcf07ccc",
    "validated-maxima/verify_all.py":
        "4875024b8eacdc48fefdb83b447655270c2fbf8bcf785ddf53337526d5dcc6e0",
    "validated-maxima-nov8/certificates.json":
        "690856cb9003b94a4ea819f3cb59449f0eedb30efeab253744bd794c723fc950",
    "symmetry-breaking/integer_witnesses.json":
        "73e5f42ef78db59dd0ff3e05227caf75eb3834a02486c509767c8534c3c954d5",
    "finite-search-nov5/integer_witnesses.json":
        "83cc7ee2a03b549f1024e3f683afcdcb13298146293036cc75b54809ff7b2d82",
}


def checked_path(name):
    path = HERE.parent / name
    need(sha256(path.read_bytes()).hexdigest() == SOURCES[name], name)
    return path


spec = spec_from_file_location("dyadic", checked_path("validated-maxima/dyadic.py"))
dyadic = module_from_spec(spec)
spec.loader.exec_module(dyadic)
Ball, S = dyadic.Ball, dyadic.SCALE
one = Ball.integer(1)
need(S == 1 << 384, "precision")


def sqrt(x):
    need(x.lo >= 0, "sqrt domain")
    return Ball(isqrt(x.lo*S), isqrt(x.hi*S)+1)


def interval(x, places=16):
    def fmt(i):
        sign = "-" if i < 0 else ""
        a, b = divmod(abs(i), 10**places)
        return f"{sign}{a}.{b:0{places}d}"
    return [fmt(x.lo*10**places//S), fmt(-((-x.hi*10**places)//S))]


def bisect(f, lo, hi):
    """Increasing sign change. Endpoint signs, not uniqueness, are needed."""
    a, b = lo.hi, hi.lo
    need(f(Ball(a)).hi < 0 < f(Ball(b)).lo, "sign bracket")
    while b-a > 1 << 88:
        mid = (a+b)//2
        v = f(Ball(mid))
        if v.hi < 0:
            a = mid
        elif v.lo > 0:
            b = mid
        else:
            # An exact zero or input uncertainty: certify a wider bracket.
            a, b = mid-(1 << 87), mid+(1 << 87)
            break
    need(f(Ball(a)).hi < 0 < f(Ball(b)).lo, "final bracket")
    return Ball(a, b)


def power(x, k):
    return prod([x]*k, start=one)


def repeated_root(k, side):
    """Parameter s at the singleton, t at the two coincident radii."""
    def f(s):
        t = (3-2*s)/4
        return (s*(1-t)*power(k+1+4*k*t, k)
                - t*(1-s)*power(k+1+4*k*s, k))

    s = bisect(f, 51*one/100 if side else one*0, one if side else 49*one/100)
    t = (3-2*s)/4
    g = 1/(t*(1-t))-4*k*k/(k+1+4*k*t)
    keep = side == 0 and k in (4, 5)
    need(g.lo > 0 if keep else g.hi < 0, "repeated pair test")
    return s, t, {"singleton": interval(s), "pair": interval(t), "g_pair_member": interval(g)}


def radial(k, hull, depth):
    """Invert the interval Jacobian of (F,G) on the entire surviving hull."""
    n = 3*k+1
    x, y = [Ball(a*S >> depth, b*S >> depth) for a, b in hull]
    need(0 < x.lo and x.hi < y.lo and y.hi < S, "ordered ratios")

    def data(x, y):
        X, Y = power(x, k), power(y, k)
        return 1+x*x+y*y, X/(X+Y), X/(1-X), Y/(1+Y)

    for step in range(12):
        D, p, q, s = data(x, y)
        A, B, C = p*(1-p), s*(1-s), q*(1+q)
        scale = 6*n/(D*D)
        a = scale*x*(1+y*y) - 2*k*k*(A-C)/x
        b = -scale*x*x*y + 2*k*k*A/y
        c = -scale*x - 2*k*k*C/x
        d = -scale*y + 2*k*k*B/y
        det = a*d-b*c
        need(det.lo > 0 or det.hi < 0, f"singular interval Jacobian k={k}")
        if not step:
            initial_det = interval(det, 8)
        u, v = Ball((x.lo+x.hi)//2), Ball((y.lo+y.hi)//2)
        D, p, q, s = data(u, v)
        f = 3*n*u*u/D - (k+1+2*k*(p-q))
        g = 3*n/D - (5*k+1+2*k*(q-s))
        i, j = u-(d*f-b*g)/det, v-(a*g-c*f)/det
        x = Ball(max(x.lo, i.lo), min(x.hi, i.hi))
        y = Ball(max(y.lo, j.lo), min(y.hi, j.hi))
        if max(x.hi-x.lo, y.hi-y.lo) < 1 << 88:
            break
    else:
        raise ArithmeticError("radial refinement")
    c = sqrt(n*one/(k*(1+x*x+y*y)))
    return (c*x, c*y, c), initial_det


def mul(a, b):
    x, y = a
    u, v = b
    return x*u-y*v, x*v+y*u


def chebyshev(x, degree, second=False):
    a, b = one, 2*x if second else x
    for _ in range(1, degree):
        a, b = b, 2*x*b-a
    return b


def points(k, radii, cos_alpha):
    """Construct the three k-orbits algebraically, with no trig library."""
    # At any bracketed zero of U_(k-1) the k-th power is real.
    # Check its sign here. The edge test certifies distinct vertices.
    starts = {4: 7, 5: 8, 6: 8, 7: 9, 8: 9}
    h = bisect(lambda t: chebyshev(t, k-1, True), starts[k]*one/10, one)
    need(chebyshev(h, k).hi < 0, "half-step sign")
    half = (h, sqrt(1-h*h))
    turn = mul(half, half)
    if cos_alpha is None:
        phases = [(one, 0*one), half, (one, 0*one)]
    else:
        # cos(k*theta)=cos_alpha. The two opposite signs give both orbits.
        t = bisect(lambda t: chebyshev(t, k)-cos_alpha, 85*one/100, one)
        u = sqrt(1-t*t)
        phases = [(one, 0*one), (t, u), (t, -u)]
    out = [(0*one, 0*one)]
    for r, phase in zip(radii, phases):
        z = phase
        for _ in range(k):
            out.append((r*z[0], r*z[1]))
            z = mul(z, turn)
        for i in (0, 1):
            diff = z[i]-phase[i]
            need(diff.lo <= 0 <= diff.hi, "orbit closure")
    return out


def hessian(k, z):
    """Return interval inertia on the Im(first vertex)=0 rotation slice."""
    n = 3*k+1
    need(len(z) == n, "point count")
    M = [[3*k*one/2 if i == j else 0*one for j in range(2*n)] for i in range(2*n)]
    value = one
    for i, (x, y) in enumerate(z):
        for j, (u, v) in enumerate(z[:i]):
            a, b = x-u, y-v
            d = a.square()+b.square()
            need(d.lo > 0, "edge separation")
            value = value*d
            R, T = (a*a-b*b)/(d*d), 2*a*b/(d*d)
            for l, m, coeff in ((0, 0, R), (0, 1, T), (1, 0, T), (1, 1, -R)):
                for r, s, sign in ((i, i, 1), (j, j, 1), (i, j, -1), (j, i, -1)):
                    M[2*r+l][2*s+m] += sign*coeff
    indices = [i for i in range(2*n) if i != 3]
    pivots = []
    for pos, i in enumerate(indices):
        pivot = M[i][i]
        need(pivot.lo > 0 or pivot.hi < 0, "LDL pivot")
        pivots.append(pivot)
        for off in range(pos+1, len(indices)):
            j = indices[off]
            scale = M[j][i]/pivot
            for l in indices[pos+1:off+1]:
                M[j][l] -= scale*M[l][i]
    negative = sum(p.hi < 0 for p in pivots)
    need(negative == (2 if k == 4 else 0), "unexpected inertia")
    smallest = min(min(abs(p.lo), abs(p.hi)) for p in pivots)
    need(smallest > S//10000, "LDL margin")
    return value, {"positive": len(pivots)-negative, "negative": negative,
                   "min_abs_pivot_lower": interval(Ball(smallest), 8)[0]}


def polygon_value(k, radii, cos_alpha):
    a, b, c = radii
    X, Y, Z = [power(r, k) for r in radii]
    if cos_alpha is None:
        distances = ((X+Y)*(Y+Z)*(Z-X)).square()
    else:
        distances = (X*X+Y*Y-2*X*Y*cos_alpha).square()*4*Y*Y*(1-cos_alpha*cos_alpha)
    return k**(3*k)*power(a*b*c, k*(k+1))*power(distances, k)


def witness(n):
    name = "finite-search-nov5" if n == 25 else "symmetry-breaking"
    rows = json.loads(checked_path(name+"/integer_witnesses.json").read_bytes())["rows"]
    pts, = [r["integer_points"] for r in rows if r["n"] == n]
    need(len(pts) == n and all(type(a) is int and type(b) is int for a, b in pts), "seed")
    edges = [(x-u)**2+(y-v)**2 for i, (x, y) in enumerate(pts) for u, v in pts[:i]]
    need(min(edges) > 0, "distinct integer points")
    result = prod(edges)*Fraction(n*n, sum(edges))**len(edges)
    return Ball(result.numerator*S//result.denominator, -(-result.numerator*S//result.denominator))


def free_orbits(restricted):
    """Replay the two old root proofs, then prove their exact reflection symmetries."""
    spec = spec_from_file_location("prior", checked_path("validated-maxima/verify_all.py"))
    prior = module_from_spec(spec)
    old = sys.modules.get("dyadic")
    sys.modules["dyadic"] = dyadic
    try:
        spec.loader.exec_module(prior)
    finally:
        if old is None:
            del sys.modules["dyadic"]
        else:
            sys.modules["dyadic"] = old
    data = json.loads(checked_path("validated-maxima-nov8/certificates.json").read_bytes())
    need(data["radius_exponent"] == 80 and data["center_exponent"] == 256, "root scales")
    out = {}
    for n, partner, counts, cuts in ((25, 15, [3, 8, 14], [0, 5, 10, 14]),
                                     (46, 45, [3, 9, 14, 20], [0, 4, 7, 11, 14])):
        row, = [r for r in data["rows"] if r["n"] == n]
        check = prior.verify_row(row, data)
        need(check["classification"] == "strict_local_maximum_mod_rotation", "local maximum")
        need(check["preconditioned_residual_upper"] == "2^-257", "midpoint residual")
        # The old contraction factor < 1/4 puts the true root within 2^-256.
        nums = row["center_numerators"].copy()
        nums.insert(1, 0)
        z = [(Ball((x-1)<<128, (x+1)<<128), Ball((y-1)<<128, (y+1)<<128))
             for x, y in zip(nums[::2], nums[1::2])]
        radii = [sqrt(x*x+y*y) for x, y in z]
        unit = tuple(v/radii[partner] for v in z[partner])
        perm = []
        for x, y in z:
            a, b = mul(unit, (x, -y))
            matches = [j for j, (u, v) in enumerate(z)
                       if max((a-u).magnitude(), (b-v).magnitude()) < S >> 80]
            need(len(matches) == 1, "reflection into certified box")
            perm.append(matches[0])
        need(perm[partner] == 0 and all(perm[perm[i]] == i for i in range(n)), "involution")
        fixed = [i for i in range(n) if perm[i] == i]
        need(len(fixed) == (3 if n == 25 else 6), "axis count")
        for i in range(n):
            for j in range(i):
                if perm[i] != j:
                    need(radii[i].hi < radii[j].lo or radii[j].hi < radii[i].lo, "radii")
        bands = [sum(a*S < 10*r.lo and 10*r.hi < b*S for r in radii)
                 for a, b in zip(cuts, cuts[1:])]
        need(sum(bands) == n and bands == counts, "band populations")
        value = prod((x-u).square()+(y-v).square()
                     for i, (x, y) in enumerate(z) for u, v in z[:i])
        ratio = value/restricted[n]
        need(ratio.lo > S, "free orbit beats symmetric maximum")
        out[str(n)] = {"mirror_permutation": perm, "fixed_indices": fixed,
                       "distinct_radii": (n+len(fixed))//2, "cuts_in_tenths": cuts,
                       "band_counts": counts, "product_over_restricted": interval(ratio)}
    return out


def verify():
    report = {"source_sha256": SOURCES, "noncollinear": {}, "collinear": {}, "values": {}}
    models, restricted = {}, {}
    for k in range(4, 9):
        row = {"cover": noncollinear(k)}
        if k < 8:
            row["descartes_ascending"] = repeated(k)
            row["roots"] = []
            for side in (0, 1):
                s, t, info = repeated_root(k, side)
                row["roots"].append(info)
                if k <= 5 and not side:
                    a, b = [sqrt((k+1+4*k*u)/(3*k)) for u in (s, t)]
                    C = -sqrt(s*(1-s)/(t*(1-t)))/2
                    need(-S < C.lo and C.hi < 0, "phase")
                    models[k] = ((a, b, b), C)
        report["noncollinear"][str(k)] = row

    depth = 18
    for k in range(2, 32):
        stats, hull = collinear(k, depth)
        row = {"cover": stats}
        if hull:
            radii, det = radial(k, hull, depth)
            row.update(hull_over_2_pow_18=hull, jacobian_det=det,
                       radii=[interval(r) for r in radii])
            if k <= 8:
                models[k] = (radii, None)
            if k == 15:
                restricted[46] = polygon_value(k, radii, None)
        report["collinear"][str(k)] = row

    for k in range(2, 9):
        n = 3*k+1
        if k < 4:
            value = n**(n*(n-1)//2)*one/((n-1)**((n-1)*(n-2)//2))
            row = {"outer_radius": interval(sqrt(n*one/(n-1)))}
        else:
            radii, C = models[k]
            direct, inertia = hessian(k, points(k, radii, C))
            formula = polygon_value(k, radii, C)
            value = Ball(max(direct.lo, formula.lo), min(direct.hi, formula.hi))
            row = {"radii": [interval(r) for r in radii], "negative_half_hessian": inertia}
            if C is not None:
                row["cos_alpha"] = interval(C)
        need(value.lo > 0 and (value.hi-value.lo)*10**55 < value.lo, "relative width")
        row["restricted_product"] = interval(value, 12)
        if n in (10, 13, 16, 25):
            ratio = witness(n)/value
            need(ratio.lo > S, "strict witness improvement")
            if n == 25:
                need(13260290626044262*S < ratio.lo*10**16
                     and ratio.hi*10**16 < 13260290626044263*S, "25-point comparison")
            row["integer_witness_over_restricted"] = interval(ratio)
        report["values"][str(n)] = row
        if n == 25:
            restricted[n] = value
    report["free_orbits"] = free_orbits(restricted)
    return report


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--record-report", action="store_true")
    report = verify()
    path = HERE / "verification_report.json"
    if parser.parse_args().record_report:
        path.write_bytes((json.dumps(report, indent=2)+"\n").encode("ascii"))
    need(json.loads(path.read_bytes()) == report, "report mismatch")
    print("OK: 5 noncollinear covers, 30 collinear covers, 5 Hessians, 4 seeds, 2 mirror orbits.")
    for n, row in report["values"].items():
        print(n, *row["restricted_product"], *row.get("integer_witness_over_restricted", []))
