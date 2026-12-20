"""25-point radial dual. Inputs are rationals. The floating solver is not imported."""
from fractions import Fraction as F
from functools import lru_cache
from hashlib import sha256
from itertools import combinations_with_replacement
from math import comb
from pathlib import Path
from importlib.util import spec_from_file_location, module_from_spec
import json

HERE = Path(__file__).resolve().parent
BASE = HERE.parent / 'twenty-two-point-global' / 'kernels.py'
if sha256(BASE.read_bytes().replace(b'\r\n', b'\n')).hexdigest() != '645d3740c2cae28443eedbe210c730b462b7cb4d26da502f0abf8172310891c0':
    raise ArithmeticError("polynomial library")
spec = spec_from_file_location('poly22', BASE)
poly = module_from_spec(spec)
spec.loader.exec_module(poly)
need, boxvar, cheb = poly.need, poly.boxvar, poly.cheb
B = F("110.06571312309")
RADII = [[F(".46"), F(".9")], [F(".9"), F("1.39")], [F(0), F(".46")]]
# (middle, inner, index, center, half-width, eta)
CARDS = {
    "inner": (-1, -1, 2, "2.5", "1.5", "-.011"),
    "outer": (-1, -1, 1, "14.5", "1.5", "-.00013"),
    "case-3-7-15": (7, 3, 0, "0", "0", "-.0001"),
    "case-2-9-14": (9, 2, 0, "0", "0", "-.00005"),
    "case-2-8-15": (8, 2, 0, "0", "0", "-.000025"),
    "case-3-8-14": (8, 3, 0, "0", "0", ".021"),
}


TAGS = {
    "inner-floor": (2, "0", ".165", "-.000025"),
    "middle-floor": (0, ".46", ".535", "-.000025"),
    "outer-floor": (1, ".9", ".98", "-.00005"),
    "outer-ceiling": (1, "1.335", "1.39", "-.00008"),
    "inner-ceiling": (2, ".435", ".46", "-.00001"),
    "middle-ceiling": (0, ".88", ".9", "-.00001"),
    "outer-floor-2": (1, ".98", "1.032", "-.00001"),
    "middle-floor-2": (0, ".535", ".565", "-.00001"),
    "inner-floor-2": (2, ".165", ".202", "-.00001"),
}
SMALLER = [[F(".535"), F(".9")], [F(".98"), F("1.335")], [F(".165"), F(".46")]]
REDUCED = [*SMALLER[:2], [F(".165"), F(".435")]]
PI_LO = F("3.141592653589793")
TRIANGLE_COST = F(".12")
TRIANGLE_GAP = F(".032")
RATIO_GAP = F(".016")
FINAL = [[F(".565"), F(".88")], [F("1.032"), F("1.335")], [F(".202"), F(".435")]]
# (eta, weight for middle angles, outer angles, radial loss)
EXTRA = {
    "outer-angle": (".033", "0", ".38", "0"),
    "ratio": (RATIO_GAP, "0", "0", "0"),
    "radii": (".0383", "0", "0", ".48"),
    "middle-angle": (".038", ".17", "0", "0"),
}


@lru_cache(None)
def angle_upper(lo, hi):
    # Bound 4 asin^2(sqrt(z)) on z=l+(h-l)x, x in [0,1].
    # Caps combine all powers >= 33 at x^33. Coefficients are nonnegative.
    l, h = (1+lo)/2, (1+hi)/2
    need(0 <= l < h < 1, "angle piece")
    scale = 1 << 80
    left, right = l*scale, (h-l)*scale
    need(left.denominator == right.denominator == 1, "dyadic pieces")
    left, right = int(left), int(right)
    power = [scale]+[0]*33
    total = [0]*34
    coeff = 4*scale
    for j in range(1, 1537):
        if j > 1:
            den = j*(2*j-1)
            coeff = (coeff*2*(j-1)**2+den-1)//den
        out = [0]*35
        for i, v in enumerate(power):
            out[i] += left*v
            out[i+1] += right*v
        out[33] += out[34]
        power = [(v+scale-1)//scale for v in out[:34]]
        if j == 1536:
            coeff = (coeff*scale+scale-left-right-1)//(scale-left-right)
        for i, v in enumerate(power):
            total[i] += coeff*v
    return poly.P({(0,0,i): F(v,scale**2) for i,v in enumerate(total)})


def triangle(c):
    # 4 asin(sqrt(z))^2. The ratio of consecutive coefficients is < 1.
    z = (1+c)/2
    a = [F(2*4**j, j*j*comb(2*j,j)) for j in range(1,35)]
    p = a[-1]/(1-F(".81"))
    for v in reversed(a[:-1]):
        p = v+z*p
    return TRIANGLE_COST*(z*p/3-PI_LO**2/27)


def read(name):
    spec = json.loads((HERE/(name+".json")).read_bytes(), parse_int=F, parse_float=F)
    tagged = name in TAGS
    if tagged:
        parent, lo, hi, gap = map(F, TAGS[name])
        pop, inner, index, center, width = 8, 3, 0, 0, 0
        left, right = RADII[int(parent)]
        need(spec["parent"] == parent and left <= lo < hi <= right and gap < 0, "tag")
        dom = RADII+[[lo,hi]]
    elif name in EXTRA:
        gap, wm, wo, wr = map(F, EXTRA[name])
        pop, inner, index, center, width = 8, 3, 0, 0, 0
        dom = RADII
        need(spec["stage"] == [wm,wo,0,wr,wr,wr] and spec["lam"] == 1, "cost")
        need(spec["narrow"] == FINAL and min(wm,wo,wr) >= 0, "cost domains")
    elif name == "triangle":
        pop, inner, index, center, width, gap = 8, 3, 0, 0, 0, TRIANGLE_GAP
        dom = RADII
        need(spec["stage"] == [0,0,TRIANGLE_COST,0,0,0] and spec["lam"] == 1, "angle")
        need(2*gap/TRIANGLE_COST < (PI_LO/3)**2, "triangle diameter")
    else:
        pop, inner, index, center, width, gap = map(F, CARDS[name])
        need("parent" not in spec, "unexpected parent")
        dom = RADII
    need([spec[k] for k in ("pop", "i", "index", "center", "width")] ==
         [pop, inner, index, center, width], "card hypotheses")
    need([spec[k] for k in ("deg", "H", "K")] == [3, 7, 23], "degrees")
    need(spec["dom"] == dom and poly.S == 1 << 42, "radial domain and scale")
    if name in EXTRA:
        spec["box"] = FINAL
    elif name == "triangle":
        need(spec["narrow"] == REDUCED, "final test domains")
        spec["box"] = REDUCED
    elif name in ("inner-ceiling", "middle-ceiling", "outer-floor-2", "middle-floor-2", "inner-floor-2"):
        need(spec["narrow"] == SMALLER + dom[3:], "restricted domains")
        spec["box"] = spec["narrow"]
    else:
        spec["box"] = dom
    spec["triangle"] = name == "triangle"
    spec["x"] = [q/10**13 for q in spec["x"]]
    spec["Q"] = []
    for packed in spec["lower"]:
        n = 12+int(tagged)
        need(len(packed) == n*(n+1)//2, "triangle")
        def entry(i, j):
            a, b = max(i,j), min(i,j)
            return packed[a*(a+1)//2+b]/10**13
        spec["Q"].append([[entry(i,j) for j in range(n)] for i in range(n)])
    return spec, gap


def surviving():
    out = []
    for i in range(26):
        for m in range(26-i):
            counts = (m, 25-i-m, i)
            bounds = []
            for card in CARDS.values():
                pop, inner, index, center, width, gap = map(F, card)
                if pop < 0:
                    if abs(counts[int(index)]-center) >= width:
                        bounds.append(gap)
                elif (m, i) == (pop, inner):
                    bounds.append(gap)
            need(bounds, "missing count case")
            if min(bounds) > 0:
                out.append([i, m, 25-i-m, str(min(bounds))])
    need(out == [[3, 8, 14, "21/1000"]], "surviving population")
    return out


def radial_ranges():
    # A failed band contains at least one point. Mark only that point.
    bounds = [list(row) for row in RADII]
    for name, card in TAGS.items():
        group, lo, hi, gap = card
        lo, hi = F(lo), F(hi)
        spec, eta = read(name)
        need(eta == F(gap) < 0, "empty marked band")
        for (a,b), (l,h) in zip(bounds, spec["box"]):
            need(l <= a < b <= h, "prior radial bounds")
        a, b = bounds[group]
        if lo == a and hi < b:
            bounds[group][0] = hi
        elif hi == b and a < lo:
            bounds[group][1] = lo
        else:
            raise ArithmeticError("tag must remove a closed endpoint interval")
    for (a,b), (l,h) in zip(bounds, REDUCED):
        need(l <= a < b <= h and (b-a)**2 < F(1,6), "final ranges")
    need(bounds == FINAL, "last radial domains")
    return [[str(a),str(b)] for a,b in (bounds[2],bounds[0],bounds[1])]


def polynomial(spec, a, b, lo, hi, gap):
    Q, dom = spec["Q"], spec["dom"]
    k, p, h = (int(spec[t]) for t in ("K", "deg", "H"))
    marked = len(dom) == 4
    size = 3*(p+1)+marked
    need(len(Q) == k+1 and k >= 3, "harmonics")
    for A in Q:
        need(len(A) == size, "matrix size")
        for i in range(size):
            A[i][i] += F(1, 50000000)
        poly.positive(A)
    angular = spec["triangle"] and a == b == 2
    if angular:
        hi = min(hi, F(".62"))
        need(all(x*x+y*y-2*F(".62")*x*y < F(1,6)
                 for x in SMALLER[2] for y in SMALLER[2]), "angle range")
    r, s, c = boxvar(0, spec["box"][a]), boxvar(1, spec["box"][b]), boxvar(2, (lo, hi))
    u, v, t = r*r, s*s, r*s*c
    d = u+v-2*t
    T = cheb(c, k)

    def group(tag):
        return int(spec["parent"]) if tag == 3 else tag

    def basis(r, tag, degree):
        l, h = dom[group(tag)]
        V = [f*(i == group(tag)) for i in range(3) for f in cheb((2*r-l-h)/(h-l), degree)]
        if marked:
            V.append(F(tag == 3))
        return V

    x = iter(spec["x"])
    next(x)  # Discovery objective, replaced by the proved gap below.
    H, J = basis(r, a, h), basis(s, b, h)
    U, V = basis(r, a, p), basis(s, b, p)
    W = (B+F(gap))/300+(F(1, 2)+next(x))*(u+v-2)
    if angular:
        W -= triangle(c)
    if spec["box"] == FINAL:
        weights = spec["stage"]
        if a == b and weights[a]:
            n = [8,14,3][a]
            W -= weights[a]*(angle_upper(F(lo),F(hi))/n-PI_LO**2*(n-2)/(3*n*n))
        ref = [F(".737"), F("1.204"), F(".299")]
        W -= weights[3]*((r-ref[a])**2+(s-ref[b])**2)/24
    rows = [(0, u-1, v-1), (1, r, s), (1, r*u, s*v),
            (2, u*(u-F(47, 24)), v*(v-F(47, 24))),
            (3, r*u*(u-F(46, 24)), s*v*(v-F(46, 24)))]
    for side, count in ((spec.get("index", 0), spec["pop"]), (2, spec["i"])):
        if count > 0:
            rows.append((0, int(group(a) == side)-count/25, int(group(b) == side)-count/25))
    if marked:
        rows.append((0, int(a == 3)-F(1,25), int(b == 3)-F(1,25)))
    for m, f, g in rows:
        for H1, J1 in zip(H, J):
            W += next(x)*((f*T[m]+g/24)*J1+(g*T[m]+f/24)*H1)
    force = sum(next(x)*((u-t-u*d/2)*H1+(v-t-v*d/2)*J1) for H1, J1 in zip(H, J))
    for _, f, g in rows[5:]:
        W += next(x)*(f+g)
    if spec["pop"] == -1:
        a0 = spec.get("index", 0)
        ca, cb = (int(i == a0)-spec["center"]/25 for i in (a, b))
        multiplier = next(x)
        need(multiplier >= 0, "count sign")
        W -= multiplier*(2*ca*cb+(ca*ca+cb*cb)/24-spec["width"]**2/300)
    need(next(x, None) is None, "unused coefficients")
    for m, A in enumerate(Q):
        K = poly.P()
        for i, row in enumerate(A):
            for j, q in enumerate(row):
                if q:
                    K += q*U[i]*V[j]
                    W -= q*(U[i]*U[j]+V[i]*V[j])/48
        W -= K*T[m]
    return W*d+force, d, d*d


def task(name, item):
    spec, gap = read(name)
    pol = polynomial(spec, *item, gap)
    degrees = [max(key[i] for p in pol for key, v in p.items() if v) for i in range(3)]
    data = [poly.net(p, degrees) for p in pol]
    return " ".join(map(str, [*degrees, *[v for row in zip(*data) for v in row]]))+"\n"


def domains(bands):
    return [(a, b, lo, lo+1) for a, b in combinations_with_replacement(range(bands), 2)
            for lo in (-1, 0) if a != 3]


def boxes(name):
    if name not in EXTRA:
        return domains(4 if name in TAGS else 3)
    out = []
    for a,b in combinations_with_replacement(range(3),2):
        ends = [F(-1), F(0), F(1)]
        if a == b and a < 2 and F(EXTRA[name][1+a]):
            ends = [F(-1), F(0), F(3,4), F(15,16)]
            if a == 1:
                ends += [F(125,128)]
            need(all(x*x+y*y-2*ends[-1]*x*y < F(1,6)
                     for x in FINAL[a] for y in FINAL[a]), "cosine cap")
        out.extend((a,b,l,h) for l,h in zip(ends,ends[1:]))
    return out
