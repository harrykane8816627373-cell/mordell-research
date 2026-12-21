"""23-point radial dual. Inputs are rationals. The floating solver is not imported."""
from fractions import Fraction as F
from functools import lru_cache
from hashlib import sha256
from itertools import combinations_with_replacement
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
B = F("95.828120004")
RADII = [[F(".36"), F(".84")], [F(".84"), F("1.39")], [F(0), F(".36")]]
PI_LO = F("3.141592653589793")
CARDS = {
    "core": (-1,-1,2,"1.5","1.5","-.02"),
    "outer": (-1,-1,1,"14","2","-.002"),
    "c1715": (7,1,0,0,0,"-.0001"),
    "c1913": (9,1,0,0,0,"-.0007"),
    "c2615": (6,2,0,0,0,"-.0007"),
    "c2714": (7,2,0,0,0,"-.00005"),
    "c2813": (8,2,0,0,0,"-.00005"),
    "c1814": (8,1,0,0,0,".0115"),
}
MID = [[F(".485"), F(".84")], [F("1.01"), F("1.39")], [F(0), F(".13")]]
FINAL = [[F(".5"), F(".81")], [F("1.047"), F("1.34")], [F(0), F(".1")]]
TAGS = {
    "inner-floor": (0,".36",".485","-.0005",RADII),
    "outer-floor": (1,".84","1.01","-.0005",RADII),
    "center": (2,".13",".36","-.0005",RADII),
    "inner-min": (0,".485",".5","-.0001",MID),
    "outer-min": (1,"1.01","1.047","-.0001",MID),
    "inner-max": (0,".81",".84","-.0001",MID),
    "outer-max": (1,"1.34","1.39","-.0001",MID),
    "center-max": (2,".1",".13","-.0001",MID),
}
EXTRA = {
    "inner-angle": (".0175",".24",0,0),
    "outer-angle": (".01375",0,".55",0),
}


def surviving():
    out = []
    for i in range(24):
        for m in range(24-i):
            counts = (m,23-i-m,i)
            bounds = []
            for card in CARDS.values():
                pop, core, index, center, width, gap = map(F, card)
                if pop < 0:
                    if abs(counts[int(index)]-center) >= width:
                        bounds.append(gap)
                elif (m,i) == (pop,core):
                    bounds.append(gap)
            need(bounds, "missing count case")
            if min(bounds) > 0:
                out.append([i,m,23-i-m,str(min(bounds))])
    need(out == [[1,8,14,"23/2000"]], "surviving population")
    for start, end in [(RADII,MID), (MID,FINAL)]:
        box = [r.copy() for r in start]
        for label, lo, hi, gap, initial in TAGS.values():
            if start != initial:
                continue
            lo,hi = F(lo),F(hi)
            need(F(gap)<0 and lo<hi, "exclusion")
            if box[label][0] == lo:
                box[label][0] = hi
            else:
                need(box[label][1] == hi, "ceiling")
                box[label][1] = lo
        need(box == end, "radius coverage")
    return out


def read(name):
    spec = load_spec((HERE/(name+".json")).read_bytes())
    pop, core, index, center, width = 8,1,0,0,0
    dom = box = RADII
    parent = None
    if name in CARDS:
        pop, core, index, center, width, gap = map(F, CARDS[name])
    elif name in TAGS:
        label, lo, hi, gap, initial = TAGS[name]
        interval = [F(lo),F(hi)]
        if label == 2:
            box = initial[:2]+[interval]
        else:
            parent = label
            dom = RADII+[interval]
            box = initial+[interval]
    else:
        gap, wi, wo, wr = map(F, EXTRA[name])
        need(spec["stage"] == [wi,wo,0,wr,wr,wr] and spec["lam"] == 1, "cost")
        need(min(wi,wo,wr) >= 0, "weights")
        box = MID
    need(("stage" in spec) == (name in EXTRA), "unexpected cost")
    need(spec.get("parent") == parent and spec["box"] == box and spec["dom"] == dom,
         "incorrect labels or domains")
    need([spec[k] for k in ("pop","i","index","center","width")] ==
         [pop,core,index,center,width], "card hypotheses")
    return spec, F(gap)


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
    for j in range(1, 3073):
        if j > 1:
            den = j*(2*j-1)
            coeff = (coeff*2*(j-1)**2+den-1)//den
        out = [0]*35
        for i, v in enumerate(power):
            out[i] += left*v
            out[i+1] += right*v
        out[33] += out[34]
        power = [(v+scale-1)//scale for v in out[:34]]
        if j == 3072:
            coeff = (coeff*scale+scale-left-right-1)//(scale-left-right)
        for i, v in enumerate(power):
            total[i] += coeff*v
    return poly.P({(0,0,i): F(v,scale**2) for i,v in enumerate(total)})


def load_spec(raw, cycle=False):
    spec = json.loads(raw, parse_int=F, parse_float=F)
    marked = len(spec["dom"]) == 4
    spec["box"] = spec.get("narrow", spec["dom"])
    need(spec["dom"][:3] == (FINAL if cycle else RADII) and poly.S == 1 << 42, "basis")
    need([spec[k] for k in ("deg", "H", "K")] == [3,6 if cycle else 7,23], "degrees")
    spec["x"] = [q/10**13 for q in spec["x"]]
    spec["Q"] = []
    for packed in spec["lower"]:
        n = 10 if cycle else 12+int(marked)
        need(len(packed) == n*(n+1)//2, "triangle")
        def entry(i, j):
            a, b = max(i,j), min(i,j)
            return packed[a*(a+1)//2+b]/10**13
        spec["Q"].append([[entry(i,j) for j in range(n)] for i in range(n)])
    return spec


def polynomial(spec, a, b, lo, hi, gap, step=None):
    Q, dom = [[r[:] for r in A] for A in spec["Q"]], spec["dom"]
    k, p, h = (int(spec[t]) for t in ("K", "deg", "H"))
    marked = len(dom) == 4
    cyclic = step is not None
    size = 10 if cyclic else 3*(p+1)+marked
    need(len(Q) == k+1 and k >= 3, "harmonics")
    for A in Q:
        need(len(A) == size, "matrix size")
        for i in range(size):
            A[i][i] += F(1, 500000000 if cyclic else 50000000)
        poly.positive(A)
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
    W = (B+F(gap))/253+(F(1, 2)+next(x))*(u+v-2)
    if "stage" in spec and not cyclic:
        weights = spec["stage"]
        if a == b and weights[a]:
            n = [8,14,1][a]
            W -= weights[a]*(angle_upper(F(lo),F(hi))/n-PI_LO**2*(n-2)/(3*n*n))
        ref = [F(".6399"), F("1.18694"), F(0)]
        W -= weights[3]*((r-ref[a])**2+(s-ref[b])**2)/22
    rows = [(0, u-1, v-1), (1, r, s), (1, r*u, s*v),
            (2, u*(u-F(43, 22)), v*(v-F(43, 22))),
            (3, r*u*(u-F(42, 22)), s*v*(v-F(42, 22)))]
    for side, count in ((spec.get("index", 0), spec["pop"]), (2, spec["i"])):
        if count > 0:
            rows.append((0, int(group(a) == side)-count/23, int(group(b) == side)-count/23))
    if marked:
        rows.append((0, int(a == 3)-F(1,23), int(b == 3)-F(1,23)))
    for m, f, g in rows:
        for H1, J1 in zip(H, J):
            W += next(x)*((f*T[m]+g/22)*J1+(g*T[m]+f/22)*H1)
    force = sum(next(x)*((u-t-u*d/2)*H1+(v-t-v*d/2)*J1) for H1, J1 in zip(H, J))
    for _, f, g in rows[5:]:
        W += next(x)*(f+g)
    if spec["pop"] == -1:
        a0 = spec.get("index", 0)
        ca, cb = (int(i == a0)-spec["center"]/23 for i in (a, b))
        multiplier = next(x)
        need(multiplier >= 0, "count sign")
        W -= multiplier*(2*ca*cb+(ca*ca+cb*cb)/22-spec["width"]**2/253)
    if cyclic:
        sizes = (8,14)
        for side, m in enumerate(sizes):
            for j in range(1,m//2):
                sign = int(step == j)-2*int(step == m//2)
                for l in range(h+1):
                    coeff = next(x)
                    ix = side*(h+1)+l
                    if a == b == side:
                        W += coeff*sign*(H[ix]+J[ix])
        torque = [next(x) for _ in range(9)]
        A, D, H0, e, wi, wo = map(F, (".6399","1.18694",".00986",".00234",".545","1.675"))
        lam = spec["lam"]
        if b == 2:
            cost = v/22
        elif step:
            need(a == b and 1 <= step <= sizes[a]//2, "step")
            cost = ((r-A)**2+(s-A)**2)/7 if a == 0 else 0
            linear = d*(0 if 2*step == sizes[a] else torque[step-1+3*a])
            quadratic = -lam*d*(wi,wo)[a]/sizes[a]
        else:
            need(a == 0 and b == 1, "cross edge")
            cost = ((s-D-H0*T[8])**2+2*wo*e*T[8]/8+wo*e**2/2)/8
        W -= lam*cost
    need(next(x, None) is None, "unused coefficients")
    for m, A in enumerate(Q):
        K = poly.P()
        for i, row in enumerate(A):
            for j, q in enumerate(row):
                if q:
                    K += q*U[i]*V[j]
                    W -= q*(U[i]*U[j]+V[i]*V[j])/44
        W -= K*T[m]
    result = W*d+force, d, d*d
    return (*result,linear,quadratic) if step else result


def task(spec, gap, item):
    pol = polynomial(spec, *item, gap)
    degrees = [max(key[i] for p in pol for key, v in p.items() if v) for i in range(3)]
    data = [poly.net(p, degrees) for p in pol]
    return " ".join(map(str, [*degrees, *[v for row in zip(*data) for v in row]]))+"\n"



def domains(spec):
    out = []
    for a,b in combinations_with_replacement(range(len(spec["dom"])), 2):
        if a == 3 or a == b == 2 and spec["i"] == 1:
            continue
        ends = [F(-1), F(0), F(1)]
        if a == b and "stage" in spec and spec["stage"][a]:
            ends = [F(-1), F(0), F(3,4), F(15,16)]
            if a == 1:
                ends += [F(125,128), F(253,256)]
            need(all(x*x+y*y-2*ends[-1]*x*y < F(2,11)
                     for x in spec["box"][a] for y in spec["box"][a]), "cosine cap")
        out.extend((a,b,l,h) for l,h in zip(ends,ends[1:]))
    return out


CYCLES = {
    "cycle": (".383", ".224", ".105", ".00154"),
    "tube": (".24", ".15", ".105", ".00096"),
}


def read_cycle(name):
    spec = load_spec((HERE/(name+".json")).read_bytes(), True)
    i,o,lam,gap = map(F,CYCLES[name])
    need(spec["stage"] == 9 and spec["pop"] == 8 and spec["dom"] == spec["box"] == FINAL,
         "cycle domains")
    need(spec["width"] == [i,o] and spec["lam"] == lam and lam > 0, "cycle cost")
    spec["i"] = F(1)
    return spec, gap


def boxes(name):
    if name not in CYCLES:
        return domains(read(name)[0])
    from arcs import segments
    spec, gap = read_cycle(name)
    return [(a,b,0,-1,1) for a,b in ((0,1),(0,2),(1,2))] + [
        (a,a,step,j,0) for a,m in enumerate((8,14)) for step in range(1,m//2+1)
        for j in segments(spec["width"][a],a)[1]
    ]


@lru_cache(None)
def cycle_polynomial(name, a, b, step):
    spec, gap = read_cycle(name)
    return polynomial(spec, a, b, F(0) if step else F(-1), F(1), gap, step)


def encode(name, item):
    if name not in CYCLES:
        return task(*read(name), item)
    import arcs
    a,b,step,j,_ = item
    pol = cycle_polynomial(name, a, b, step)
    n = [max(k[i] for p in pol for k,v in p.items() if v) for i in range(3)]
    if step:
        n[2] = 28
        width = F(CYCLES[name][a])
        data = [arcs.net(p,n,width,a,step,j,pol[3:] if i == 0 else ())
                for i,p in enumerate(pol[:3])]
    else:
        data = [poly.net(p,n) for p in pol]
    return " ".join(map(str,[*n,*[v for row in zip(*data) for v in row]]))+"\n"
