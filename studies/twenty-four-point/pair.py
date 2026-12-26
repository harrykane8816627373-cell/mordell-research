"""24-point radial dual. Inputs are rationals. The floating solver is not imported."""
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
poly.S = 1 << 45
need, boxvar, cheb = poly.need, poly.boxvar, poly.cheb
B = F("102.8614185806")
RADII = [[F(".4"), F(".87")], [F(".87"), F("1.39")], [F(0), F(".4")]]
PI_LO = F("3.141592653589793")

CARDS = {
    "core": (-1,-1,2,2,1,"-.00002"),
    "outer": (-1,2,1,14,2,"-.0001"),
    "c2715": (7,2,0,0,0,"-.00065"),
    "c2913": (9,2,0,0,0,"-.001"),
}
CENTRAL_GAP = F(".15")
DIAMETER_GAP = F(".22")
DIAMETER_BASE = F("-.021")
FIRST = [[F(".5"),F(".87")],[F("1.02"),F("1.39")],[F(".12"),F(".4")]]
MID = FIRST[:2]+[[F(".12"),F(".335")]]
SECOND = [[F(".5"),F(".84")],[F("1.066"),F("1.39")],MID[2]]
FINAL = [[F(".53"),F(".84")],[F("1.066"),F("1.33")],[F(".145"),F(".314")]]
TAGS = {
    "center-floor": (2,0,".12","-.00008",RADII),
    "outer-floor": (1,".87","1.02","-.00005",RADII),
    "inner-floor": (0,".4",".5","-.00003",RADII),
    "center-cap": (2,".335",".4","-.00001",FIRST),
    "inner-max": (0,".84",".87","-.00001",MID),
    "outer-min": (1,"1.02","1.066","-.00001",MID),
    "outer-max": (1,"1.33","1.39","-.0001",MID),
    "center-min": (2,".12",".145","-.00001",MID),
    "center-max": (2,".314",".335","-.00001",SECOND),
    "inner-min": (0,".5",".53","-.00001",SECOND),
}
EXTRA = {
    "inner-angle": (".0182",".24",0,0,FINAL),
    "outer-angle": (".01429",0,".57",0,FINAL),
    "center-angle": (".020",0,0,".06",MID)
}


def surviving():
    out = []
    for i in range(25):
        for m in range(25-i):
            counts = (m,24-i-m,i)
            for card in CARDS.values():
                pop,core,index,center,width,gap = map(F,card)
                if core > 0 and core != i:
                    continue
                if pop < 0:
                    if abs(counts[int(index)]-center) >= width:
                        need(gap < 0, "count gap")
                        break
                elif m == pop:
                    need(i == 2 and 275*gap+CENTRAL_GAP < 0, "edge-weighted gap")
                    break
            else:
                out.append([i,m,24-i-m])
    need(out == [[2,8,14]], "surviving population")
    box = [r.copy() for r in RADII]
    for label, lo, hi, gap, initial in TAGS.values():
        lo,hi = F(lo),F(hi)
        need(all(l <= a <= b <= h for (l,h),(a,b) in zip(initial,box)), "tag premise")
        need(F(gap)<0 and lo<hi, "exclusion")
        if box[label][0] == lo:
            box[label][0] = hi
        else:
            need(box[label][1] == hi, "ceiling")
            box[label][1] = lo
    need(box == FINAL, "radius coverage")
    return out


@lru_cache(None)
def read(name):
    spec = load_spec((HERE/(name+".json")).read_bytes())
    pop, core, index, center, width = 8,2,0,0,0
    dom = box = RADII
    parent = None
    if name == "diameter":
        # The half-turn constrained maximum initially gives a wider outer band.
        pop,core,parent = 0,0,1
        dom = RADII+[[F("1.39"),F("1.4")]]
        box = [RADII[0],[F(".87"),F("1.4")],[F(".208"),F(".4")],dom[3]]
        gap = DIAMETER_BASE
        need(23*DIAMETER_GAP+253*gap < 0 and gap < DIAMETER_GAP and
             F(".208")**2 < F(1,23) and F(45,23) < F("1.4")**2, "diameter bounds")
    elif name in CARDS:
        pop, core, index, center, width, gap = map(F, CARDS[name])
    elif name in TAGS:
        parent, lo, hi, gap, initial = TAGS[name]
        dom = RADII+[[F(lo),F(hi)]]
        box = initial+dom[3:]
    else:
        gap, wi, wo, wc = map(F, EXTRA[name][:4])
        box = EXTRA[name][4]
        need(all(l <= a <= b <= h for (l,h),(a,b) in zip(box,FINAL)), "angle premise")
        need(spec["stage"] == [wi,wo,wc,0,0,0] and spec["lam"] == 1, "cost")
        need(min(wi,wo,wc) >= 0, "weights")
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


def load_spec(raw, cycle=False, degree=23):
    spec = json.loads(raw, parse_int=F, parse_float=F)
    marked = len(spec["dom"]) == 4
    spec["box"] = spec.get("narrow", spec["dom"])
    need(spec["dom"][:3] == RADII and poly.S == 1 << 45, "basis")
    need([spec[k] for k in ("deg", "H", "K")] == [3,7,degree], "degrees")
    spec["x"] = [q/10**13 for q in spec["x"]]
    spec["Q"] = []
    for packed in spec["lower"]:
        n = 12+int(marked)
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
    size = 3*(p+1)+marked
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
    W = (B+F(gap))/276+(F(1, 2)+next(x))*(u+v-2)
    if "stage" in spec and not cyclic:
        weights = spec["stage"]
        if a == b and weights[a]:
            n = [8,14,2][a]
            W -= weights[a]*(angle_upper(F(lo),F(hi))/n-PI_LO**2*(n-2)/(3*n*n))
    rows = [(0, u-1, v-1), (1, r, s), (1, r*u, s*v),
            (2, u*(u-F(45, 23)), v*(v-F(45, 23))),
            (3, r*u*(u-F(44, 23)), s*v*(v-F(44, 23)))]
    for side, count in ((spec.get("index", 0), spec["pop"]), (2, spec["i"])):
        if count > 0:
            rows.append((0, int(group(a) == side)-count/24, int(group(b) == side)-count/24))
    if marked:
        rows.append((0, int(a == 3)-F(1,24), int(b == 3)-F(1,24)))
    for m, f, g in rows:
        for H1, J1 in zip(H, J):
            W += next(x)*((f*T[m]+g/23)*J1+(g*T[m]+f/23)*H1)
    force = sum(next(x)*((u-t-u*d/2)*H1+(v-t-v*d/2)*J1) for H1, J1 in zip(H, J))
    for _, f, g in rows[5:]:
        W += next(x)*(f+g)
    if spec["pop"] == -1:
        a0 = spec.get("index", 0)
        ca, cb = (int(i == a0)-spec["center"]/24 for i in (a, b))
        multiplier = next(x)
        need(multiplier >= 0, "count sign")
        W -= multiplier*(2*ca*cb+(ca*ca+cb*cb)/23-spec["width"]**2/276)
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
        lam = spec["lam"]
        sizes = (8,14,2)
        if step:
            need(a == b and 1 <= step <= sizes[a]//2, "step")
            linear = d*(0 if 2*step == sizes[a] else torque[step-1+3*a])
            quadratic = -lam*d*(F(".65"),F("1.75"),F(".095"))[a]/sizes[a]
        if lam:
            if (a,b) == (0,2):
                cost = ((r-F(".6906")-F(".054")*T[2]+F(".006")*T[4])**2
                        + F(".65")*(F(".017")*T[2]+F(".017")**2/2))/2
            elif (a,b) == (1,2):
                cost = ((r-F("1.197")-F(".013")*T[2])**2
                        + F("1.75")*(F(".018")*T[2]+F(".018")**2/2))/2
            elif (a,b) == (0,1):
                fit = "cyclic" in spec
                q = F(".0134" if fit else ".021")*T[8]
                y = F(".00465" if fit else ".002")
                cost = (q*q-2*q*(s-F("1.197"))+F("1.75")*(y*T[8]/4+y**2/2))/8
            elif a == b == 2:
                cost = (r-F(".227"))**2+(s-F(".227"))**2
            else:
                cost = 0
            W -= lam*cost
    need(next(x, None) is None, "unused coefficients")
    for m, A in enumerate(Q):
        K = poly.P()
        for i, row in enumerate(A):
            for j, q in enumerate(row):
                if q:
                    K += q*U[i]*V[j]
                    W -= q*(U[i]*U[j]+V[i]*V[j])/46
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
        if a == 3 or a == b == 2 and (spec["i"] == 1 or spec.get("parent") == 2):
            continue
        ends = [F(-1), F(0), F(1)]
        if a == b and "stage" in spec and spec["stage"][a]:
            ends = [F(-1), F(0), F(3,4), F(15,16)]
            if a == 1:
                ends += [F(125,128), F(253,256)]
            need(all(x*x+y*y-2*ends[-1]*x*y < F(4,23)
                     for x in spec["box"][a] for y in spec["box"][a]), "cosine cap")
        out.extend((a,b,l,h) for l,h in zip(ends,ends[1:]))
    return out


HIGH = ("h33", "h33-shape")
CYCLES = {
    "h33": (".39",".224",".85",".137",".00621"),
    "h33-shape": (".39",".224",".85",".18",".00804"),
    "joint": (".39",".224",".85",".137",".00679"),
    "tight": (".39",".224",".85",".18",".00849"),
    "upper": (".39",".224",".85",0,".004985"),
    "shape": (".39",".224",".85",".18",".00884"),
}
SECOND_STEP = F(".0097")
SHAPE_GAP = (268*F(CYCLES["shape"][4])+8*SECOND_STEP)/276


def read_cycle(name):
    spec = load_spec((HERE/(name+".json")).read_bytes(), True, 33 if name in HIGH else 23)
    i,o,c,lam,gap = map(F,CYCLES[name])
    need(spec["stage"] == 9 and spec["pop"] == 8 and spec["i"] == 2 and spec["box"] == FINAL
         and spec["dom"] == RADII and spec.get("index",0) == 0, "cycle domains")
    need(spec["width"] == [i,o,c] and spec["lam"] == lam and lam >= 0, "cycle cost")
    need(("cyclic" in spec) == (name in ("joint","tight")+HIGH), "profile")
    return spec, gap


def boxes(name):
    if name not in CYCLES:
        return domains(read(name)[0])
    from arcs import segments
    spec, gap = read_cycle(name)
    slices = [(-1,0),(0,1)] if name in HIGH else [(-1,1)]
    return [(a,b,0,l,h) for a,b in ((0,1),(0,2),(1,2)) for l,h in slices] + [
        (a,a,step,j,0) for a,m in enumerate((8,14,2)) for step in range(1,m//2+1)
        for j in segments(spec["width"][a],a)[1]
    ]


@lru_cache(None)
def cycle_polynomial(name, a, b, step):
    spec, gap = read_cycle(name)
    if name == "shape" and (a,b,step) == (0,0,2):
        gap = SECOND_STEP
    return polynomial(spec, a, b, F(0) if step else F(-1), F(1), gap, step)


def encode(name, item):
    if name not in CYCLES:
        spec, gap = read(name)
        if name in ("c2715","c2913") and item[:2] == (2,2):
            gap = CENTRAL_GAP
        if name == "diameter" and item[:2] == (1,3):
            gap = DIAMETER_GAP
        return task(spec,gap,item)
    import arcs
    a,b,step,j,right = item
    if name in HIGH and not step:
        spec,gap = read_cycle(name)
        pol = polynomial(spec,a,b,F(j),F(right),gap,0)
    else:
        pol = cycle_polynomial(name, a, b, step)
    n = [max(k[i] for p in pol for k,v in p.items() if v) for i in range(3)]
    if step:
        extra = name in ("joint","tight")+HIGH and a < 2
        n[2] = 35 if extra or name in HIGH else 30
        width = F(CYCLES[name][a])
        data = [arcs.net(p,n,width,a,step,j,pol[3:] if i == 0 else ())
                for i,p in enumerate(pol[:3])]
        if extra:
            from spectrum import adjustment
            row = adjustment(name,a,step,j,n)
            need(len(row)==len(data[0]), "cyclic net")
            data[0] = [u+v for u,v in zip(data[0],row)]
    else:
        data = [poly.net(p,n) for p in pol]
    return " ".join(map(str,[*n,*[v for row in zip(*data) for v in row]]))+"\n"
