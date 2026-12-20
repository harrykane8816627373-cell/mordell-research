"""Rigorous product and distance tests for possible global maxima."""
from fractions import Fraction as F
from hashlib import sha256
from math import isqrt, prod
import json
import subprocess
import sys
from pair import HERE, B, need

BASE = HERE.parent / 'validated-maxima'
CERT = HERE.parent / 'validated-maxima-nov8' / 'certificates.json'
for path, digest in [
    (BASE/'dyadic.py', '94ab5e20011cf2742566e7aaf0af71c41e7fc4254e2320dfb4b3af97fcf07ccc'),
    (BASE/'verify_all.py', '4875024b8eacdc48fefdb83b447655270c2fbf8bcf785ddf53337526d5dcc6e0'),
    (CERT, '690856cb9003b94a4ea819f3cb59449f0eedb30efeab253744bd794c723fc950'),
]:
    need(sha256(path.read_bytes()).hexdigest() == digest, str(path))
sys.path.insert(0, str(BASE))
from dyadic import Ball as I, SCALE as S, matmul
from verify_all import equations, verify_row, point_matrix

A = 1 << 38
edges = [(i, j) for i in range(25) for j in range(i)]


def e_bounds(t):
    need(0 < t < 111, "exp argument")
    term = total = F(1)
    for j in range(1, 241):
        term = term*t/j
        total += term
    return total, total + term*t/241/(1-t/242)


def candidate():
    data = json.loads(CERT.read_bytes())
    row, = [r for r in data["rows"] if r["n"] == 25]
    check = verify_row(row, data)
    need(check["classification"] == "strict_local_maximum_mod_rotation", "inertia")
    need(data['radius_exponent'] == 80 and data['center_exponent'] == 256, "scales")
    need(check['preconditioned_residual_upper'] == '2^-257', "residual")
    mid = [I.dyadic(x, 256) for x in row["center_numerators"]]
    box = [I(x.lo-(S >> 256), x.hi+(S >> 256)) for x in mid]
    C = point_matrix(row['inverse_numerators'], data['matrix_exponent'], 49)
    f, _, _ = equations(mid, 25)
    _, jac, _ = equations(box, 25)
    # Interval mean value theorem for the fixed point of t -> t - C F(t).
    cj = matmul(C, jac)
    residual = matmul(C, [[q] for q in f])
    z = []
    for i, line in enumerate(cj):
        rad = sum((I.integer(int(i == j))-v).magnitude() for j, v in enumerate(line))
        rad = (rad >> 256)+1
        z.append(mid[i] - residual[i][0] + I(-rad, rad))
    z.insert(1, I(0))
    return z


def point_data(z, exact, loss):
    x, y = z[::2], z[1::2]
    Q = sum(t.square() for t in z)
    f = [-12*t for t in x+y]
    H = [[I.integer(12*int(i == j)) for j in range(50)] for i in range(50)]
    distances = {}
    for i, j in edges:
        a, b = x[i]-x[j], y[i]-y[j]
        d = distances[i,j] = a.square()+b.square()
        need(d.lo > S//6, "center edge")
        for k, diff in [(0, a), (25, b)]:
            f[i+k] += diff/d
            f[j+k] -= diff/d
        u, v = (a.square()-b.square())/d.square(), 2*a*b/d.square()
        for r, s, sign in [(i,i,1), (j,j,1), (i,j,-1), (j,i,-1)]:
            H[r][s] += sign*u
            H[r+25][s+25] -= sign*u
            H[r][s+25] += sign*v
            H[r+25][s] += sign*v
    t = [-v for v in y]+x
    for i in range(50):
        for j in range(50):
            H[i][j] += 12*(t[i]*t[j])/Q
    D = prod(distances.values(), start=I.integer(1))
    if exact:
        need(D.lo > e_bounds(B)[1]*S, "baseline")
        need(D.hi < e_bounds(B+F(1,10**11))[0]*S, "candidate upper")
        counts = [sum(10000*(a.square()+b.square()).hi < r*r*S for a,b in zip(x,y))
                  for r in (46,90)]
        need(counts == [3,11] and all(10000*(a.square()+b.square()).lo > r*r*S or
              10000*(a.square()+b.square()).hi < r*r*S for a,b in zip(x,y) for r in (46,90)), "bands")
        scale = 10**45
        L, U = D.lo*scale//S, D.hi*scale//S+1
        need(U-L == 1, "candidate interval")
        info = {"delta_times_10^45_floor": str(L), "counts": [3,8,14]}
    else:
        need((Q-25).magnitude()*10**9 < S, "mass error")
        need(sum(t.magnitude()**2 for t in f)*10**12 < S*S, "force error")
        need(D.hi < S*e_bounds(B-loss-F(12,10**9))[0], "comparison product")
        info = {"loss_lower": str(loss)}
    return H, distances, info


def weight(d, R):
    # Upper bound for twice the integral of s^3 / (d |edge(s)|^2).
    D = F(d.lo, S)
    r = F(isqrt(d.lo*10**16//S), 10**8)
    step = R*F(141422,100000)
    need(step < r and step**2 >= 2*R**2 and r*r <= D, "edge displacement")
    total = 0
    for j in range(128):
        t, q = F(j,128), F(j+1,128)
        lower = max((r-step*q)**2, (1-q)*D+t/6-2*R*R*q*(1-t))
        u = A*(q**4-t**4)/(2*D*lower)
        total += u.numerator//u.denominator + 1
    return total


def lower(H):
    B0 = [[(v.lo+v.hi)*A//(2*S) for v in row] for row in H]
    for i, row in enumerate(H):
        B0[i][i] -= sum((v.hi-v.lo)*A//(2*S)+2 for v in row)
    need(B0 == list(map(list, zip(*B0))), "matrix symmetry")
    return B0


def metric(z):
    # One infinitesimal rotation per shell. Only used at the candidate.
    x, y = z[::2], z[1::2]
    groups = [sum(10000*(a.square()+b.square()).lo > r*r*S for r in (46,90))
              for a,b in zip(x,y)]
    t = [-v for v in y]+x
    M = [[I.integer(int(i == j)) for j in range(50)] for i in range(50)]
    for g in range(3):
        ix = [i for i in range(50) if groups[i%25] == g]
        mass = sum(t[i].square() for i in ix)
        for i in ix:
            for j in ix:
                M[i][j] += 87*(t[i]*t[j])/mass
    return lower(M)


def quartic(H, distances, R, shift, exe, D=None):
    # Lower bound for 10 A ((H + shift I)[v] D[v] - R^2 sum w |v_i-v_j|^4).
    B0 = lower(H)
    for i in range(50):
        B0[i][i] += (shift*A)//1

    def index(i, j):
        i, j = max(i,j), min(i,j)
        return i*(i+1)//2+j

    ix = [[index(i,j) for j in range(50)] for i in range(50)]
    M = [[0]*1275 for _ in range(1275)]
    for k, p in enumerate(ix):
        for l, q in enumerate(ix):
            u = D[k][l] if D is not None else A*int(k == l)
            if u:
                for a, row in zip(p, B0):
                    target = M[a]
                    for b, value in zip(q, row):
                        target[b] += 10*value*u
    for i, row in enumerate(M):
        M[i] = [v//A for v in row]
        M[i][i] -= len(row)
    for (i,j), d in distances.items():
        w = (R**2*weight(d,R))//1+1
        x, y = [(i,1),(j,-1)], [(i+25,1),(j+25,-1)]

        def cross(a,b):
            return [(ix[r][s], c*f) for r,c in a for s,f in b]

        xx, yy, xy = cross(x,x), cross(y,y), cross(x,y)
        for scale, terms in [(3,xx+yy), (7,xx+[(a,-b) for a,b in yy]), (28,xy)]:
            for a,c in terms:
                for b,f in terms:
                    M[a][b] -= scale*w*c*f
    need(M == list(map(list, zip(*M))), "quartic symmetry")
    src = "\n".join(" ".join(map(str,row[:i+1])) for i,row in enumerate(M))+"\n"
    result = subprocess.run([exe], input=src, text=True, capture_output=True, check=True)
    words = result.stdout.split()
    need(words[:2] == ["PASS", "1275"] and int(words[2]) > 0, "quartic")
    return int(words[2])


def run(exe):
    comparisons = json.loads((HERE/'comparisons.json').read_bytes())
    need(len(comparisons) == 3 and all(len(z) == 50 for z in comparisons), "comparison size")
    centers = [candidate()]+[[I.integer(t)/10**12 for t in z] for z in comparisons]
    out = []
    for i, z in enumerate(centers):
        R = F([".029", ".18", ".21", ".25"][i])
        loss = F(["0", ".0228", ".047", ".095"][i])
        shift = F(["-.0001", ".068", ".14", ".28"][i])
        if i:
            need(shift+4*R/10**6 < 3*loss, "exclusion margin")
            shift /= R**2
        H, d, info = point_data(z, not i, loss)
        pivot = quartic(H, d, R, shift, exe)
        out.append(dict(info, radius=str(R), shift=str(shift), min_integer_pivot=pivot))
        if not i:
            D = metric(z)
            # The two positive factors can each be replaced by a lower bound.
            from pair import poly
            T = lower(H)
            for j in range(50):
                T[j][j] += (shift*A)//1
            for M in (T,D):
                poly.positive([list(map(F,row)) for row in M])
            extra = quartic(H, d, F(".14"), shift, exe, D)
            out[0]["ellipsoid"] = dict(radius="7/50", multiplier=87, min_integer_pivot=extra)
    return out
