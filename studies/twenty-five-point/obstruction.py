"""Affine obstructions with either two or three fixed sites."""
import json
from pair import F, FINAL, RADII, HERE, need
from cycles import CARDS, HIGH, SIZES, read_cycle
from phase import C, I, S, one, zero, num, sqrt_ball, unit
from spectrum import dyadic, rows
from dyadic import matmul, transpose

GROUPS = [range(8), range(8, 22), range(22, 25)]
END = (0, 8)


def power(x, k):
    y = C(one)
    for _ in range(k):
        y = y*x
    return y


def parts(z):
    return [v.a for v in z] + [v.b for v in z]


def force(p, i):
    return sum(((p[i]-z).conj().inv() for j,z in enumerate(p) if i != j), C()) - p[i]*12


def equations(p, w, fixed, col=None):
    h = [C() for _ in range(4)]
    gauge = [zero]*3
    mass = zero
    for g, indices in enumerate(GROUPS):
        for i in indices:
            z = p[i]
            u = z.norm()
            v = u-num(47)/24
            t = u-num(46)/24
            if col is None:
                terms = [z, z*u, z*z*v, z*z*z*t]
                mass += u-1
                gauge[g] += (z*w[i].conj()).b
            else:
                if i != col % 25:
                    continue
                dz = C(one) if col < 25 else C(zero, one)
                du = 2*(dz*z.conj()).a
                terms = [dz, dz*u+z*du, z*dz*(2*v)+z*z*du, z*z*dz*(3*t)+z*z*z*du]
                mass += du
                gauge[g] += (dz*w[i].conj()).b
            h = [x+y for x,y in zip(h, terms)]
    if col is None:
        f = [force(p,i) for i in fixed]
    else:
        # Endpoints are fixed. The differentiated term is 1/conj(z_i-z_j).
        j = col % 25
        f = [power((p[i]-p[j]).conj().inv(), 2)*dz.conj() for i in fixed]
    return parts(h)+[mass]+gauge+parts(f)


def enclose(row, w, fixed):
    dim = 12+2*len(fixed)
    free = row["free"]
    need(len(free) == len(set(free)) == dim and
         all(0 <= j < 50 and j % 25 not in fixed for j in free), "free variables")
    x = [num(t)/10**14 for t in row["x"]]
    need(len(x) == 50, "coordinate count")
    center = [C(a,b) for a,b in zip(x, x[25:])]
    radius = S//10**10
    for j in free:
        x[j] += I(-radius, radius)
    box = [C(a,b) for a,b in zip(x, x[25:])]
    a = [[num(t)/10**10 for t in r] for r in row["inverse"]]
    need(len(a) == dim and all(len(r) == dim for r in a), "inverse")
    residual = matmul(a, [[b] for b in equations(center,w,fixed)])
    jac = transpose([equations(box,w,fixed,j) for j in free])
    aj = matmul(a, jac)
    for i,r in enumerate(aj):
        need(100*residual[i][0].magnitude() < radius, "residual")
        need(100*sum((x-int(i==j)).magnitude() for j,x in enumerate(r)) < S, "contraction")
    return box


def angle(v):
    need(v.a.lo > 0, "ray")
    t = v.b/v.a
    need(2*t.magnitude() < S, "angle expansion")
    z = zero
    for k in reversed(range(50)):
        z = one/(2*k+1)-t.square()*z
    return t*z+I(-(S >> 99), S >> 99)


def exponential(t):
    need(t.magnitude() < S, "small phase")
    v = C(one)
    for k in range(1,45):
        v = C(one)+C(zero,t)*v*(one/(45-k))
    e = I(-(S >> 150), S >> 150)
    return v+C(e,e)


def features(p,w,modes,triple):
    variances = (44,16,25) if triple else (24,15,26)
    ordinary = [[C() for _ in range(12)] for _ in range(33)]
    cyclic = [[], []]
    radial, variance = zero, []
    unit_error, dev, offset = [], [], []
    for g,indices in enumerate(GROUPS):
        origin = num((737,1204,299)[g])/1000
        n = len(indices)
        angles = []
        for i in indices:
            r = sqrt_ball(p[i].norm())
            a,b = map(dyadic,FINAL[g])
            need(a.hi < r.lo and r.hi < b.lo, "radius")
            dr = r-origin
            offset.append(8*dr)
            radial += dr.square()
            direction = p[i]*(1/r)
            unit_error.append(direction*w[i].conj())
            angles.append(angle(unit_error[-1]))
            lo,hi = map(dyadic,RADII[g])
            x = (2*r-lo-hi)/(hi-lo)
            basis = (one,x,2*x.square()-1,4*x.square()*x-3*x)
            h = C(one)
            for line in ordinary:
                for j,bj in enumerate(basis):
                    line[4*g+j] += h*bj
                h = h*direction
            c = C()
            for a,b,d,v in modes:
                if a == g:
                    c += power(w[i],(d-b,-d,b)[g] % n)*(num(v)/10**6)
            dev.append(p[i]-w[i]*c)
        var = sum(v.square() for v in angles)
        need(var.hi*1000 < variances[g]*S, "angle order and variance")
        variance.append(var)
        if g < 2:
            mean = sum(angles)/n
            for a,_,k,m in rows():
                if a != g:
                    continue
                z = [power(w[i],m)*power(unit_error[i],k) for i in indices]
                pair = [sum(z,C()),sum((v*offset[i] for v,i in zip(z,indices)),C())]
                cyclic[0].append(pair)
                cyclic[1].append([u*exponential(-k*mean) for u in pair])
    d2 = sum(v.norm() for v in dev)
    lo, hi = (222,238) if triple else (198,208)
    need(lo**2*S < d2.lo*10**6 and d2.hi*10**6 < hi**2*S, "D")
    need(max(force(p,i).norm().lo for i in range(25))*400 > 256*S, "nonzero force")
    need(1000*(dev[0]-dev[22]).a.hi < 86*S, "axial bound")
    change = dev[0]-dev[8]
    y, lo, hi = (10259,1030,104) if triple else (9690,976,98)
    need(change.b.lo*100000 > y*S and lo**2*S < change.norm().lo*10**8 and
         change.norm().hi*10**6 < hi**2*S, "positive imaginary branch")
    excess = zero
    hits = 0
    for i in range(25):
        for j in range(i):
            need((p[i]-p[j]).norm().lo*6 > S, "separation")
            e = dev[i]-dev[j]
            t = p[i]-p[j]-e
            need(e.norm().hi*100 < 2*S, "vector envelope")
            if (j,i) == END:
                need(469**2*S > t.norm().hi*10**6, "selected edge")
            elif t.norm().lo*10**6 <= 1059**2*S:
                need(e.norm().hi < change.norm().lo, "maximal short edge")
            if triple and t.norm().lo*10**6 <= 1044**2*S:
                need(t.norm().hi*10**6 < 1044**2*S, "short classification")
                u = sqrt_ball(e.norm())
                hits += u.lo*10000 > 865*S
                t2 = (u+num(35)/10000).square()
                if 10000*t2.hi > 81*S:
                    r = sqrt_ball(t.norm())-num(35)/10000
                    need(r.lo > 0, "positive denominator")
                    excess += (num(81)/100)*t2*(t2-num(81)/10000)/r.square().square()
    if triple:
        need(hits >= 17 and 10**8*change.norm().hi < 1031**2*S, "many active edges")
        need(10000*excess.hi < 40*S, "weighted excess")
    return ordinary, cyclic, variance+[radial]


def average(*values):
    if isinstance(values[0], list):
        return [average(*v) for v in zip(*values, strict=True)]
    return sum(values[1:], values[0])*(one/len(values))


def ordinary_sum(spec, u):
    total = zero
    for q,x in zip(spec["Q"], u):
        for j,v in enumerate(x):
            total += v.norm()*dyadic(q[j][j]+F(1,10**9))
            for l in range(j):
                total += (v.conj()*x[l]).a*dyadic(2*q[j][l])
    return total/2


def cyclic_sum(spec,u):
    total = zero
    need(len(spec["cyclic"]) == len(u) == 131, "cyclic rows")
    for row,(x,y) in zip(spec["cyclic"], u):
        a,b,c = (dyadic(t/10**13) for t in row)
        total += a*x.norm()+2*b*(x.conj()*y).a+c*y.norm()
    return total/2


def verify(modes, triple=False):
    w = [power(unit(n),j) for n in SIZES for j in range(n)]
    fixed = (0,8,22) if triple else END
    data = json.loads((HERE/("triplet.json" if triple else "doublet.json")).read_bytes())
    need(len(data) == len(fixed), "sample count")
    need(all(r["x"][j] == data[0]["x"][j] for r in data for i in fixed
             for j in (i,i+25)), "shared sites")
    samples = [features(enclose(r,w,fixed),w,modes,triple) for r in data]
    u,v,cost = [average(*x) for x in zip(*samples, strict=True)]
    results = {}
    for name,params in (CARDS | HIGH).items():
        spec,gap = read_cycle(name)
        for sample in samples:
            need(ordinary_sum(spec,sample[0]).lo*100 > (17 if triple else 20)*S, "individual Fourier cost")
        k0 = ordinary_sum(spec,u)
        k1 = max(cyclic_sum(spec,x).hi for x in v)
        pen = sum(dyadic(F(t))*x for t,x in zip(params[1:],cost))
        upper = (10**6*(k0.hi+k1+pen.hi))//S+1
        need(F(upper,10**6) < gap, "affine obstruction: "+name)
        results[name] = upper
    return results


if __name__ == "__main__":
    from vectors import geometry
    for triple in (False, True):
        print("PASS. Affine relaxation only. Upper bounds in millionths:", verify(geometry(), triple))
