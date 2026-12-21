"""Check the conversion from the shape certificate to the phase template."""

from math import isqrt
import re
import json
import phase as ph

from pair import CYCLES, EXTRA, F, HERE, SHAPE_GAP, need


def root(x):
    return F(isqrt(int(x*10**24))+1, 10**12)


def aligned(modes):
    raw = json.loads((HERE/"peak.json").read_bytes())
    norm2 = ph.zero
    for g,n in enumerate((8,14,2)):
        w = ph.C(ph.one)
        for j in range(n):
            t = ph.C()
            for (h,p,q),v in modes.items():
                if h != g:
                    continue
                f = (q-p,-q,p)[g]
                a = ph.C(ph.one)
                for _ in range(f%n):
                    a = a*w
                t = t+a*(ph.num(v.numerator)/v.denominator)
            x,y = raw[(0,8,22)[g]+j]
            z = ph.C(ph.I.dyadic(x,300),ph.I.dyadic(y,300))*w.conj()
            need(z.a.lo>ph.S//5 and 10*z.b.magnitude()<z.a.lo, "order and mean directions")
            norm2 += (z-t).norm()
            w = w*ph.unit(n)
    need(norm2.hi*10**6<ph.S, "peak template distance")


def distance_bound(limit):
    a,b = F(".276"),F(".159")
    for j,name,cap in [(1,"inner-angle",a*a),(2,"outer-angle",b*b),(3,"center-angle",F(1,3))]:
        t = EXTRA[name]
        need(F(t[0])/F(t[j]) <= cap, "sorted angular errors")
    need(root(7*34)<F("15.43"), "mixed derivative")
    def polar(x,y):
        return (limit+F(".65")*F(".034")*x*x+F("1.75")*F(".052")*y*y
                +2*F(".013")*F(".021")*(F("15.43")*y+34*y*y))
    energy = polar(a,b)
    for _ in range(4):
        a = min(a,F(".034")+root(energy/F(".65")))
        b = min(b,F(".048")+root(energy/F("1.75")))
        energy = polar(a,b)
    need(energy<F(".24")**2, "polar errors")
    kappa = F("1.08")
    for k,w,c in [(F(".132"),F(".65"),F(".751")*F(".84")),
                  (F(".194"),F("1.75"),F("1.231")*F("1.33"))]:
        need((kappa**2-1)*(kappa**2*w-c-k*k)>k*k, "angular shear")
    need(F(".227")*F(".314")<F(".095"), "central angular weight")
    need(7*(F(".018")**2+F(".002")**2)<F(".048")**2, "outer shift")
    drift = root((F(".132")*F(".034"))**2+(F(".194")*F(".048"))**2)
    remainder = root(8*(F(".06")*F(".017")+F(".751")*F(".017")**2/2)**2
                     +14*(F(".034")*F(".02")+F("1.231")*F(".02")**2/2)**2)
    need(drift<F(".0104") and remainder<F(".0048"), "linearization errors")
    # Use the total radial errors when bounding the two mean directions.
    tilt=[]
    for n,dev,x,r,h,cap in [
            (8,root(4*F(".054")**2+8*F(".006")**2)+F(".132")*a,a,".6906",".84",".025"),
            (14,root(7*(F(".013")**2+F(".021")**2))+F(".194")*b,b,"1.197","1.33",".004")]:
        r,h,cap = map(F,(r,h,cap))
        d = root(energy)+dev
        tilt.append((d*x+r*x**3/6)/(n*r-root(n)*d-h*x*x/2))
        need(d*x+r*x**3/6 < cap*(n*r-root(n)*d-h*x*x/2),"group orientation")
    need((8*a)**3/48<F(".225"), "eighth harmonic imaginary part")
    need(F(".417")**2<F(4,23), "sum of central radii")
    inner = EXTRA["inner-angle"]
    need(4*F(inner[0])/F(inner[1]) < F(".304"), "eighth harmonic average")

    # The only template coefficients used in both estimates are in mesh.cpp.
    src = (HERE/"mesh.cpp").read_text(encoding="utf8")
    table = src.split("constexpr Mode modes[]={")[1].split("};")[0].strip().splitlines()
    modes = {}
    for row in table:
        m = re.fullmatch(r"\{([012]),(-?\d+),(-?\d+),(-?\d+)\},",row.strip())
        need(m is not None, "mode format")
        g,p,q,v = map(int,m.groups())
        need((g,p,q) not in modes and p%2==0 and q%2==0, "distinct even frequencies")
        need((g!=0 or q%14==0) and (g!=1 or (q-p)%8==0) and
             (g!=2 or p==q==0), "cyclic relabeling")
        modes[g,p,q] = F(v,10**6)
    aligned(modes)
    U = {(0,0,0):F(".6906"),(1,0,0):F("1.197"),(2,0,0):F(".227")}
    for e in [-1,1]:
        U[0,e*2,0] = (F(".054")-e*F(".6906")*F(".017"))/2
        U[0,e*4,0] = -F(".003")
        U[1,e*2,e*2] = (F(".013")-e*F("1.197")*F(".018"))/2
        U[1,0,e*8] = (F(".021")-e*F("1.197")*F(".002"))/2
    # For the C group keep radial and angular errors separate. The I,O
    # reference columns have nonzero variance over the two C choices.
    variance = 8*sum(U[0,e*2,0]**2 for e in [-1,1])+14*sum(U[1,e*2,e*2]**2 for e in [-1,1])
    terms = [[F(0)]*8,[F(0)]*14]
    changing = []
    for key in modes.keys() | U.keys():
        g,p,q = key
        if g==2:
            continue
        j = (q-p,-q)[g]%len(terms[g])
        t,u = modes.get(key,0),U.get(key,0)
        angle = abs(int(g==0)-p+q)*tilt[0]+abs(int(g==1)-q)*tilt[1]
        if not p and not q:
            error = abs(u-t)
        elif abs(p) in (2,4) and u:
            changing.append((g,j,abs(p),u,t,angle))
            continue
        elif g==1 and abs(q)==8:
            need(u>0 and t>0, "eighth harmonic signs")
            real = max(abs(u-t*(1-angle**2/2)),abs(u*max(F(".696"),1-4*a*a)-t))
            error = root(real**2+(u*(8*a)**3/48+t*angle)**2)
        else:
            need(not u, "missing comparison")
            error = abs(t)
        terms[g][j]+=error
    need(modes[2,0,0]==F(".226913"), "C coefficient")
    need(2*max(F(".314")-F(".227"),F(".227")-F(".145"))**2<F(".13")**2,"C radii")
    worst = F(0)
    count = 0
    for i in range(41):
        l,h=F(i,100),F(i+1,100)
        tan_upper=(h-h**3/6+h**5/120)/(1-h*h/2)
        attenuation = {k:(1-(k*h)**2/2+(k*h)**4/24-(k*h)**6/720,
                          1-(k*l)**2/2+(k*l)**4/24) for k in (2,4)}
        V = variance*(1-attenuation[2][1]**2)
        for j in range(13):
            r,s = F(j,100),F(j+1,100)
            pair = r*r+F(".19")*l*l
            if energy<=pair:
                continue
            count += 1
            shift = min(F(169,459),root(2)*s/F(".417"))*tan_upper
            budget = [row[:] for row in terms]
            for group,col,k,u,t,v in changing:
                angle = v+k*shift
                budget[group][col]+=max(root((u*f-t)**2+max(0,u*t*f)*angle**2)
                                         for f in attenuation[k])
            transfer = root(sum(len(row)*sum(t*t for t in row) for row in budget))
            active = (kappa*root(energy-pair)+drift+remainder)**2 - V
            if active<0:
                continue
            central = (s+root(2)*F(".000087"))**2 + 2*F(".314")*F(".227")*h*h
            result = root((root(active)+transfer)**2+central)
            worst = max(worst,result)
    return energy,worst,count


def converted():
    energy,worst,count = distance_bound(SHAPE_GAP/F(CYCLES["shape"][3]))
    _,small,_ = distance_bound(F(".011"))
    need(0<worst<F(".3261") and 0<small<F(".199"), "distance bounds")
    return dict(polar_squared=str(energy), distance_upper=str(worst),
                unique_within="1/5", central_boxes=count, at_cost_011=str(small))
