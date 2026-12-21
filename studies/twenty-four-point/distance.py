"""Check the conversion from the shape certificate to the phase template."""

from math import isqrt
import re
import json
import phase as ph

from pair import EXTRA, F, HERE, need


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


def converted():
    a,b = F(".276"),F(".159")
    for j,name,cap in [(1,"inner-angle",a*a),(2,"outer-angle",b*b),(3,"center-angle",F(1,3))]:
        t = EXTRA[name]
        need(F(t[0])/F(t[j]) <= cap, "sorted angular errors")
    need(root(7*34)<F("15.43"), "mixed derivative")
    energy = (F(".06643")+F(".65")*F(".034")*a*a+F("1.75")*F(".052")*b*b
              +2*F(".013")*F(".021")*(F("15.43")*b+34*b*b))
    need(energy<F(".269")**2, "polar errors")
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
    for n,d,x,r,l,h,cap in [(8,".161",a,".6906",".53",".84",".032"),
                             (14,".133",b,"1.197","1.066","1.33",".006")]:
        d,r,l,h,cap = map(F,(d,r,l,h,cap))
        need(max(r-l,h-r)<=d and root(n)*d*x+r*x**3/6 < cap*(n*l-h*x*x/2),
             "group orientation")
    c = F(".409")
    need(2*c*c>F(1,3) and F(169,459)*(c-c**3/6+c**5/120)<F(".162")*(1-c*c/2),
         "pair orientation")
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
    costs = []
    for group,n in enumerate([8,14,2]):
        terms = [F(0)]*n
        for key in modes.keys() | U.keys():
            g,p,q = key
            if g!=group:
                continue
            t,u = modes.get(key,0),U.get(key,0)
            angle = (abs(p)*F(".162")+abs(int(g==0)-p+q)*F(".032")
                     +abs(int(g==1)-q)*F(".006"))
            def change(r):
                return root((u*r-t)**2+max(0,u*t*r)*angle**2)
            if not p and not q:
                error = abs(u-t)
            elif abs(p)==2:
                error = max(change(r) for r in (F(2,3),1))
            elif abs(p)==4:
                need(not u or angle<1, "fourth harmonic shift")
                error = abs(u-t)+abs(u)*F("1.2")
            elif g==1 and abs(q)==8:
                error = change(1)+abs(u)*F(".304")
            else:
                need(not u, "missing comparison")
                error = abs(t)
            terms[(q-p,-q,p)[g]%n]+=error
        costs.append(n*sum(t*t for t in terms))
    need(sum(costs)<F(".098")**2, "template comparison")
    upper = kappa*F(".269")+F(".0104")+F(".0048")+F(".098")
    need(upper<F(".404"), "full distance")
    return dict(polar_squared=str(energy), distance_upper=str(upper),
                unique_within="139/1000")
