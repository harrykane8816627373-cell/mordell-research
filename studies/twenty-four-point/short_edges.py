"""Bound the number of eligible short edges for every two-phase template."""
from functools import lru_cache
from hashlib import sha256
import json
from math import factorial
from pathlib import Path
import re
from fractions import Fraction as F

import phase as ph
from phase import C, S, need, num, one


def power(z, k):
    if k < 0:
        return power(z.conj(), -k)
    v = C(one)
    for _ in range(k):
        v = v*z
    return v


@lru_cache(None)
def direction(t, k):
    x = num(t.numerator)/t.denominator
    return power(C((1-x*x)/(1+x*x), 2*x/(1+x*x)),k)


def modes():
    root = Path(__file__).resolve().parent
    report = json.loads((root/'verification_report.json').read_bytes())
    source = (root/'mesh.cpp').read_bytes()
    need(sha256(source).hexdigest()==report['sha256']['mesh.cpp'], "verified template")
    table = source.decode().split('constexpr Mode modes[]={')[1].split('};')[0]
    groups = [[],[],[]]
    for row in table.strip().splitlines():
        m = re.fullmatch(r'\{([012]),(-?\d+),(-?\d+),(-?\d+)\},',row.strip())
        need(m is not None,"mode")
        g,p,q,h = map(int,m.groups())
        j = (q-p,-q,p)[g]
        groups[g].append((p+int(g==2),q+int(g!=1),j+1,h))
    return groups


def elementary(groups):
    """Check the intervals and trigonometric inequalities in section 4."""
    for g,rows in enumerate(groups[:2]):
        modes = {(p,q-int(g!=1)):F(h,10**6) for p,q,_,h in rows}
        r = modes.pop((0,0))
        t = sum(map(abs,modes.values()))
        freq = set(modes) | {(-a,-b) for a,b in modes}
        h = sum(abs(modes.get((a,b),0)-modes.get((-a,-b),0)) for a,b in freq)/2
        need(r-t>F([".629","1.148"][g]) and r+t<F([".752","1.246"][g]),"radius")
        need(h/(r-t)<F([".026",".032"][g]),"template direction")
        if g == 0:
            need(r-t+modes[2,0]+modes[-2,0]>F(".681"),"far inner point")
    need(groups[2] == [(1,1,1,226913)],"central pair")

    def sine(t):
        return t-t**3/6

    def cosine(t):
        return sum((-1)**j*t**(2*j)/factorial(2*j) for j in range(7))

    a = F("3.14159")
    need(2*F(".629")*sine(a/4-F(".026"))>F(".85"),"inner chords")
    need(2*F("1.148")*sine(a/7-F(".032"))>F(".85"),"outer chords")
    need(3*a/4-F(".026")>F("2.33") and cosine(F("2.33"))<F("-.687"),"central angle")
    need(F(".681")**2+F(".2269")**2+2*F(".681")*F(".2269")*F(".687")>F(".85")**2,
         "central chords")
    need(cosine(F(".836"))<F(".671") and 4*a/7>F("1.788"),"cross angle")
    need(F(".752")**2+F("1.148")**2-2*F(".671")*F(".752")*F("1.148")>F(".85")**2,
         "cross chords")
    need(F(4,23)*sine(F(".24"))**2>F(".099")**2,"displacement")


def check():
    groups = modes()
    elementary(groups)
    sizes = (8,14,2)
    rates = []
    tables = []
    for g,rows in enumerate(groups):
        n = sizes[g]
        rates.append([sum(abs(row[k]*row[3]) for row in rows) for k in (0,1)])
        tables.append([[(p,q,power(ph.unit(n),j*m % n)*(num(h)/10**6))
                        for p,q,m,h in rows] for j in range(n)])
    need(rates == [[135494,798321],[76790,242302],[226913,226913]], "derivatives")

    def points(u,v):
        phases = {(p,q):direction(u,p)*direction(v,q)
                  for group in groups for p,q,_,_ in group}
        return [[sum((phases[p,q]*a for p,q,a in row), C()) for row in group]
                for group in tables]

    def counts(z,thousandths=850):
        def count(i,j):
            norms = [(x-y).norm() for m,x in enumerate(z[i]) for k,y in enumerate(z[j])
                     if i!=j or k<m]
            cut = thousandths**2*S
            need(all(d.hi*1000000<cut or d.lo*1000000>cut for d in norms), "edge at threshold")
            return sum(d.hi*1000000<cut for d in norms)
        return [count(*k) for k in [(0,0),(1,1),(0,2),(0,1),(1,2)]]

    need(counts(points(F(0),F(0))) == [8,14,10,26,0], "aligned count")
    need(counts(points(F(".04"),F("-.11"))) == [8,14,12,30,0], "attainment")

    need(counts(points(F(".195"),F(".038")),668) == [8,14,8,20,0], "narrow attainment")

    def visit(u,v,du,dv,depth):
        z = points(u,v)
        h = 2*sum(du*a+dv*b for a,b in rates[:2])/10**6
        upper = (F(".85")+h)**2*S
        d = [(x-y).norm() for x in z[0] for y in z[1]]
        possible = sum(r.lo < upper for r in d)
        if possible <= 30:
            return 1
        need(depth<12,"unresolved phase interval")
        return 1+sum(visit(u+i*du/2,v+j*dv/2,du/2,dv/2,depth+1)
                     for i in (-1,1) for j in (-1,1))

    cells = visit(F(204,2048),F(0),F(204,2048),F(58,512),0)
    print("PASS", cells, "phase rectangles, at most 30 inner-outer edges")
    def narrow(u,v,du,dv,depth):
        z = points(u,v)
        def count(g):
            h = 2*sum(du*a+dv*b for a,b in [rates[0],rates[g]])/10**6
            upper = (F(".668")+h)**2*S
            return sum((x-y).norm().lo < upper for x in z[0] for y in z[g])
        if count(2)<=8 and count(1)<=20:
            return 1
        need(depth<13, "narrow cover")
        return 1+sum(narrow(u+i*du/2,v+j*dv/2,du/2,dv/2,depth+1)
                     for i in (-1,1) for j in (-1,1))

    n = narrow(F(204,2048),F(0),F(204,2048),F(58,512),0)
    print("PASS",n,"rectangles, at most 50 eligible edges below 0.668, attained at (0.195, 0.038)")
    print("PASS 58 eligible edges when aligned, 64 at (0.04, -0.11)")


if __name__ == "__main__":
    check()
