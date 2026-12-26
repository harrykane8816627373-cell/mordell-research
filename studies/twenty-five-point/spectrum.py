"""Signed Fourier modes of the cyclic rank and angular displacement."""
from functools import lru_cache
from fractions import Fraction as F
from math import comb, factorial, lcm
from arcs import base, segments, trig
from pair import boxvar, poly, need
from cycles import read_cycle
import phase as ph


def dyadic(x):
    return ph.num(x.numerator) / x.denominator


def rows():
    for a,n in enumerate((8,14)):
        for k in (0,6,13,20,29,40,54):
            for m in range(1, n if k else n//2+1):
                yield a,n,k,m


@lru_cache(None)
def blocks(name, side, step):
    spec,_ = read_cycle(name)
    packed = spec["cyclic"]
    need(len(packed) == len(list(rows())), "cyclic matrices")
    amplitudes = [{} for _ in range(4)]
    slope = ph.zero
    for (a,n,k,m),row in zip(rows(),packed):
        A,B,C = (v / 10**13 for v in row)
        need(A>0 and C>0 and A*C > B*B, "cyclic positivity")
        if a != side:
            continue
        u = ph.C(ph.one)
        for _ in range(step*m % n):
            u = u*ph.unit(n)
        for d,w in enumerate((A,B,C)):
            p = amplitudes[d]
            p[k] = p.get(k,ph.C()) + u*dyadic(w)
            if d < 2:
                p[0] = p.get(0,ph.C()) - ph.C(u.a*dyadic(w))
        slope += u.b*dyadic(k*A)
        p = amplitudes[3]
        p[0] = p.get(0,ph.C()) + ph.C(dyadic(C/(n-1)))
    return amplitudes, slope


@lru_cache(None)
def radial(side, bounds, nr, ns):
    r,s = (boxvar(j,bounds) for j in (0,1))
    off = F(".737") if side == 0 else F("1.204")
    f,g = (r-off)*8,(s-off)*8
    return [poly.transform(v*w,(nr,ns))
            for w in (-(r*r+s*s),2*r*s) for v in (1,f+g,f*g,(f*f+g*g)/2)]


@lru_cache(None)
def oscillation(h,j,k,n):
    # exp(i k (j+y) h) in the Bernstein basis of x=(y+1)/2.
    t = k*j*h/128
    z = trig(t)
    for _ in range(7):
        z = z*z
    powers = []
    for l in range(n+1):
        powers.append(z)
        z = ph.C(-z.b,z.a)*dyadic(k*h/(l+1))
    tail = abs(k*h)**(n+1)/factorial(n+1)
    error = ph.I(-1,1)*(int(tail*ph.S)+1)
    def part(v):
        return [sum(t*c for t,c in zip(row,v))/comb(n,j)+error
                for j,row in enumerate(base(n))]
    return part([z.a for z in powers]),part([z.b for z in powers])


def adjustment(name, a, step, seg, degrees):
    # Lower Bernstein net of -d times the extra dual terms.
    nr,ns,n = degrees
    spec,_ = read_cycle(name)
    h,indices = segments(spec["width"][a],a)
    need(seg in indices and n == 35, "oscillation interval")
    p,slope = blocks(name,a,step)
    root = ph.C(ph.one)
    for _ in range(step):
        root = root*ph.unit((8,14)[a])
    nets = []
    for shift in (False,True):
        for d,terms in enumerate(p):
            v = [ph.zero]*(n+1)
            for k,z in terms.items():
                factors = [(k,z)] if not shift else [
                    (k+1,z*root),(k-1,z*root.conj())]
                for freq,b in factors:
                    re,im = oscillation(h,seg,freq,n)
                    for u in range(n+1):
                        v[u] += (b.a*re[u]-b.b*im[u])/(1+int(shift))
            if d == 0:
                # Degree elevation of delta*cos(step angle + delta).
                re,im = oscillation(h,seg,int(shift),n-1)
                t = [x*root.a-y*root.b if shift else x for x,y in zip(re,im)]
                t = [ph.zero]+t+[ph.zero]
                for u in range(n+1):
                    v[u] += slope*dyadic(h/n)*(
                        t[u]*u*(seg+1)+t[u+1]*(n-u)*(seg-1))
            nets.append(v)
    parts = radial(a,tuple(spec["box"][a]),nr,ns)
    L = lcm(*(den for _,den in parts))
    out = []
    for i in range(nr+1):
        for j in range(ns+1):
            coeffs = [row.get((i,j,0),0)*(L//den) for row,den in parts]
            for u in range(n+1):
                lower = sum(c*(v[u].lo if c>=0 else v[u].hi)
                            for c,v in zip(coeffs,nets))
                out.append(lower*poly.S//(L*ph.S))
    return out
