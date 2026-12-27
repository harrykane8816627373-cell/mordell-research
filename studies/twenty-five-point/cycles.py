"""Cyclic refinements after the certified 3+8+14 split. No optimizer needed."""
from functools import lru_cache
from fractions import Fraction as F
import json
from pair import (HERE, FINAL, RADII, PI_LO, poly, boxvar, cheb, need, polynomial,
                  TRIANGLE_GAP, TRIANGLE_COST, EXTRA)
poly.S = 1 << 45
import arcs

# gap, angular penalties in order middle / outer / inner, radial penalty
CARDS = {
    'middle-step': ('.02249','.18',0,0,0),
    'outer-step': ('.0187',0,'.38',0,0),
    'middle-tight': ('.01569','.155',0,0,0),
    'outer-tight': ('.01498',0,'.34',0,0),
    'cycle': ('.0087',0,0,0,0),
    'shape': ('.0241','.093','.24','.0195','.15'),
}
HIGH = {'cycle32': ('.00862',0,0,0,0)}
SIZES = (8,14,3)


def widths(name):
    if name.endswith('-step'):
        return list(map(F, ('.67','.42','.74')))
    if name.endswith('-tight'):
        return list(map(F, ('.50','.314','.74')))
    return list(map(F, ('.45','.297','.74')))


@lru_cache(None)
def read_cycle(name):
    gap, *cost = map(F, (CARDS | HIGH)[name])
    K = 32 if name in HIGH else 23
    d = json.loads((HERE/(name+'.json')).read_bytes(), parse_int=F, parse_float=F)
    need(set(d) == {'x','lower','cyclic'}, 'schema')
    need(len(d['x']) == 278 and len(d['lower']) == K+1, 'degrees')
    Q = []
    for row in d['lower']:
        need(len(row) == 78, 'triangular block')
        Q.append([[row[max(i,j)*(max(i,j)+1)//2+min(i,j)]/10**13
                   for i in range(12)] for j in range(12)])
    d.update(dom=RADII, box=FINAL, deg=3, K=K, H=7, triangle=False,
             pop=F(8), i=F(3), stage=[0,0,0,cost[3]], width=widths(name), Q=Q, cost=cost)
    d['x'] = [q/10**13 for q in d['x']]
    return d,gap


def domains(name):
    width = widths(name)
    bounds = [F(EXTRA['middle-angle'][0])/F(EXTRA['middle-angle'][1]),
              F(EXTRA['outer-angle'][0])/F(EXTRA['outer-angle'][2]),
              TRIANGLE_GAP/TRIANGLE_COST]
    if not name.endswith('-step'):
        prev = '-step' if name.endswith('-tight') else '-tight'
        for a,side in enumerate(('middle','outer')):
            card = CARDS[side+prev]
            bounds[a] = F(card[0])/F(card[1+a])
    out = [(a,b,0,lo) for a,b in ((0,1),(0,2),(1,2)) for lo in (-1,0)]
    for a,n in enumerate(SIZES):
        need(2*bounds[a] < width[a]**2 and width[a] < (1 if n%2 else 2)*PI_LO/n,
             'cyclic step coverage')
        for step in range(1,n//2+1):
            for j in arcs.segments(width[a],a)[1]:
                out.append((a,a,step,j))
    return out


@lru_cache(None)
def parts(name,a,b,step,lo):
    d,gap = read_cycle(name)
    # pair.polynomial adds 2e-8 to the diagonal in place.
    spec = dict(d, x=d['x'][:196], Q=[[row[:] for row in block] for block in d['Q']])
    for block in spec["Q"]:
        for i,row in enumerate(block):
            row[i] -= F(19,10**9)  # net shift 1e-9
    # Redistribute 8 times 2e-6 over the eight middle nearest-neighbour edges.
    if name == 'middle-step':
        gap -= F(16,10**6)
        if (a,b,step) == (0,0,1):
            gap += 300*F(2,10**6)
    h,D,DD = polynomial(spec,a,b,F(lo),F(lo+1),gap)
    if not step:
        return h,D,DD
    need(a == b and 1 <= step <= SIZES[a]//2, 'step')
    if a < 2:
        l,u = RADII[a]
        r,s = [boxvar(k,FINAL[a]) for k in (0,1)]
        H,J = [cheb((2*x-l-u)/(u-l),7) for x in (r,s)]
        for j in range(1,SIZES[a]//2):
            sign = int(j==step)-2*int(2*step==SIZES[a])
            ix = 196+24*a+8*(j-1)
            for k in range(8):
                h += D*sign*d['x'][ix+k]*(H[k]+J[k])
    torque = 0 if 2*step == SIZES[a] else d['x'][268+(0,3,9)[a]+step-1]
    return h,D,DD,D*torque,-D*d['cost'][a]/SIZES[a]


def encode(name,item):
    width = widths(name)
    a,b,step,j = item
    pol = parts(name,a,b,step,0 if step else j)
    n = [max(k[t] for p in pol for k,v in p.items() if v) for t in range(3)]
    if step:
        n[2] = 35
        data = [arcs.net(p,n,width[a],a,step,j,pol[3:] if i == 0 else ())
                for i,p in enumerate(pol[:3])]
        if a < 2:
            from spectrum import adjustment
            add = adjustment(name,a,step,j,n)
            need(len(add)==len(data[0]), 'spectrum')
            data[0] = [x+y for x,y in zip(data[0],add)]
    else:
        data = [poly.net(p,n) for p in pol]
    return ' '.join(map(str,[*n,*[x for row in zip(*data) for x in row]]))+'\n'
