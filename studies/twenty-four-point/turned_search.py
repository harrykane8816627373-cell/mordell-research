"""Reoptimize from individual short-edge rotations, with all 48 coordinates free."""
from pathlib import Path
from collections import Counter
import re
import numpy as np
from scipy.optimize import minimize
from search import objective


def template(u,v):
    src = (Path(__file__).parent/'mesh.cpp').read_text(encoding='utf8')
    body = src.split('constexpr Mode modes[]={')[1].split('};')[0]
    modes = [tuple(map(int,row)) for row in re.findall(r'\{(\d),(-?\d+),(-?\d+),(-?\d+)\}',body)]
    a,b = 2*np.arctan([u,v])
    rings = []
    for g,n in enumerate([8,14,2]):
        t = np.arange(n)*(2*np.pi/n)
        rings.append(sum(x*1e-6*np.exp(1j*((p+(g==2))*a+(q+(g!=1))*b+
                         (1+(q-p,-q,p)[g])*t)) for h,p,q,x in modes if h==g))
    return np.concatenate(rings)


def main():
    rng = np.random.default_rng(242612)
    best = -np.inf
    bins = Counter()
    starts = []
    for u,v in [(0,0),(.04,-.11),(.195,.11),(.098,-.057),(.175,-.012)]:
        z = template(u,v)
        edges = [(i,j) for i in range(24) for j in range(i)
                 if j<22 and abs(z[i]-z[j])<.85]
        starts.append(len(edges))
        for i,j in edges:
            for turn in [-.34,.34,-.62,.62]:
                step = (z[i]-z[j])*(np.exp(1j*turn)-1)/2
                initial = z.copy()
                initial[i] += step
                initial[j] -= step
                noise = rng.normal(size=24)+1j*rng.normal(size=24)
                noise[i] = noise[j] = 0
                initial += .16*noise/np.linalg.norm(noise)
                r = minimize(objective,initial.view(float),jac=True,method='BFGS',
                             options={'gtol':1e-10,'maxiter':400})
                f = 276-r.fun
                x = r.x.view(complex)
                defect = max(min(abs(x+y)) for y in x)
                bins[round(float(f),8),bool(defect<1e-5)] += 1
                best = max(best,f)
    print('Edges per template',starts,'starts',sum(bins.values()))
    print('Log product and antipodal check',sorted(bins.items(),reverse=True))
    print('Best log product', best)


if __name__=='__main__':
    main()
