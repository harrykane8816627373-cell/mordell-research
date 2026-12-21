"""Optional high precision construction of the aligned stationary point."""
import json
from pathlib import Path
import mpmath as mp

mp.mp.dps = 115
n = 24
ref = []
for m in (8,14,2):
    for j in range(m):
        u = mp.expjpi(mp.mpf(2*j)/m)
        if m == 8:
            q = mp.mpf(".691") + mp.mpf(".054")*(u**2).real
        elif m == 14:
            q = mp.mpf("1.197") + mp.mpf(".013")*(u**2).real + mp.mpf(".021")*(u**8).real
        else:
            q = mp.mpf(".227")
        ref.append(q*u)

for _ in range(9):
    F = [-mp.mpf("11.5")*z for z in ref]
    H = mp.eye(2*n+1)*mp.mpf("11.5")
    H[2*n,2*n] = 0
    for i,z in enumerate(ref):
        for j in range(i):
            t = 1/(z-ref[j])
            F[i] += t.conjugate()
            F[j] -= t.conjugate()
            for a, b, sign in [(i,i,1),(j,j,1),(i,j,-1),(j,i,-1)]:
                h = sign*t*t
                H[a,b] += h.real
                H[a+n,b+n] -= h.real
                H[a+n,b] -= h.imag
                H[a,b+n] -= h.imag
        H[i,2*n] = H[2*n,i] = -z.imag
        H[i+n,2*n] = H[2*n,i+n] = z.real
    x = mp.lu_solve(H,mp.matrix([v.real for v in F]+[v.imag for v in F]+[0]))
    ref = [v+x[j]+1j*x[j+n] for j,v in enumerate(ref)]
    if mp.norm(x) < mp.mpf("1e-95"):
        break

def rounded(z):
    return [int(mp.nint(t*2**300)) for t in (z.real,z.imag)]

Path("peak-generated.json").write_text(json.dumps([rounded(z) for z in ref],indent=2)+"\n",encoding="ascii")
