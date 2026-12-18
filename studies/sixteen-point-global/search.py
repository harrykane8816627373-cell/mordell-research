"""Optional floating-point discovery. NumPy and SciPy are not used in verification."""

from collections import Counter
import sys
import numpy as np
from scipy.optimize import minimize


I, J = np.triu_indices(16, 1)


def objective(x):
    z = x.view(complex)
    D = z[:, None] - z + np.eye(16)
    value = 7.5*x @ x - 2*np.log(np.abs(D[I, J])).sum()
    gradient = 7.5*z - ((1 / D.conj()).sum(1)-1)
    return value, 2*gradient.view(float)


def main(runs=1800):
    rng = np.random.default_rng(421786)
    counts = Counter()
    best = -np.inf
    for n in range(runs):
        if n % 3 == 0:
            z = rng.normal(size=16)+1j*rng.normal(size=16)
        elif n % 3 == 1:
            k = 2+n//3 % 6
            z = np.r_[.46*np.exp(2j*np.pi*np.arange(k)/k+1j*rng.random()),
                      1.13*np.exp(2j*np.pi*np.arange(16-k)/(16-k))]
            z += .04*(rng.normal(size=16)+1j*rng.normal(size=16))
        else:
            z = np.sqrt(2*rng.random(16))*np.exp(2j*np.pi*rng.random(16))
        result = minimize(objective, np.ascontiguousarray(z).view(float), jac=True,
                          method="BFGS", options=dict(gtol=1e-10, maxiter=400))
        value, z = float(120-result.fun), result.x.view(complex)
        key = (round(value, 8), int((abs(z)<.8).sum()))
        counts[key] += 1
        if value > best:
            best, best_z = value, z.copy()
    print("Binned values, inside counts, runs", sorted(counts.items(), reverse=True))
    print("Largest floating value", best)
    print(best_z)


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv)>1 else 1800)
