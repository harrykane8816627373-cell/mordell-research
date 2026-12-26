"""Optional floating-point discovery. NumPy and SciPy are not used in verification."""

from collections import Counter
import sys
import numpy as np
from scipy.optimize import minimize

I, J = np.triu_indices(24, 1)


def objective(x):
    z = x.view(complex)
    D = z[:, None] - z + np.eye(24)
    value = 11.5 * x @ x - 2 * np.log(np.abs(D[I, J])).sum()
    gradient = 11.5 * z - ((1 / D.conj()).sum(1) - 1)
    return value, 2 * gradient.view(float)


def main(runs=1800, seed=242661):
    rng = np.random.default_rng(seed)
    counts = Counter()
    pool = {}
    best = -np.inf
    for n in range(runs):
        if n % 3 == 0:
            z = rng.normal(size=24) + 1j * rng.normal(size=24)
        elif n % 3 == 1:
            k = 2 + n // 3 % 12
            z = np.r_[
                0.46 * np.exp(2j * np.pi * np.arange(k) / k + 1j * rng.random()),
                1.13 * np.exp(2j * np.pi * np.arange(24 - k) / (24 - k)),
            ]
            z += 0.04 * (rng.normal(size=24) + 1j * rng.normal(size=24))
        else:
            z = np.sqrt(2 * rng.random(24)) * np.exp(2j * np.pi * rng.random(24))
        result = minimize(
            objective,
            np.ascontiguousarray(z).view(float),
            jac=True,
            method="BFGS",
            options=dict(gtol=1e-10, maxiter=400),
        )
        value, z = float(276 - result.fun), result.x.view(complex)
        i = int((abs(z) < 0.40).sum())
        o = int((abs(z) >= 0.87).sum())
        key = (round(value, 8), (i, 24-i-o, o))
        counts[key] += 1
        pool[key] = z.copy()
        if value > best:
            best, best_z = value, z.copy()
    print("Binned values, populations, runs", sorted(counts.items(), reverse=True))
    print("Largest floating value", best)
    np.save("pool", np.array([pool[key] for key in sorted(pool, reverse=True)]))
    print(best_z, np.sort(abs(best_z)))


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 1800,
         int(sys.argv[2]) if len(sys.argv) > 2 else 242661)
