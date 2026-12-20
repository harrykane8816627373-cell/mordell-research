"""Optional floating-point discovery. NumPy and SciPy are not used in verification."""

from collections import Counter
import sys
import numpy as np
from scipy.optimize import minimize

I, J = np.triu_indices(22, 1)


def objective(x):
    z = x.view(complex)
    D = z[:, None] - z + np.eye(22)
    value = 10.5 * x @ x - 2 * np.log(np.abs(D[I, J])).sum()
    gradient = 10.5 * z - ((1 / D.conj()).sum(1) - 1)
    return value, 2 * gradient.view(float)


def main(runs=2400):
    rng = np.random.default_rng(222661)
    counts = Counter()
    best = -np.inf
    for n in range(runs):
        if n % 3 == 0:
            z = rng.normal(size=22) + 1j * rng.normal(size=22)
        elif n % 3 == 1:
            k = 2 + n // 3 % 8
            z = np.r_[
                0.46 * np.exp(2j * np.pi * np.arange(k) / k + 1j * rng.random()),
                1.13 * np.exp(2j * np.pi * np.arange(22 - k) / (22 - k)),
            ]
            z += 0.04 * (rng.normal(size=22) + 1j * rng.normal(size=22))
        else:
            z = np.sqrt(2 * rng.random(22)) * np.exp(2j * np.pi * rng.random(22))
        result = minimize(
            objective,
            np.ascontiguousarray(z).view(float),
            jac=True,
            method="BFGS",
            options=dict(gtol=1e-10, maxiter=400),
        )
        value, z = float(231 - result.fun), result.x.view(complex)
        key = (round(value, 8), int((abs(z) < 0.8).sum()))
        counts[key] += 1
        if value > best:
            best, best_z = value, z.copy()
    print("Binned values, inside counts, runs", sorted(counts.items(), reverse=True))
    print("Largest floating value", best)
    print(best_z, np.sort(abs(best_z)))


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 2400)
