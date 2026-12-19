"""Optional mesh discovery. The verifier uses the integer table, without SciPy."""

import json
import numpy as np
from scipy.optimize import root


def fg(x, t):
    a, c, b, y = x
    w = np.array([np.exp(1j * t), 1, np.exp(1j * np.pi / 6)])
    p = np.array([a, c + 1j * y, b - 1j * y])
    q = (p * w) ** 6
    F = (3.5 + 6 * (q[:, None] / (q[:, None] - q + np.eye(3))).sum(1) - 6 * q) / p - 9 * p.conj()
    return [*F.real, F[1].imag - F[2].imag]


if __name__ == "__main__":
    rows = []
    for j in range(256):
        t = 2 * np.arctan(0.132 * (j + 0.5) / 256)
        x = root(fg, [0.626, 1.18, 1.18, 0], args=(t,), tol=1e-13).x
        rows.append([round(float(v) * 10**13) for v in x])
    print(json.dumps(rows, indent=2))
