"""Floating-point starting points for the two reflection-symmetric branches."""
import numpy as np
from numpy import exp, pi

i, j = np.triu_indices(17, 1)
T = np.r_[pi + np.arange(5) * 2 * pi / 5, np.arange(11) * 2 * pi / 11, 0.]


def solve(t):
    ang = T + np.r_[np.full(5, t), np.zeros(12)]
    w = exp(1j * ang)
    w[-1] = 0.
    z = w * np.r_[np.full(5, 0.617), np.full(11, 1.174), 0.]
    g = np.array([np.r_[1j * w[:5], np.zeros(12)], np.r_[np.zeros(5), 1j * w[5:]]])
    G = np.hstack((g.real, g.imag))
    P = G.T @ np.diag([1 / 5, 1 / 11]) @ G
    for _ in range(11):
        D = z[:, None] - z
        A = 1 / (D + np.eye(17)) ** 2
        A = np.diag(A.sum(0)) - A
        J = np.block([[A.real, -A.imag], [-A.imag, -A.real]]) + 8.0 * np.eye(34)
        f = 1 / (D.conj() + np.eye(17))
        f = f.sum(1) - 1 - 8.0 * z
        l = np.r_[f.real, f.imag]
        v = np.linalg.solve(
            np.block([[J, G.T], [G, np.zeros((2, 2))]]), np.r_[l, -G @ np.r_[z.real, z.imag]]
        )
        z += v[:17] + 1j * v[17:34]
        if np.max(abs(v[:34])) < 1e-17:
            break
    return z, v[34:], J, P, w
