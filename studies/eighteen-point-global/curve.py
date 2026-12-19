"""Floating-point starting points for the two reflection-symmetric branches."""
import numpy as np
from numpy import exp, pi

i, j = np.triu_indices(18, 1)
T = np.r_[np.arange(6) * 2 * pi / 6, np.arange(11) * 2 * pi / 11, 0.]


def solve(t):
    ang = T + np.r_[np.full(6, t), np.zeros(12)]
    w = exp(1j * ang)
    w[-1] = 0.
    z = w * np.r_[np.full(6, 0.644), np.full(11, 1.186), 0.]
    g = np.array([np.r_[1j * w[:6], np.zeros(12)], np.r_[np.zeros(6), 1j * w[6:]]])
    G = np.hstack((g.real, g.imag))
    P = G.T @ np.diag([1 / 6, 1 / 11]) @ G
    for _ in range(11):
        D = z[:, None] - z
        A = 1 / (D + np.eye(18)) ** 2
        A = np.diag(A.sum(0)) - A
        J = np.block([[A.real, -A.imag], [-A.imag, -A.real]]) + 8.5 * np.eye(36)
        f = 1 / (D.conj() + np.eye(18))
        f = f.sum(1) - 1 - 8.5 * z
        l = np.r_[f.real, f.imag]
        v = np.linalg.solve(
            np.block([[J, G.T], [G, np.zeros((2, 2))]]), np.r_[l, -G @ np.r_[z.real, z.imag]]
        )
        z += v[:18] + 1j * v[18:36]
        if np.max(abs(v[:36])) < 1e-18:
            break
    return z, v[36:], J, P, w
