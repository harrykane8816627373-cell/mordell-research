"""Floating-point starting points for the two reflection-symmetric branches."""
import numpy as np
from numpy import exp, pi

i, j = np.triu_indices(16, 1)
T = np.r_[pi + np.arange(5) * 2 * pi / 5, np.arange(11) * 2 * pi / 11]


def solve(t):
    ang = T + np.r_[np.full(5, t), np.zeros(11)]
    w = exp(1j * ang)
    z = w * np.r_[np.full(5, 0.518), np.full(11, 1.154)]
    g = np.array([np.r_[1j * w[:5], np.zeros(11)], np.r_[np.zeros(5), 1j * w[5:]]])
    G = np.hstack((g.real, g.imag))
    P = G.T @ np.diag([1 / 5, 1 / 11]) @ G
    for _ in range(11):
        D = z[:, None] - z
        A = 1 / (D + np.eye(16)) ** 2
        A = np.diag(A.sum(0)) - A
        J = np.block([[A.real, -A.imag], [-A.imag, -A.real]]) + 7.5 * np.eye(32)
        f = 1 / (D.conj() + np.eye(16))
        f = f.sum(1) - 1 - 7.5 * z
        l = np.r_[f.real, f.imag]
        v = np.linalg.solve(
            np.block([[J, G.T], [G, np.zeros((2, 2))]]), np.r_[l, -G @ np.r_[z.real, z.imag]]
        )
        z += v[:16] + 1j * v[16:32]
        if np.max(abs(v[:32])) < 1e-16:
            break
    return z, v[32:], J, P, w
