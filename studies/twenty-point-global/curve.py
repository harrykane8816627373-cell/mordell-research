"""Floating-point projected equilibria in both populations."""

import numpy as np
from numpy import exp, pi


def solve(t, k=6):
    h = 19 - k
    T = np.r_[np.arange(k) * 2 * pi / k, np.arange(h) * 2 * pi / h, 0.0]
    ang = T + np.r_[np.full(k, t), np.zeros(h + 1)]
    w = exp(1j * ang)
    w[-1] = 0.0
    z = w * np.r_[np.full(k, np.sqrt((k + 1) / 19)), np.full(h, np.sqrt((40 - h - 1) / 19)), 0.0]
    g = np.array([np.r_[1j * w[:k], np.zeros(h + 1)], np.r_[np.zeros(k), 1j * w[k:]]])
    G = np.hstack((g.real, g.imag))
    P = G.T @ np.diag([1 / k, 1 / h]) @ G
    for _ in range(11):
        D = z[:, None] - z
        A = 1 / (D + np.eye(20)) ** 2
        A = np.diag(A.sum(0)) - A
        J = np.block([[A.real, -A.imag], [-A.imag, -A.real]]) + 9.5 * np.eye(40)
        f = 1 / (D.conj() + np.eye(20))
        f = f.sum(1) - 1 - 9.5 * z
        l = np.r_[f.real, f.imag]
        v = np.linalg.solve(
            np.block([[J, G.T], [G, np.zeros((2, 2))]]), np.r_[l, -G @ np.r_[z.real, z.imag]]
        )
        z += v[:20] + 1j * v[20:40]
        if np.max(abs(v[:40])) < 1e-20:
            break
    return z, v[40:], J, P, w
