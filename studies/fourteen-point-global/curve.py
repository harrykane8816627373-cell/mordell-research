"""Optional floating-point starting point for series.py."""

import numpy as np
from numpy import exp, pi

T = np.r_[np.arange(4) * pi / 2, np.arange(10) * 2 * pi / 10]


def solve(t):
    ang = T + np.r_[np.full(4, t), np.zeros(10)]
    w = exp(1j * ang)
    z = w * np.r_[np.full(4, 0.484), np.full(10, 1.142)]
    g = np.array([np.r_[1j * w[:4], np.zeros(10)], np.r_[np.zeros(4), 1j * w[4:]]])
    G = np.hstack((g.real, g.imag))
    P = G.T @ np.diag([1 / 4, 1 / 10]) @ G
    for _ in range(10):
        D = z[:, None] - z
        A = 1 / (D + np.eye(14)) ** 2
        A = np.diag(A.sum(0)) - A
        J = np.block([[A.real, -A.imag], [-A.imag, -A.real]]) + 6.5 * np.eye(28)
        f = 1 / (D.conj() + np.eye(14))
        f = f.sum(1) - 1 - 6.5 * z
        l = np.r_[f.real, f.imag]
        v = np.linalg.solve(
            np.block([[J, G.T], [G, np.zeros((2, 2))]]), np.r_[l, -G @ np.r_[z.real, z.imag]]
        )
        z += v[:14] + 1j * v[14:28]
        if np.max(abs(v[:28])) < 1e-14:
            break
    return z, v[28:], J, P, w
